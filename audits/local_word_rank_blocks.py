"""Compare full-word instruction claims with summaries compiled from local ranks."""

from functools import lru_cache
from itertools import product


MASK = 255


def alu(op, left, right):
    if op == "add":
        return (left + right) & MASK
    if op == "xor":
        return left ^ right
    raise ValueError(op)


def literal_replay(events, initial):
    memory = dict(initial)
    for op, *args in events:
        if op == "read":
            address, value = args
            if memory.get(address, 0) != value:
                return None
        elif op == "write":
            address, value = args
            memory[address] = value
        else:
            left, right, result = args
            if alu(op, left, right) != result:
                return None
    return memory


def encode(events):
    words = sorted({value for event in events for value in event[1:]})
    ranks = {value: i for i, value in enumerate(words)}
    pattern = tuple((op, *(ranks[value] for value in args)) for op, *args in events)
    return pattern, tuple(words)


@lru_cache(maxsize=None)
def compile_pattern(pattern):
    """All keys, values and results at this point are dictionary indices."""
    used = {value for event in pattern for value in event[1:]}
    if used != set(range(len(used))):
        return None
    need, written, operations = {}, {}, {}
    for op, *args in pattern:
        if op == "write":
            address, value = args
            written[address] = value
        elif op == "read":
            address, value = args
            if address in written:
                if written[address] != value:
                    return None
            elif need.setdefault(address, value) != value:
                return None
        else:
            left, right, result = args
            if operations.setdefault((op, left, right), result) != result:
                return None
    return len(used), need, written, operations


def decode_block(pattern, words, memory):
    data = compile_pattern(pattern)
    if data is None:
        return None
    count, need, written, operations = data
    if len(words) != count or tuple(sorted(set(words))) != words:
        return None
    if any(word < 0 or word > MASK for word in words):
        return None
    for (op, left, right), result in operations.items():
        if alu(op, words[left], words[right]) != words[result]:
            return None
    for address, value in need.items():
        if memory.get(words[address], 0) != words[value]:
            return None
    output = dict(memory)
    for address, value in written.items():
        output[words[address]] = words[value]
    return output


def inspect_sequences():
    # 255 is both the largest physical address and the modular predecessor of 0.
    words = (0, 1, 255)
    events = [
        (kind, addr, value)
        for kind in ("read", "write")
        for addr, value in product(words, repeat=2)
    ]
    events.extend(("add", *args) for args in product(words, repeat=3))
    initial = {0: 255, 255: 1}
    checks = 0
    for length in range(1, 4):
        for trace in product(events, repeat=length):
            target = literal_replay(trace, initial)
            for block_size in range(1, length + 1):
                memory = dict(initial)
                for start in range(0, length, block_size):
                    pattern, dictionary = encode(trace[start : start + block_size])
                    memory = decode_block(pattern, dictionary, memory)
                    if memory is None:
                        break
                assert memory == target, (trace, block_size, target, memory)
                checks += 1
    return checks


def inspect_dictionary_and_repeated_operations():
    trace = (
        ("xor", 0, 255, 255), ("xor", 0, 255, 255),
        ("read", 255, 1), ("write", 255, 0), ("read", 255, 0),
    )
    pattern, words = encode(trace)
    count, need, written, operations = compile_pattern(pattern)
    assert count == 3 and len(operations) == 1
    assert need == {2: 1} and written == {2: 0}
    assert decode_block(pattern, words, {255: 1}) == {255: 0}
    for invalid in (words[:-1], words[::-1], (0, 1, 1), (0, 1, 256)):
        assert decode_block(pattern, invalid, {255: 1}) is None
    inconsistent = (("xor", 0, 2, 2), ("xor", 0, 2, 1))
    assert compile_pattern(inconsistent) is None
    assert compile_pattern((("write", 2, 0),)) is None
    # A value not in the dictionary survives an entirely unrelated write.
    assert decode_block(*encode((("write", 255, 0),)), {1: 123}) == {1: 123, 255: 0}


def inspect_split_word_operations():
    checks = 0
    for width in range(1, 8):
        modulus = 1 << width
        for low_width in range(1, width + 1):
            unit = 1 << low_width
            high_modulus = modulus // unit
            sign_boundary = modulus // 2
            seen = {}
            for left, right in product(range(modulus), repeat=2):
                first, x = divmod(left, unit)
                second, y = divmod(right, unit)
                for op, low, true_word, base in (
                    ("add", x + y, (left + right) % modulus, first + second),
                    ("sub", x - y, (left - right) % modulus, first - second),
                    ("xor", x ^ y, left ^ right, first ^ second),
                    ("and", x & y, left & right, first & second),
                    ("or", x | y, left | right, first | second),
                ):
                    carry, residue = divmod(low, unit)
                    key = (op, first, second, carry)
                    high = seen.setdefault(key, (base + carry) % high_modulus)
                    assert high * unit + residue == true_word
                    checks += 1
                signed_left = left if left < sign_boundary else left - modulus
                signed_right = right if right < sign_boundary else right - modulus
                if low_width == width:
                    left_positive = x < sign_boundary
                    right_positive = y < sign_boundary
                else:
                    left_positive = first < high_modulus // 2
                    right_positive = second < high_modulus // 2
                assert ((left_positive, first, x) < (right_positive, second, y)) == (
                    signed_left < signed_right
                )
                assert ((first, x) < (second, y)) == (left < right)
                checks += 2
    return checks


def inspect_interval_reads():
    # Nonmonotonic high-address queries across exceptional and partial words.
    ends = (4, 7, 223, 225)
    replies = (41, 0, 255, 3, 0)
    unit = 8
    for addr in range(256):
        native = next((i for i, bound in enumerate(ends) if addr < bound), len(ends))
        for extra in ((), (0, 2, 5, 19, 31)):
            high, low = divmod(addr, unit)
            pages = sorted(set([high, *(bound // unit for bound in ends), *extra]))
            rank = pages.index(high)
            pairs = [(pages.index(bound // unit), bound % unit) for bound in ends]
            found = next((i for i, bound in enumerate(pairs) if (rank, low) < bound), len(ends))
            assert replies[found] == replies[native]


if __name__ == "__main__":
    checks = inspect_sequences()
    inspect_dictionary_and_repeated_operations()
    split_checks = inspect_split_word_operations()
    inspect_interval_reads()
    print(f"{checks:,} full-word versus local-rank replay checks passed")
    print(f"{split_checks:,} split-word arithmetic and comparison checks passed")
