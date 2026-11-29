"""Replay prefix deletion and both pinned-memory compilers on a writable native RAM."""

from itertools import product


WIDTH = 5
SIZE = 1 << WIDTH
MASK = SIZE - 1
REG_COUNT = 6


def reg(index):
    return ("r", index)


def program(k):
    code = []
    for i in range(k):
        base = 4 * i
        code.extend([
            ("load", 1, base + 2),
            ("add", 2, base, reg(1)),
            ("xor", 3, reg(1), 1),
            ("add", 3, base, reg(3)),
            ("load", 4, reg(2)),
            ("load", 5, reg(3)),
            ("xor", 0, reg(0), reg(1)),
            ("xor", 0, reg(0), reg(4)),
            ("xor", 0, reg(0), reg(5)),
            ("store", reg(2), 12 + i),
            ("store", reg(3), reg(1)),
            ("load", 4, reg(2)),
            ("check", reg(4), 12 + i),
            ("load", 4, reg(3)),
            ("check", reg(4), reg(1)),
            ("store", reg(2), reg(5)),
            ("load", 4, reg(2)),
            ("check", reg(4), reg(5)),
        ])
    return code + [("and", 0, reg(0), 1), ("return", reg(0))]


def memory_image(k, controls, pin_zero=False):
    mem = [0] * SIZE
    for i in range(k):
        x, y, b = controls[3 * i:3 * i + 3]
        mem[4 * i:4 * i + 3] = [2 + x, 0 if pin_zero else 4 + 2 * i + y, b]
    return mem


def address_classification(address, candidates):
    """Execute unsigned threshold tests on a balanced tree of constant intervals."""
    starts = []
    labels = []
    for cell in range(SIZE):
        label = cell if cell in candidates else None
        if not labels or labels[-1] != label:
            starts.append(cell)
            labels.append(label)
    low, high, tests = 0, len(starts), 0
    while high - low > 1:
        mid = (low + high) // 2
        if address < starts[mid]:
            high = mid
        else:
            low = mid
        tests += 1
    return labels[low], tests


def execute(code, initial_mem, *, start=0, constants=None, rules=None, pins=None):
    mem = initial_mem.copy()
    regs = [0] * REG_COUNT
    known = dict(constants or {})
    candidates = set(pins or {})
    trace = []
    tests = omitted = 0

    def value(arg):
        if isinstance(arg, int):
            return arg
        i = arg[1]
        return known.get(i, regs[i])

    def classify(arg):
        nonlocal tests
        addr = value(arg)
        if isinstance(arg, int) or arg[1] in known:
            return addr if addr in candidates else None
        result, count = address_classification(addr, candidates)
        tests += count
        return result

    for pc in range(start, len(code)):
        op, *args = code[pc]
        addr = None
        if op in ("add", "xor", "and", "load"):
            dst = args[0]
            if op == "load":
                addr = value(args[1])
                pin = classify(args[1]) if rules else None
                if pin is not None:
                    known[dst] = pins[pin]
                    omitted += 1
                    if rules == "first":
                        candidates.remove(pin)
                else:
                    regs[dst] = mem[addr]
                    known.pop(dst, None)
            else:
                x, y = map(value, args[1:])
                regs[dst] = {"add": x + y, "xor": x ^ y, "and": x & y}[op] & MASK
                known.pop(dst, None)
        elif op == "store":
            addr, payload = map(value, args)
            if rules == "clean":
                candidates.discard(classify(args[0]))
            mem[addr] = payload
        elif op == "check":
            assert value(args[0]) == value(args[1])
        else:
            assert op == "return"
        effective_regs = tuple(value(reg(i)) for i in range(REG_COUNT))
        effective_mem = mem.copy()
        if rules == "clean":
            for addr_pin in candidates:
                effective_mem[addr_pin] = pins[addr_pin]
        trace.append((effective_regs, tuple(effective_mem), addr))
    return trace, tests, omitted


def verify(k):
    code = program(k)
    pins = {4 * i + 1: 4 + 2 * i for i in range(k)}
    sites = {4 * i + j for i in range(k) for j in range(3)}
    center = memory_image(k, (0,) * (3 * k))
    center_run, _, _ = execute(code, center)
    discoveries = []
    seen = set()
    for pc, record in enumerate(center_run):
        addr = record[2]
        if code[pc][0] == "load" and addr in sites - seen:
            seen.add(addr)
            discoveries.append((pc, addr))
    assert seen == sites
    count = prefixes = shadows = 0
    for controls in product((0, 1), repeat=3 * k):
        initial = memory_image(k, controls)
        run, _, _ = execute(code, initial)
        assert run[-1][0][0] == sum(controls) % 2
        count += 1
        for j in range(len(discoveries) + 1):
            if any(initial[a] != center[a] for _, a in discoveries[:j]):
                break
            stop = discoveries[j][0] if j < len(discoveries) else len(code)
            if stop == len(code):
                assert run == center_run
                continue
            before_regs, before_mem = ([0] * REG_COUNT, center)
            if stop:
                before_regs, before_mem, _ = center_run[stop - 1]
            restored = initial.copy()
            changes = [a for a in range(SIZE) if before_mem[a] != center[a]]
            for a in changes:
                restored[a] = before_mem[a]
            suffix, _, _ = execute(code, restored, start=stop,
                                   constants=dict(enumerate(before_regs)))
            assert run[stop:] == suffix
            assert stop - len(changes) >= j
            prefixes += 1
        if any(controls[3 * i + 1] for i in range(k)):
            continue
        for rules, source in (("first", initial), ("clean", memory_image(k, controls, True))):
            checked, tests, omitted = execute(code, source, rules=rules, pins=pins)
            assert run == checked and omitted >= k
            if rules == "first":
                assert omitted == k
            assert len(run) - omitted + tests <= len(run) - k + tests
            shadows += 1
    return count, prefixes, shadows


if __name__ == "__main__":
    print("k, full native runs, nonterminal prefix cuts, pinned compiler replays")
    for dimension in range(1, 4):
        print(dimension, *verify(dimension))
