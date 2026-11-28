"""Exhaust public address sets at cuts of writable three-bit memory machines."""

from collections import defaultdict
from itertools import product

# File words 0,1 are data and 2,3,4,5 are two copies of two challenge bits.
# Addresses 6,7 are initially zero. r0,r1,r2 are three-bit machine registers.
U = 8
CHALLENGE = {2, 3, 4, 5}
REGS = (0, 0, 0)


def file_words(x, y):
    return [*x, *y, *y, 0, 0]


def syndrome(x):
    return (x[0], x[0] ^ x[1])


def ld(dest, base, index=None):
    return ("load", dest, base, index)


def st(base, value, index=None):
    return ("store", value, base, index)


def step(program, state, load, store):
    pc, regs = state
    op, *args = program[pc]
    regs = list(regs)
    if op in ("load", "store"):
        r, base, index = args
        address = base + (0 if index is None else regs[index])
        assert 0 <= address < U
        if op == "load":
            regs[r] = load(address)
        else:
            store(address, regs[r])
    elif op == "set":
        r, value = args
        regs[r] = value
    elif op == "xor":
        r, i, j = args
        regs[r] = regs[i] ^ regs[j]
    elif op == "skip_nonzero":
        if regs[args[0]]:
            pc += 1
    elif op == "require":
        i, j = args
        if regs[i] != regs[j]:
            return (len(program) - 1, tuple(regs))
    else:
        raise AssertionError(op)
    return (pc + 1, tuple(regs))


PROGRAMS = [
    # A challenge store happens to restore the original word on every match.
    # There are also a dirty data word, a guarded challenge read, and a
    # register-indirect work address read both before and after a suffix write.
    [ld(0, 0), ld(1, 1), ("xor", 2, 0, 1), st(0, 1), st(2, 0), st(6, 2, 0),
     ld(1, 3), ("require", 1, 2), ld(1, 2), ld(2, 4), ("require", 1, 2),
     ld(1, 0), ld(2, 1), ("require", 1, 2), ld(1, 6, 0), ld(2, 5),
     ("require", 1, 2), st(6, 0, 0), ld(2, 6, 0), ("require", 0, 2),
     ("yes",), ("no",)],
    # The syndrome's first bit is encoded by the absence of a scratch write.
    [ld(0, 0), ld(1, 1), ("xor", 2, 0, 1), ld(1, 3), ("require", 1, 2),
     ("set", 2, 1), ("xor", 0, 0, 2), st(6, 2, 0), ("set", 0, 0),
     ("set", 1, 0), ld(1, 2), ld(2, 6, 1), ("require", 0, 2),
     ("yes",), ("no",)],
    # All comparison state is lost after an early successful challenge check.
    [ld(0, 0), ("skip_nonzero", 0), ("set", 1, 0), ("set", 0, 0),
     ld(0, 0), ld(1, 2), ("require", 0, 1), ld(1, 1), ("xor", 2, 0, 1),
     ld(1, 3), ("require", 1, 2), ("yes",), ("no",)],
]


def trace(program, x, y):
    memory = file_words(x, y)
    states, events = [], []
    state = (0, REGS)
    while True:
        states.append((state, tuple(memory)))
        opcode = program[state[0]][0]
        if opcode in ("yes", "no"):
            return states, events, opcode == "yes"
        event = []
        def load(a):
            event.append(("read", a))
            return memory[a]
        def store(a, v):
            event.append(("write", a))
            memory[a] = v
        state = step(program, state, load, store)
        events.append(tuple(event))


def boundary(states, events, cut, original, extra, count_equal_challenge_stores):
    state, at_cut = states[cut]
    written, guard = set(), set()
    for ins in events[:cut]:
        for op, a in ins:
            if op == "write":
                written.add(a)
            elif a in CHALLENGE and a not in written:
                guard.add(a)
    modified = {a for a in written if at_cut[a] != original[a]}
    if count_equal_challenge_stores:
        modified.update(written & CHALLENGE)
    old, after = set(), set()
    for ins in events[cut:]:
        for op, a in ins:
            if op == "write":
                after.add(a)
            elif a not in after:
                old.add(a)
    dictionary = old & modified
    optional = sorted(old - dictionary - CHALLENGE)
    if extra and optional:
        dictionary.add(optional[0])
    record = (state, tuple((a, original[a]) for a in sorted(guard)),
              tuple((a, at_cut[a]) for a in sorted(dictionary)))
    return record, old - dictionary, modified - dictionary


class UnlistedRead(Exception):
    pass


def replay(program, x, y, record, public, use_guard=True):
    state, guard, saved = record
    raw = file_words(x, y)
    if use_guard and any(raw[a] != v for a, v in guard):
        return None
    saved, recent = dict(saved), {}
    def load(a):
        if a in recent:
            return recent[a]
        if a in saved:
            return saved[a]
        if public >> a & 1:
            return raw[a]
        raise UnlistedRead
    try:
        while program[state[0]][0] not in ("yes", "no"):
            state = step(program, state, load, recent.__setitem__)
    except UnlistedRead:
        return None
    return program[state[0]][0] == "yes"


def bit_set(addresses):
    return sum(1 << a for a in addresses)


def main():
    symbols = list(product(range(2), repeat=2))
    checks = matches = shared_groups = unequal_times = 0
    mutations = set()
    for program in PROGRAMS:
        true_verdict = {(x,y): trace(program,x,y)[2] for x in symbols for y in symbols}
        assert all(ok == (y == syndrome(x)) for (x,y),ok in true_verdict.items())
        grouped = defaultdict(set)
        for x in symbols:
            y = syndrome(x)
            states, events, _ = trace(program, x, y)
            raw = file_words(x,y)
            for cut in range(len(states)):
                for extra in (False, True):
                    record, readers, dirt = boundary(states, events, cut, raw, extra, True)
                    r, p = bit_set(readers), bit_set(dirt)
                    assert not r & p
                    survivor_count = weighted_count = 0
                    for h in range(1 << U):
                        if (h & r) != r or (h & p):
                            continue
                        survivor_count += 1
                        weighted_count += 2 ** (U - h.bit_count())
                        assert replay(program,x,y,record,h) is True
                        matches += 1
                        grouped[h, record].add((x,cut))
                        for alt in symbols:
                            result = replay(program,x,alt,record,h)
                            if result is not None:
                                assert result == true_verdict[x,alt]
                            if alt != y and replay(program,x,alt,record,h,False) is True:
                                mutations.add("guard omitted")
                            checks += 1
                    free = U - len(readers) - len(dirt)
                    assert survivor_count == 2**free
                    assert weighted_count == 2**len(dirt) * 3**free
                    if not extra:
                        # Dropping the dirty-set condition lets unlisted overwritten
                        # locations supply misleading raw values on another challenge.
                        if any(replay(program,x,alt,record,255) is True
                               for alt in symbols if alt != y):
                            mutations.add("unlisted dirty address exposed")
                        bad, rr, pp = boundary(states, events, cut, raw, False, False)
                        hh = bit_set(rr)
                        assert not hh & bit_set(pp)
                        if any(replay(program,x,alt,bad,hh) is True
                               for alt in symbols if alt != y):
                            mutations.add("equal challenge store forgotten")
        # Cut selection can differ with the matching input. Check that merging
        # records that actually have multiple matching origins remains sound.
        for (h,record), members in grouped.items():
            if len({x for x,_ in members}) <= 1:
                continue
            shared_groups += 1
            unequal_times += int(len({cut for _,cut in members}) > 1)
            for x,_ in members:
                for alt in symbols:
                    if replay(program,x,alt,record,h) is True:
                        assert alt == syndrome(x)
    assert unequal_times > 0 and mutations == {
        "guard omitted", "unlisted dirty address exposed", "equal challenge store forgotten"}
    print(f"{matches} completed matching replays, {checks} guarded cross-challenges, "
          f"{shared_groups} shared records ({unequal_times} with unequal cut times), "
          "3 broken variants falsified")


if __name__ == "__main__":
    main()
