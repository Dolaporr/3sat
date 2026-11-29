"""Exhaust small memory histories, parity restrictions and narrow-CNF supports."""
from itertools import combinations, product


def stores(event, addr):
    return event[0] == 'W' and event[1] == addr


def bare_conditions(events, initial):
    for i, (op, addr, val) in enumerate(events):
        if op != 'R':
            continue
        if val != initial[addr] and not any(stores(e, addr) for e in events[:i]):
            return False
        for j in range(i):
            if stores(events[j], addr) and events[j][2] != val:
                if not any(stores(e, addr) for e in events[j+1:i]):
                    return False
    return True


def augmented_read(events, initial, i, source):
    op, addr, val = events[i]
    assert op == 'R'
    if source == -1:
        return initial[addr] == val and not any(stores(e, addr) for e in events[:i])
    return (0 <= source < i and stores(events[source], addr)
            and events[source][2] == val
            and not any(stores(e, addr) for e in events[source+1:i]))


def memory_tests():
    alphabet = list(product('RW', (0, 1), (0, 1)))
    count = 0
    for events in product(alphabet, repeat=4):
        for initial in product((0, 1), repeat=2):
            memory = list(initial)
            producer = [-1, -1]
            ok = True
            for i, (op, addr, val) in enumerate(events):
                if op == 'W':
                    memory[addr], producer[addr] = val, i
                else:
                    agrees = (memory[addr] == val)
                    valid_sources = [j for j in range(-1, len(events))
                                     if augmented_read(events, initial, i, j)]
                    assert valid_sources == ([producer[addr]] if agrees else [])
                    ok = ok and agrees
            assert bare_conditions(events, initial) == ok
            count += 1
    return count


def rail_value(x, y, length):
    jy = 0
    for i in range(0, length, 2):
        u, v = (y >> i) & 1, (y >> (i + 1)) & 1
        jy |= v << i | (u ^ v) << (i + 1)
    return (x & y).bit_count() % 2 | ((x & jy).bit_count() % 2 << 1)


def parity_tests():
    length = 6
    count = 0
    for y in range(1 << length):
        for d in (1, 2, 3):
            active = sum(1 << i for i in range(0, length, 2) if ((y >> i) & 3) == d)
            for x in range(1 << length):
                base = rail_value(x & ~active, y, length)
                score = rail_value(x, y, length)
                assert score == (base ^ (d if (x & active).bit_count() % 2 else 0))
                if score == d:
                    assert base in (0, d)
                count += 1
    return count


def ppz_tests():
    count = 0
    for n in (1, 2, 3, 4):
        points = range(1 << n)
        for parity in (0, 1):
            side = [x for x in points if x.bit_count() % 2 == parity]
            for indicator in range(1 << len(side)):
                support = {v for i, v in enumerate(side) if (indicator >> i) & 1}
                for width in range(1, n + 1):
                    closure = set(points)
                    for bits in combinations(range(n), width):
                        mask = sum(1 << i for i in bits)
                        seen = {x & mask for x in support}
                        closure &= {x for x in points if x & mask in seen}
                    if closure == support:
                        assert len(support)**width <= 1 << (n * (width - 1))
                    count += 1
    return count


if __name__ == '__main__':
    print(memory_tests(), 'signed memory histories with bare and augmented checks')
    print(parity_tests(), 'two-rail parity restrictions')
    print(ppz_tests(), 'support and width cases for the coding inequality')
