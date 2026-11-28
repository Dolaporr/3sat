"""Enumerate every four-condition replay that fits the native source slots at 23 bits."""
from functools import reduce
from itertools import combinations, product
from operator import and_

import numpy as np

from adjacent_width_native_clock_audit import operation


TARGET = (9, 17, 13, 29, 4)
WITNESSES = [
    46181, 46195, 46629, 504937, 734985, 832937, 833069, 833193, 898601, 960045,
    960169, 963707, 964133, 964141, 964265, 964357, 964370, 973939, 982123, 982125,
    982132, 1095205, 1553513, 1717897, 1758761, 1999401, 2001108, 2007436, 2012325, 2012364,
    2012556, 2012620, 2012708, 2012709, 2012746, 2012812, 2015781, 2016805, 2020897, 2020905,
    2045482, 2080361, 2143781, 2266657, 2553401, 2764329, 2807337, 2862633, 2866729, 2993705,
    3036713, 3048613, 3051047, 3057193, 3058889, 3059081, 3059177, 3059242, 3059243, 3059305,
    3059433, 3060901, 3060948, 3061239, 3061258, 3061285, 3061413, 3061487, 3061735, 3065381,
    3077177, 3094058, 3120521, 3120681, 3124713, 3126665, 3126825, 3128875, 3128937, 3145275,
    3650665, 3880713, 3887881, 3938057, 4042281, 4077065, 4077096, 4077106, 4077108, 4077321,
    4078121, 4084489, 4086313, 4090409, 4102914, 4102921, 4109426, 4109427, 4110025, 4110082,
    4110098, 4110100, 4110442, 4111114, 4117268, 4119090, 4119314, 4125225, 4127849, 4141609,
    4142185, 4142601, 4142632, 4142634, 4142638, 4142642, 4142644, 4142665, 4142793, 4142857,
    4142868, 4150025, 4151849, 4151858, 4152073, 4236845, 4331849, 4426985, 4437865, 4502697,
    4503101, 4633657, 4634169, 4650025, 4650105, 4650537, 4650553, 4820201, 4820519, 4820521,
    4820543, 4828711, 4830761, 4831081, 4841001, 4845119, 4896041, 4896553, 4962153, 4994441,
    4994596, 5027209, 5027373, 5060142, 5095017, 5126697, 5126698, 5147903, 5148201, 5148211,
    5148521, 5148649, 5150001, 5150505, 5152515, 5152617, 5153161, 5153316, 5154341, 5154349,
    5154477, 5155374, 5157912, 5157945, 5158143, 5158286, 5158333, 5158436, 5158443, 5158445,
    5158446, 5158457, 5158461, 5158505, 5158569, 5158639, 5158689, 5158697, 5158761, 5160489,
    5160491, 5160553, 5160555, 5162541, 5166481, 5166889, 5168691, 5169001, 5173801, 5174329,
    5174825, 5174841, 5223977, 5226089, 5387816, 5387817, 5388041, 5504105, 5766249, 6139433,
    6141673, 6172777, 6173193, 6173225, 6173800, 6173801, 6173812, 6173819, 6174248, 6174249,
    6174250, 6174258, 6174260, 6174472, 6174473, 6175274, 6181641, 6183474, 6192233, 6200073,
    6205545, 6205992, 6205993, 6206217, 6206579, 6206986, 6206994, 6206996, 6207017, 6207028,
    6207049, 6207050, 6208041, 6215794, 6216233, 6216242, 6216244, 6216466, 6225001, 6225002,
    6225011, 6225019, 6238761, 6239753, 6239784, 6239785, 6239786, 6239794, 6239796, 6239817,
    6240009, 6249001, 6257769, 6766121, 6796843, 6958633, 7056937, 7058979, 7061033, 7187657,
    7187945, 7188009, 7190249, 7204407, 7204415, 7204841, 7253193, 7253385, 7253481, 7253543,
    7253546, 7253547, 7253567, 7253609, 7253737, 7255243, 7255433, 7255543, 7255653, 7255658,
    7255753, 7256039, 7257291, 7257642, 7257643, 7257705, 7263787, 7314985, 7319081, 7321193,
    7782953, 8009353, 8107401, 8205418, 8205710, 8206890, 8208777, 8210825, 8298889, 8303838,
    8304009, 8304202, 8313386, 8322154,
]

def encode(row):
    return sum(int(v) << (5*i) for i, v in enumerate(row))


def accepts(file):
    return ((file & 2047) & (file >> 11)) == 0 and file >> 11 != 4095


def feasible(kinds):
    # Each tuple is (raw slots, can discharge the guard, candidate first-load addresses).
    if len(kinds) == 4 and not any(guard for _, guard, _ in kinds):
        return False
    raw = sum(slots for slots, _, _ in kinds)
    numeric = [ports for _, guard, ports in kinds if not guard]
    # -1 pays a later operand for this computed value.
    return any(raw + choices.count(-1) <= 8 and
               len({a for a in choices if a >= 0}) == len(choices) - choices.count(-1)
               for choices in product(*[(-1, *ports) for ports in numeric]))


def main():
    assert accepts(encode(TARGET))
    for i, v in enumerate(TARGET):
        assert v >= 5 or v == i
        assert any(not accepts(encode(TARGET[:i] + (u,) + TARGET[i+1:]))
                   for u in range(8 if i == 4 else 32))
    assert WITNESSES and all(0 <= v < 2**23 and not accepts(v) for v in WITNESSES)
    rows = np.array(WITNESSES)
    words = [(rows >> (5*i)) & 31 for i in range(5)]
    by_mask = {}

    def add(passes, slots, guard, port=None):
        packed = np.packbits(passes, bitorder='little')
        mask = int.from_bytes(packed.tobytes(), 'little')
        cost, can_guard, ports = by_mask.setdefault(mask, [2, False, set()])
        by_mask[mask] = [min(slots, cost), can_guard or guard, ports]
        if port is not None:
            ports.add(port)

    for i in range(5):
        add(words[i] == TARGET[i], 1, True)
    for i, j in combinations(range(5), 2):
        for a, b in ((i, j), (j, i)):
            for op in range(20):
                r = int(operation(op, TARGET[a], TARGET[b]))
                matches = operation(op, words[a], words[b]) == r
                port = r if r < 5 and r not in (i, j) else None
                add(matches, 2, op >= 14, port)

    # A half contains at most two criteria. Index the half-masks by each
    # surviving negative row, to enumerate exactly the pairs with empty meet.
    masks = list(by_mask)
    universe = (1 << len(rows)) - 1
    halves = [s for n in range(3) for s in combinations(range(len(masks)), n)]
    meets = [reduce(and_, (masks[i] for i in s), universe) for s in halves]
    allowing = [0] * len(rows)
    for h, m in enumerate(meets):
        bit = 1 << h
        while m:
            low = m & -m
            allowing[low.bit_length() - 1] |= bit
            m ^= low

    all_halves = (1 << len(halves)) - 1
    count = 0
    checked = set()
    for h, m in enumerate(meets):
        others = all_halves >> h << h
        while m and others:
            low = m & -m
            others &= ~allowing[low.bit_length() - 1]
            m ^= low
        while others:
            low = others & -others
            other = low.bit_length() - 1
            ids = tuple(sorted(set(halves[h] + halves[other])))
            if ids not in checked:
                checked.add(ids)
                assert not feasible([by_mask[masks[i]] for i in ids]), ids
                count += 1
            others ^= low
    print(f'{len(rows)} negative witnesses, {len(masks)} distinct criteria, '
          f'{count} covering subsets of size at most four, none fits the source slots')


if __name__ == '__main__':
    main()
