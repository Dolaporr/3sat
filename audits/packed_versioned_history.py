"""Compare chronological RAM semantics with the packed pattern-extrema verifier."""

from collections import Counter, defaultdict
from itertools import product


def canonical(events):
    memory = defaultdict(int)
    version = defaultdict(int)
    annotations = []
    for key, write, value in events:
        if not write and memory[key] != value:
            return None
        changed = bool(write and value != memory[key])
        if changed:
            memory[key] = value
            version[key] += 1
        annotations.append((changed, version[key]))
    return tuple(annotations)


def pattern_extrema(records, width):
    """Expand each distinct block just once, retaining the partial last block."""
    patterns = {}
    for start in range(0, len(records), width):
        chunk = tuple(records[start:start + width])
        count, first, _ = patterns.get(chunk, (0, start, start))
        patterns[chunk] = count + 1, first, start
    totals = {}
    for chunk, (times, start, end) in patterns.items():
        for offset, item in enumerate(chunk):
            first = start + offset
            last = end + offset
            old_count, old_first, old_last = totals.get(item, (0, first, last))
            totals[item] = old_count + times, min(first, old_first), max(last, old_last)
    return totals


def verify(events, annotations, cap, width):
    records = [(*event, *tag) for event, tag in zip(events, annotations)]
    if len(records) != len(events) or len(records) != len(annotations):
        return False
    writes = defaultdict(dict)
    uses = []
    for (key, write, value, changed, version), (count, first, last) in pattern_extrema(records, width).items():
        if version < 0 or version > cap:
            return False
        if changed:
            if not write or not version or count != 1 or version in writes[key]:
                return False
            writes[key][version] = first, value
        else:
            uses.append((key, version, value, first, last))
    for by_version in writes.values():
        previous_time, previous_value = -1, 0
        for version in range(1, len(by_version) + 1):
            if version not in by_version:
                return False
            time, value = by_version[version]
            if time <= previous_time or value == previous_value:
                return False
            previous_time, previous_value = time, value
    for key, version, value, first, last in uses:
        by_version = writes[key]
        if version > len(by_version):
            return False
        previous_time, previous_value = by_version.get(version, (-1, 0))
        next_time = by_version.get(version + 1, (len(records), 0))[0]
        if previous_value != value or not (previous_time < first <= last < next_time):
            return False
    return True


def canonical_phase(events, cap):
    memory = defaultdict(int)
    dirty = defaultdict(bool)
    version = Counter()
    tags = []
    for key, write, value in events:
        if write:
            if not dirty[key] and value != memory[key]:
                dirty[key] = True
                version[key] += 1
            memory[key] = value
        else:
            if value != memory[key]:
                return None
            dirty[key] = False
        if version[key] > cap:
            return None
        tags.append((dirty[key], version[key]))
    return tuple(tags)


def phase_verify(events, annotations, cap, width):
    if len(events) != len(annotations):
        return False
    records = [(*event, *tag) for event, tag in zip(events, annotations)]
    groups = defaultdict(list)
    versions = defaultdict(set)
    for (key, write, value, dirty, version), (_, first, last) in pattern_extrema(records, width).items():
        if version > cap or version < 0 or (dirty and (not write or not version)):
            return False
        groups[key, version, dirty].append((first, last, write, value))
        versions[key].add(version)
    for key, used in versions.items():
        previous_end, stable_value = -1, 0
        for version in range(max(used) + 1):
            dirty = groups[key, version, True]
            stable = groups[key, version, False]
            if version:
                if not dirty:
                    return False
                first = min(dirty)
                last = max(dirty, key=lambda hit: hit[1])
                if first[0] <= previous_end or first[3] == stable_value:
                    return False
                previous_end, stable_value = last[1], last[3]
            if stable:
                first = min(stable)
                if first[0] <= previous_end or (version and first[2]):
                    return False
                if any(value != stable_value for _, _, _, value in stable):
                    return False
                previous_end = max(hit[1] for hit in stable)
            elif version and version < max(used):
                return False
    return True


def main():
    possibilities = list(product(range(2), range(2), range(2)))
    count = 0
    for events in product(possibilities, repeat=3):
        expected = canonical(events)
        for tags in product(product((False, True), range(3)), repeat=len(events)):
            got = verify(events, tags, cap=2, width=2)
            assert got == (expected == tags)
            count += 1
    periodic = [(0, 1, 1), (1, 0, 0), (0, 0, 1), (2, 1, 0)] * 100
    periodic += [(0, 1, 0), (0, 0, 0), (1, 0, 0)]
    valid = canonical(periodic)
    assert valid is not None
    for width in (1, 2, 3, 4, 7, 17):
        assert verify(periodic, valid, 2, width)
        assert not verify(periodic, valid, 1, width)
        totals = pattern_extrema(periodic, width)
        assert {k: v[0] for k, v in totals.items()} == dict(Counter(periodic))
        for event, (_, first, last) in totals.items():
            assert first == periodic.index(event)
            assert last == len(periodic) - 1 - periodic[::-1].index(event)
    print(f"{count} three-event annotated histories and six repeated-pattern chunkings passed")
    mixed_count = 0
    for events in product(possibilities, repeat=3):
        expected = canonical_phase(events, 1)
        for tags in product(product((False, True), range(2)), repeat=len(events)):
            assert phase_verify(events, tags, 1, 2) == (expected == tags)
            mixed_count += 1
    alternating = [(0, 1, i % 2) for i in range(32)] + [(0, 0, 1)]
    tags = canonical_phase(alternating, 1)
    assert tags is not None and phase_verify(alternating, tags, 1, 3)
    alternating[-1] = (0, 0, 0)
    assert not phase_verify(alternating, tags, 1, 3)
    print(f"{mixed_count} phase-annotated histories and a one-read, many-change trace passed")


if __name__ == "__main__":
    main()
