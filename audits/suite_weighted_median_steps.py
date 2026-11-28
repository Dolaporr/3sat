"""Check the exact membership fallback and the per-suite median-pivot charge."""

from itertools import product
from random import Random


def weighted_tree(children):
    if not children:
        return None
    total = sum(len(group) for _, group in children)
    left = 0
    for pivot, (key, group) in enumerate(children):
        right = total - left - len(group)
        if 2 * right <= total:
            assert 2 * left <= total
            return (key, trie(group), weighted_tree(children[:pivot]),
                    weighted_tree(children[pivot + 1:]))
        left += len(group)
    raise AssertionError('nonempty list has no median')


def trie(files):
    if len(files[0][0]) == 0:
        assert len(files) == 1
        return files[0][1]
    groups = {}
    for words, label in files:
        groups.setdefault(words[0], []).append((words[1:], label))
    return weighted_tree(sorted(groups.items()))


def recognize(tree, words):
    steps = 0
    for value in words:
        steps += 1
        while tree is not None:
            pivot, matched, left, right = tree
            steps += 1
            if value == pivot:
                tree = matched
                break
            steps += 1
            tree = left if value < pivot else right
        else:
            return None, steps
    return tree, steps


def check(suite, domain):
    files = {words: bool(sum(words) % 2) for words in suite}
    tree = trie(list(files.items()))
    for words in domain:
        result, cost = recognize(tree, words)
        if words in files:
            assert result == files[words]
            misses, remainder = divmod(cost - 2 * len(words), 2)
            assert remainder == 0 and 2**misses <= len(suite)
        else:
            assert result is None


def main():
    n = 0
    for alphabet, width in ((3, 2), (2, 3)):
        domain = list(product(range(alphabet), repeat=width))
        for mask in range(1, 1 << len(domain)):
            suite = [x for i, x in enumerate(domain) if (mask >> i) & 1]
            check(suite, domain)
            n += 1
    rng = Random(1763)
    domain = list(product(range(5), repeat=3))
    for _ in range(250):
        check(rng.sample(domain, rng.randrange(1, len(domain) + 1)), domain)
        n += 1
    print(f'{n} suites, every member timed and every nonmember sent to fallback')
    for w in range(32, 513, 16):
        b = 1 << w
        a = 8 * (b // w)
        max_log_size = 2 * b // w**2
        lower = 2 * ((b - 8 + w - 1) // w - 256)
        upper = 2 * ((b + a + w + 15) // (w + 16)) + 2 * max_log_size + 2
        assert (lower - upper) * w**2 >= 3 * b
    print('Exact rounded word-count inequality passed at widths 32 through 512')


if __name__ == '__main__':
    main()
