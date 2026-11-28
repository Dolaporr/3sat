"""Check exact histories against independent bin interleaving and attack reverse choices."""

from functools import lru_cache
from itertools import product


def successors(word):
    letter = 'ab'[(len(word) - word.count('#')) % 2]
    for i in range(1, len(word)):
        if word[i] != '#':
            continue
        yield word[:i] + letter + word[i:]
        if word[i-1] == '#':
            yield word[:i] + '#' + word[i:]


def shuffle(bins):
    @lru_cache(None)
    def possible(cursor):
        t = sum(cursor)
        if t == total:
            return True
        for j, n in enumerate(cursor):
            if n < len(bins[j]) and bins[j][n] == 'ab'[t % 2]:
                if possible(cursor[:j] + (n+1,) + cursor[j+1:]):
                    return True
        return False
    total = sum(map(len, bins))
    return possible((0,) * len(bins))


def main():
    reachable = {'##'}
    first = {}
    for n in range(2, 11):
        following = {y for x in reachable for y in successors(x)}
        for inside in product('#ab', repeat=n-2):
            x = '#' + ''.join(inside) + '#'
            assert (x in reachable) == shuffle(x.split('#')[1:-1])
            if x not in reachable and any(y in following for y in successors(x)):
                first.setdefault((n - x.count('#')) % 2, n)
        reachable = following
    assert first == {0: 5, 1: 6}
    for r in range(1, 5):
        for h in range(1, 5):
            families = [
                (['a'*h]*r + ['b'*(r*h)+'a'*h, 'b'*(h-1)], 'a'),
                (['b'*h]*r + ['a'*(r*h+1)+'b'*h, 'a'*(h-1)], 'b')]
            for bins, end in families:
                assert shuffle(bins)
                for i, word in enumerate(bins):
                    if word.endswith(end):
                        assert shuffle(bins[:i] + [word[:-1]] + bins[i+1:]) == (i == r)
    print('Exact histories through length ten and all 32 reservoir examples passed')


if __name__ == '__main__':
    main()
