"""Compare two F3 rules against exact sets of all forward histories."""


def rule(left, right, quadratic):
    return ((left + 1 - (left - right) ** 2) if quadratic else (left + 1)) % 3


def accepts(word, quadratic):
    if word[0] != 0 or word[-1] != 0:
        return False
    if quadratic and len(word) == 2:
        return True
    height = 0
    last_change = 0
    stop = len(word) if quadratic else len(word) - 1
    for i in range(1, stop):
        last_change = (word[i] - word[i - 1] + 1) % 3 - 1
        height += last_change
        if height < (0 if quadratic else 1):
            return False
    return not quadratic or (height == 0 and last_change == -1)


def check(quadratic):
    from itertools import product
    family = {(0, 0)}
    tested = 0
    for n in range(2, 12):
        for inside in product(range(3), repeat=n - 2):
            word = (0, *inside, 0)
            assert (word in family) == accepts(word, quadratic)
            tested += 1
        if n < 11:
            family = {word[:i] + (rule(word[i-1], word[i], quadratic),) + word[i:]
                      for word in family for i in range(1, n)}
    return tested


if __name__ == '__main__':
    print('Affirmative and negative candidates checked for both rules:', check(False) + check(True))
