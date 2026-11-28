"""Compare all binary insertion expressions to exact reverse reachability through length 13."""

from itertools import product
import re


def expressions(mask):
    alpha, s, beta, t, v, delta, u, gamma = [bool(mask & (1 << i)) for i in range(8)]
    across_zero = s or v
    across_one = t or u
    p = "a*" if not beta else ("(?:a|cb*d)*" if across_one else "(?:a|cd)*")
    q = "b*" if not delta else ("(?:b|da*c)*" if across_zero else "(?:b|dc)*")
    subj = lambda exp, enabled: exp if enabled else ""
    c = subj(p, s) + "c" + subj(q, t)
    d = subj(q, u) + "d" + subj(p, v)
    a = p if alpha else "a"
    b = q if gamma else "b"
    if beta and not alpha:
        a += "|" + subj(p, s) + "c" + subj(q, across_one) + "d" + subj(p, v)
    if delta and not gamma:
        b += "|" + subj(q, u) + "d" + subj(p, across_zero) + "c" + subj(q, t)
    return [re.compile(exp) for exp in (a, c, d, b)]


def main():
    # First compute exactly which of the 256 rule sets admit each word. A reverse
    # step deletes a single internal bit whose triple is allowed in the rule set.
    masks = [sum(1 << r for r in range(256) if r & (1 << t)) for t in range(8)]
    reachable = {(a, b): (1 << 256) - 1 for a in range(2) for b in range(2)}
    recognizers = [expressions(r) for r in range(256)]
    cases = 0
    for length in range(2, 14):
        for word in product(range(2), repeat=length):
            if length > 2:
                result = 0
                for i in range(1, length - 1):
                    triple = (word[i-1] << 2) | (word[i] << 1) | word[i+1]
                    result |= masks[triple] & reachable[word[:i] + word[i+1:]]
                reachable[word] = result
            edge_word = "".join("acdb"[2*x + y] for x, y in zip(word, word[1:]))
            ix = 2*word[0] + word[-1]
            derived = sum(1 << r for r, regs in enumerate(recognizers) if regs[ix].fullmatch(edge_word))
            assert derived == reachable[word], (word, derived ^ reachable[word])
            cases += 256
    print(f"{cases:,} word/rule-set pairs have identical reachability and expression verdicts.")


if __name__ == "__main__":
    main()
