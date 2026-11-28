"""Compare the endpoint capacity test with explicit bit-word and cyclic rank maps."""

from collections import defaultdict


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def groups(width):
    strata = defaultdict(list)
    for word in range(1 << width):
        endpoints = (word & 1, word >> (width - 1))
        good = all((word >> j) & 3 for j in range(width - 1))
        strata[endpoints, good].append(word)
    return strata


def capacity(b, k):
    return ((1 << k) + 1) * fib(b) - fib(b + k) <= 1 << (b - 2)


def audit(k, b):
    source, target = groups(b), groups(b + k)
    count = (1 << k) + 1
    fits = all(len(xs) <= len(target[key]) <= count * len(xs)
               for key, xs in source.items())
    assert fits == capacity(b, k)
    if not fits:
        return
    images = [set() for _ in range(count)]
    for key, xs in source.items():
        ys = target[key]
        for j, image in enumerate(images):
            start = min(j * len(xs), len(ys) - len(xs))
            for i in range(len(xs)):
                image.add(ys[start + i])
    assert all(len(image) == 1 << b for image in images)
    assert len(set.union(*images)) == 1 << (b + k)


def main():
    for k in range(1, 4):
        threshold = next(b for b in range(4, 4*k+3) if capacity(b, k))
        for b in range(4, threshold + 1):
            audit(k, b)
    widths = [next(b for b in range(4, 4*k+3) if capacity(b, k))
              for k in range(1, 65)]
    assert widths[:8] == [4, 7, 11, 14, 18, 21, 25, 28]
    assert widths[-1] == 213
    print("All window strata through the sharp threshold for k=1,2,3; "
          "ranked covers replayed at the first feasible width; k=64 needs 213 bits.")


if __name__ == "__main__":
    main()
