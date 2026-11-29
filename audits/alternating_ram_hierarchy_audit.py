"""Audit the alternating game-tree De Morgan duality and the 2-level radix-trie
universal alternating interpreter `U_alt` (with players swapped and verdicts flipped)
used to prove `A_RAM not in ATIME^word_RAM[o(N)]` and `A_RAM not in DTIME^W_RAM[o(N log N)]`.
"""
import random


# ---------------------------------------------------------------------------
# 1. Exhaustive / randomized audit of GameTree minimax duality (∃ <-> ∀, v -> !v)
# ---------------------------------------------------------------------------

def eval_tree(node):
    kind = node[0]
    if kind == "leaf":
        return node[1]
    if kind == "exists":
        return any(eval_tree(c) for c in node[1])
    if kind == "forall":
        return all(eval_tree(c) for c in node[1])
    raise ValueError(kind)


def dual_tree(node):
    kind = node[0]
    if kind == "leaf":
        return ("leaf", not node[1])
    if kind == "exists":
        return ("forall", [dual_tree(c) for c in node[1]])
    if kind == "forall":
        return ("exists", [dual_tree(c) for c in node[1]])
    raise ValueError(kind)


def random_game_tree(rng, depth, max_branch=4):
    if depth == 0 or (depth > 0 and rng.random() < 0.2):
        return ("leaf", bool(rng.randrange(2)))
    kind = rng.choice(("exists", "forall"))
    k = rng.randint(0, max_branch)
    return (kind, [random_game_tree(rng, depth - 1, max_branch) for _ in range(k)])


# ---------------------------------------------------------------------------
# 2. 2-level H-way radix trie inside w-bit host memory for U_alt
#    (full w-bit guest addressing with O(1) host ops per guest load/store)
# ---------------------------------------------------------------------------

class TwoLevelInterpreterTrie:
    def __init__(self, half_bits):
        self.half_bits = half_bits
        self.H = 1 << half_bits
        self.mask_H = self.H - 1
        self.mask_w = (1 << (2 * half_bits)) - 1
        self.mem = {}
        # [0, H) reserved for interpreter state/code; [H, 2H) is root directory
        self.root_base = self.H
        self.next_base = 2 * self.H
        self.host_ops = 0

    def load(self, addr):
        assert 0 <= addr <= self.mask_w
        hi = (addr >> self.half_bits) & self.mask_H
        lo = addr & self.mask_H
        self.host_ops += 1
        leaf_base = self.mem.get(self.root_base + hi, 0)
        if leaf_base == 0:
            return 0
        self.host_ops += 1
        return self.mem.get(leaf_base + lo, 0)

    def store(self, addr, val):
        assert 0 <= addr <= self.mask_w
        assert 0 <= val <= self.mask_w
        hi = (addr >> self.half_bits) & self.mask_H
        lo = addr & self.mask_H
        self.host_ops += 1
        leaf_base = self.mem.get(self.root_base + hi, 0)
        if leaf_base == 0:
            leaf_base = self.next_base
            self.next_base += self.H
            self.host_ops += 1
            self.mem[self.root_base + hi] = leaf_base
        self.host_ops += 1
        self.mem[leaf_base + lo] = val


def audit_all():
    rng = random.Random(20261129)
    # 1. Check 1,000 random alternating game trees (including empty children lists)
    for _ in range(1000):
        t = random_game_tree(rng, depth=5, max_branch=4)
        assert eval_tree(dual_tree(t)) == (not eval_tree(t))

    # 2. Check 2-level radix trie on 1,000 random full-width operations at w = 24
    half_bits = 12
    trie = TwoLevelInterpreterTrie(half_bits)
    ref = {}
    M = 1 << (2 * half_bits)
    ops = 1000
    for _ in range(ops):
        if rng.random() < 0.5 or not ref:
            a = rng.randrange(M)
            v = rng.randrange(M)
            trie.store(a, v)
            ref[a] = v
        else:
            a = rng.choice(list(ref.keys())) if rng.random() < 0.7 else rng.randrange(M)
            assert trie.load(a) == ref.get(a, 0)
    # Verify exact capacity bound: next_base <= (ops + 2) * H < H^2 and host_ops <= 3 * ops
    assert trie.next_base <= (ops + 2) * trie.H < trie.H * trie.H
    assert trie.host_ops <= 3 * ops
    return 1000, ops, trie.host_ops


if __name__ == "__main__":
    n_trees, n_ops, host_ops = audit_all()
    print("alternating game-tree duality trees checked:", n_trees)
    print("2-level interpreter trie ops and total host ops:", n_ops, host_ops)
