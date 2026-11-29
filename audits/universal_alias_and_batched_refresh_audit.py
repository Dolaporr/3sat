"""Audit the universal alias adversary, stretch amplification, and batched semantic refresh."""
from itertools import product


# ---------------------------------------------------------------------------
# 1. Universal alias adversary against EVERY stateless (even height-indexed)
#    local pair compressor C_h : {0,1}^{2W} -> {0,1}^W.
# ---------------------------------------------------------------------------

def build_universal_alias_decompressor(depth):
    """Build D_d on depth >= 3 where every even one-hot array e_{2m} and 0^{2^d}
    has an exact unpatched public root, yet ANY stateless (even height-indexed)
    local pair compressor C_h emits >= 2^{depth-1} - 1 distinct extension rules.

    Layout of public keys:
      0        -> (0, 0)   [all-zero subtree at every height]
      1        -> (0, 0)   [leaf value 1; leaf 0 is key 0]
      2 = a_L  -> (1, 0)   [height-1 alias for (1,0), valid on LEFT of height 2]
      3 = a_R  -> (1, 0)   [height-1 alias for (1,0), valid on RIGHT of height 2]
      4 = b_L  -> (a_L, 0) [height-2 public key for [1,0,0,0]]
      5 = b_R  -> (0, a_R) [height-2 public key for [0,0,1,0]]
      For h = 3..depth, for j in 0..2^{h-2}-1, for t in (0, 1):
        reg[h, j, t] encodes the length-2^h array with a single 1 at 4*j + 2*t.
    """
    assert depth >= 3
    expansion = {
        0: (0, 0),
        1: (0, 0),
        2: (1, 0),  # a_L
        3: (1, 0),  # a_R
        4: (2, 0),  # b_L -> [1, 0, 0, 0]
        5: (0, 3),  # b_R -> [0, 0, 1, 0]
    }
    reg = {
        (2, 0, 0): 4,
        (2, 0, 1): 5,
    }
    next_pub = 6
    for h in range(3, depth + 1):
        half_blocks = 1 << (h - 3)
        for j in range(1 << (h - 2)):
            for t in (0, 1):
                if j < half_blocks:
                    child = reg[(h - 1, j, t)]
                    pair = (child, 0)
                else:
                    child = reg[(h - 1, j - half_blocks, t)]
                    pair = (0, child)
                reg[(h, j, t)] = next_pub
                expansion[next_pub] = pair
                next_pub += 1
    return expansion, reg, next_pub


def eval_tree(expansion, root, depth, index):
    node = root
    for shift in reversed(range(depth)):
        bit = (index >> shift) & 1
        node = expansion[node][bit]
    return int(node == 1)


def check_universal_alias_adversary(depth):
    expansion, reg, first_ext = build_universal_alias_decompressor(depth)
    size = 1 << depth

    # First verify every even one-hot array e_{2m} and 0^{2^d} has an exact
    # unpatched public root.
    for idx in range(size):
        assert eval_tree(expansion, 0, depth, idx) == 0
    for j in range(1 << (depth - 2)):
        for t in (0, 1):
            target = 4 * j + 2 * t
            root = reg[(depth, j, t)]
            assert root < first_ext
            for idx in range(size):
                assert eval_tree(expansion, root, depth, idx) == int(idx == target)

    # Note that (1, 0) is the ONLY pair with multiple public preimages ({2, 3});
    # all other pairs in Im(D) have a unique public preimage. Thus EVERY
    # stateless height-indexed compressor C_h that succeeds whenever a public
    # preimage exists is completely specified on Im(D) by its choice c = C_1(1,0)
    # in {2, 3} (or failing/choosing an extension key, which is even worse).
    counts = {}
    for c1_choice in (2, 3, None):
        ext_exp = dict(expansion)
        # Build unique inverse for all public pairs except (1, 0)
        pub_inv = {}
        for k, pair in expansion.items():
            if k in (0, 1):
                continue
            if pair == (1, 0):
                continue
            assert pair not in pub_inv
            pub_inv[pair] = k
        pub_inv[(0, 0)] = 0
        if c1_choice is not None:
            pub_inv[(1, 0)] = c1_choice

        patch_inv = {}
        next_ext = first_ext

        def compress(pair):
            nonlocal next_ext
            if pair in pub_inv:
                return pub_inv[pair]
            if pair not in patch_inv:
                patch_inv[pair] = next_ext
                ext_exp[next_ext] = pair
                next_ext += 1
            return patch_inv[pair]

        def write(root, h, index, value):
            if h == 0:
                return value
            half = 1 << (h - 1)
            side, offset = divmod(index, half)
            children = list(ext_exp[root])
            children[side] = write(children[side], h - 1, offset, value)
            return compress(tuple(children))

        root = 0
        for m in range(size // 2):
            pos = 2 * m
            root = write(root, depth, pos, 1)
            for idx in range(size):
                assert eval_tree(ext_exp, root, depth, idx) == int(idx == pos)
            root = write(root, depth, pos, 0)
            assert root == 0

        emitted = next_ext - first_ext
        # Lower bound: sum_{h=2}^{depth} 2^{h-2} = 2^{depth-1} - 1
        assert emitted >= (1 << (depth - 1)) - 1
        counts[c1_choice] = emitted

    # Notice both valid public choices c1 in {2, 3} hit the exact bound 2^{d-1} - 1!
    assert counts[2] == (1 << (depth - 1)) - 1
    assert counts[3] == (1 << (depth - 1)) - 1
    assert counts[None] == (1 << depth) - 1
    return counts


# ---------------------------------------------------------------------------
# 2. Korten Lemma 15 stretch amplification: turn G : {0,1}^{W+1} -> {0,1}^{2W}
#    (D plus j already-found non-images) into stretch-2 H : {0,1}^{2W+2} -> {0,1}^{4W+4}
#    and verify that ANY non-image of H deterministically yields a NEW genuine
#    non-image of D distinct from all j previous ones (zero tag-bit artifacts!).
# ---------------------------------------------------------------------------

def amplify_and_extract(W, D_map, prev_nonimages):
    """Exact 3-step stretch amplification for W >= 5.
    G : {0,1}^{W+1} -> {0,1}^{2W}:
      G(0 || y) = D_map[y]   for y in {0..2^W - 1}
      G(1 || idx) = prev_nonimages[idx] if idx < len(prev_nonimages) else prev_nonimages[0]
    H : {0,1}^{2W+2} -> {0,1}^{4W+4}:
      Start with u0 of width m0 = 2W+2.
      Step 1: apply G to top W+1 bits -> width (2W) + (W+1) = 3W+1.
      Step 2: apply G to top W+1 bits -> width (2W) + (2W)  = 4W.
      Step 3: apply G to top W+1 bits -> width (2W) + (3W-1) = 5W-1 >= 4W+4 (for W >= 5).
      Take top 4W+4 bits.
    """
    assert W >= 5
    m_in = W + 1
    m_out = 2 * W
    assert len(prev_nonimages) <= (1 << W)

    G_inv = {}
    for y, out in D_map.items():
        G_inv.setdefault(out, y)  # MSB 0
    for idx, e in enumerate(prev_nonimages):
        assert e not in G_inv
        G_inv[e] = (1 << W) | idx

    def G(x):
        if (x >> W) == 0:
            return D_map[x & ((1 << W) - 1)]
        idx = x & ((1 << W) - 1)
        if idx < len(prev_nonimages):
            return prev_nonimages[idx]
        return prev_nonimages[0] if prev_nonimages else D_map[0]

    def step_expand(val, width):
        rem_w = width - m_in
        head = val >> rem_w
        tail = val & ((1 << rem_w) - 1)
        return (G(head) << rem_w) | tail, m_out + rem_w

    def H(u0):
        v1, w1 = step_expand(u0, 2 * W + 2)
        v2, w2 = step_expand(v1, w1)
        v3, w3 = step_expand(v2, w2)
        # Truncate to top 4W+4 bits (pad with 0 tail when inverting)
        shift = w3 - (4 * W + 4)
        return v3 >> shift, shift, w3

    def extract_G_nonimage(target_4w4):
        """Given target_4w4 not in Im(H), pad bottom (W-5) bits with 0 to width 5W-1
        and invert step 3 -> step 2 -> step 1. The first failure gives a certified
        non-image of G, hence a certified non-image of D outside prev_nonimages!"""
        w3 = 5 * W - 1
        shift = w3 - (4 * W + 4)
        cur = target_4w4 << shift
        width = w3
        for _ in range(3):
            rem_w = width - m_out
            head = cur >> rem_w
            tail = cur & ((1 << rem_w) - 1)
            if head not in G_inv:
                return head
            pre = G_inv[head]
            cur = (pre << rem_w) | tail
            width = m_in + rem_w
        return None  # means target_4w4 WAS in Im(H)

    return H, extract_G_nonimage


def check_stretch_amplification():
    W = 5
    # Deterministic pseudorandom D : {0,1}^5 -> {0,1}^{10}
    D_map = {y: ((y * 37 + 13) ^ (y * y * 7)) & ((1 << (2 * W)) - 1)
             for y in range(1 << W)}
    D_im = set(D_map.values())
    found = []
    # Iteratively find 16 genuinely distinct non-images of D using H-nonimages
    for round_idx in range(16):
        H, extract = amplify_and_extract(W, D_map, found)
        # Pick a deterministic candidate not in Im(H) by scanning small targets
        got = None
        for cand in range(round_idx * 17 + 3, 1 << (4 * W + 4)):
            res = extract(cand)
            if res is not None:
                got = res
                break
        assert got is not None
        assert got not in D_im
        assert got not in found
        found.append(got)
    assert len(set(found)) == 16
    return len(found)


# ---------------------------------------------------------------------------
# 3. Batched semantic refresh with buffer B, shared sparse rules P, and
#    approximate leaf repairs R: verify exact fidelity, B-cancellation,
#    and certified failure witness (t, sigma_prev, Buf).
# ---------------------------------------------------------------------------

def batched_refresh_sim(arrays, writes, budget_r, batch_B):
    """Simulate a sequence of writes (addr, val) on an array of length M
    using batched semantic refresh against decoder table `arrays` and
    approximate-root repair budget `budget_r`, refreshing every `batch_B` writes.
    """
    M = len(arrays[0])
    actual = [0] * M

    def find_rep(state):
        for root, arr in enumerate(arrays):
            diffs = {i: state[i] for i in range(M) if arr[i] != state[i]}
            if len(diffs) <= budget_r:
                return root, diffs
        return None

    init = find_rep(actual)
    if init is None:
        return ("FAIL", 0, None, {})
    sigma = init
    buf = {}
    refreshes = 0

    def read_sim(i):
        if i in buf:
            return buf[i]
        root, diffs = sigma
        return diffs[i] if i in diffs else arrays[root][i]

    for step, (addr, val) in enumerate(writes, start=1):
        actual[addr] = val
        buf[addr] = val
        # Check exact memory agreement before refresh
        for i in range(M):
            assert read_sim(i) == actual[i]
        if len(buf) >= batch_B:
            refreshes += 1
            # Reconstruct current array from (sigma, buf)
            cur = [read_sim(i) for i in range(M)]
            nxt = find_rep(cur)
            if nxt is None:
                # Certified witness (step, sigma_prev, buf) outside Im(Dec)!
                assert all(
                    sum(a != c for a, c in zip(arr, cur)) > budget_r
                    for arr in arrays
                )
                return ("FAIL", step, sigma, dict(buf), refreshes)
            sigma = nxt
            buf.clear()
            for i in range(M):
                assert read_sim(i) == actual[i]

    return ("OK", len(writes), sigma, dict(buf), refreshes)


def check_batched_refresh():
    # Decoder covering only arrays of Hamming weight <= 1 on length M = 8
    M = 8
    arrays = [[0] * M] + [[int(i == j) for i in range(M)] for j in range(M)]

    # Trace 1: stays within weight <= 2, budget_r = 1 -> succeeds with refreshes <= T/B
    trace_ok = [(0, 1), (1, 1), (0, 0), (2, 1), (1, 0), (3, 1), (2, 0), (4, 1)]
    for B in (1, 2, 3):
        res = batched_refresh_sim(arrays, trace_ok, budget_r=1, batch_B=B)
        assert res[0] == "OK"
        assert res[4] <= len(trace_ok) // B

    # Trace 2: reaches weight 3 -> MUST fail at refresh with certified witness
    trace_fail = [(0, 1), (1, 1), (2, 1), (3, 1)]
    res = batched_refresh_sim(arrays, trace_fail, budget_r=1, batch_B=3)
    assert res[0] == "FAIL"
    assert res[1] == 3
    # Verify witness (sigma_prev, buf) reconstructs weight-3 array outside Im(Dec)
    _, step, (root, diffs), buf, refreshes = res
    reconstructed = [
        buf[i] if i in buf else (diffs[i] if i in diffs else arrays[root][i])
        for i in range(M)
    ]
    assert sum(reconstructed) == 3
    assert refreshes == 1
    return step, refreshes


if __name__ == "__main__":
    alias_summary = {d: check_universal_alias_adversary(d) for d in range(3, 9)}
    print("universal alias adversary by depth (c1 -> emitted rules):", alias_summary)
    n_nonimg = check_stretch_amplification()
    print("stretch-amplified distinct non-images extracted:", n_nonimg)
    fail_step, fail_refreshes = check_batched_refresh()
    print("batched semantic refresh certified witness at step, refreshes:",
          fail_step, fail_refreshes)
