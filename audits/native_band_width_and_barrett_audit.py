"""Audit the complete width bookkeeping of Consequence (A) (Target U:
A_RAM not in DTIME_RAM[o(N log log N)]) and instrument the actual word steps
of the seeded write-once array with half-word limb Barrett hashing and a sparse
B-cell bit-scan table.
"""
import math
import random


# ---------------------------------------------------------------------------
# 1. Exact 4-digit Knuth Algorithm D unsigned division on 2-limb words
#    (guest width w(N) <= 2*w(n), host half-word base H = 2^(w(n)/2))
# ---------------------------------------------------------------------------

def knuth_div_4digit(u_val, v_val, half_bits):
    """Divide a 4-digit (2*w_host-bit) unsigned integer u_val by v_val > 0
    using base H = 2^half_bits, where native host operations operate on
    2-digit (w_host-bit) words."""
    H = 1 << half_bits
    mask_H = H - 1
    assert 0 <= u_val < H ** 4
    assert 0 < v_val < H ** 4

    # Split into 4 base-H digits (little-endian)
    u = [(u_val >> (half_bits * i)) & mask_H for i in range(4)]
    v = [(v_val >> (half_bits * i)) & mask_H for i in range(4)]

    # Strip leading zeros of v to get n_dig in {1..4}
    n = 4
    while n > 1 and v[n - 1] == 0:
        n -= 1

    # Single-digit divisor (n == 1): 4 native 2-digit / 1-digit divisions
    if n == 1:
        d = v[0]
        q = [0] * 4
        rem = 0
        for j in range(3, -1, -1):
            cur = (rem << half_bits) | u[j]
            q[j] = cur // d
            rem = cur % d
        q_val = sum(q[i] << (half_bits * i) for i in range(4))
        return q_val, rem

    # Multi-digit divisor (n in {2, 3, 4}): Knuth Algorithm D
    # Normalize so top digit of v has MSB = 1
    shift = half_bits - v[n - 1].bit_length()
    vn = [0] * n
    for i in range(n - 1, 0, -1):
        vn[i] = ((v[i] << shift) | (v[i - 1] >> (half_bits - shift) if shift else 0)) & mask_H
    vn[0] = (v[0] << shift) & mask_H

    un = [0] * 5
    un[4] = (u[3] >> (half_bits - shift)) if shift else 0
    for i in range(3, 0, -1):
        un[i] = ((u[i] << shift) | (u[i - 1] >> (half_bits - shift) if shift else 0)) & mask_H
    un[0] = (u[0] << shift) & mask_H

    m = 4 - n
    q = [0] * (m + 1)
    max_corr = 0
    for j in range(m, -1, -1):
        # Estimate qhat using native w_host-bit division (2-digit by 1-digit)
        num = (un[j + n] << half_bits) | un[j + n - 1]
        qhat = num // vn[n - 1]
        rhat = num % vn[n - 1]
        corr = 0
        while qhat >= H or (qhat * vn[n - 2] > ((rhat << half_bits) | un[j + n - 2])):
            qhat -= 1
            rhat += vn[n - 1]
            corr += 1
            if rhat >= H:
                break
        max_corr = max(max_corr, corr)

        # Multiply and subtract qhat * vn from un[j..j+n]
        borrow = 0
        for i in range(n):
            p = qhat * vn[i]
            t = un[j + i] - (p & mask_H) - borrow
            un[j + i] = t & mask_H
            borrow = (p >> half_bits) - (t >> half_bits)
        t = un[j + n] - borrow
        un[j + n] = t & mask_H

        q[j] = qhat
        if t < 0:
            # Rare add-back step (probability <= 2/H)
            q[j] -= 1
            carry = 0
            for i in range(n):
                s = un[j + i] + vn[i] + carry
                un[j + i] = s & mask_H
                carry = s >> half_bits
            un[j + n] = (un[j + n] + carry) & mask_H

    # Unnormalize remainder
    r = [0] * n
    for i in range(n - 1):
        r[i] = ((un[i] >> shift) | ((un[i + 1] << (half_bits - shift)) if shift else 0)) & mask_H
    r[n - 1] = un[n - 1] >> shift

    q_val = sum(q[i] << (half_bits * i) for i in range(m + 1))
    r_val = sum(r[i] << (half_bits * i) for i in range(n))
    return q_val, r_val


def audit_knuth_division():
    rng = random.Random(20261129)
    half_bits = 12  # w_host = 24, w_guest = 48 (4 base-4096 digits)
    H = 1 << half_bits
    M = H ** 4
    checked = 0

    # Corner cases (including classic Knuth add-back trigger!)
    corners = [
        (0, 1),
        (M - 1, 1),
        (M - 1, M - 1),
        (M - 1, H),
        (M - 1, H - 1),
        ((H // 2) * H**3 + (H // 2) * H**2, (H // 2) * H**2 + (H - 1) * H + (H - 1)),
        ((H - 1) * H**3 + (H - 2) * H**2, (H - 1) * H**2 + (H - 1) * H + (H - 1)),
    ]
    for u, v in corners:
        q, r = knuth_div_4digit(u, v, half_bits)
        assert (q, r) == divmod(u, v)
        checked += 1

    # Random cases spanning all 4 divisor-digit lengths
    for n_dig in range(1, 5):
        lo_v = 1 if n_dig == 1 else H ** (n_dig - 1)
        hi_v = H ** n_dig - 1
        for _ in range(1500):
            u = rng.randrange(M)
            v = rng.randint(lo_v, hi_v)
            q, r = knuth_div_4digit(u, v, half_bits)
            assert (q, r) == divmod(u, v)
            checked += 1
    return checked


# ---------------------------------------------------------------------------
# 2. Constant-depth 4-level radix trie in zero-initialized host memory
# ---------------------------------------------------------------------------

class FourLevelRadixTrie:
    """Simulate a 2*w_host-bit address space of 2*w_host-bit guest words inside
    zero-initialized w_host-bit host memory using 4 radix chunks of half_bits."""

    def __init__(self, half_bits):
        self.half_bits = half_bits
        self.H = 1 << half_bits
        self.mask_H = self.H - 1
        self.mask_w = (1 << (2 * half_bits)) - 1
        self.mem = {}  # sparse zero-initialized host memory
        # Root is block 1 (cells [H, 2H)); block 0 is reserved as null sentinel
        self.root_base = self.H
        self.next_base = 2 * self.H
        self.host_loads = 0
        self.host_stores = 0

    def _chunks(self, addr):
        return [(addr >> (self.half_bits * (3 - lvl))) & self.mask_H for lvl in range(4)]

    def load_guest(self, addr):
        c0, c1, c2, c3 = self._chunks(addr)
        base = self.root_base
        for c in (c0, c1, c2):
            self.host_loads += 1
            nxt = self.mem.get(base + c, 0)
            if nxt == 0:
                return 0
            base = nxt
        self.host_loads += 2
        lo = self.mem.get(base + 2 * c3, 0)
        hi = self.mem.get(base + 2 * c3 + 1, 0)
        return lo | (hi << (2 * self.half_bits))

    def store_guest(self, addr, val):
        c0, c1, c2, c3 = self._chunks(addr)
        base = self.root_base
        for lvl, c in enumerate((c0, c1, c2)):
            self.host_loads += 1
            nxt = self.mem.get(base + c, 0)
            if nxt == 0:
                nxt = self.next_base
                # Leaf block (lvl == 2) holds 2*H cells for (lo, hi); internal holds H cells
                self.next_base += (2 * self.H) if lvl == 2 else self.H
                self.host_stores += 1
                self.mem[base + c] = nxt
            base = nxt
        self.host_stores += 2
        self.mem[base + 2 * c3] = val & self.mask_w
        self.mem[base + 2 * c3 + 1] = (val >> (2 * self.half_bits)) & self.mask_w


def audit_radix_trie_and_virtual_input():
    half_bits = 12  # w_host = 24, w_guest = 48
    trie = FourLevelRadixTrie(half_bits)
    ref = {}
    rng = random.Random(20261129)
    M = 1 << (4 * half_bits)

    ops = 500
    for _ in range(ops):
        if rng.random() < 0.5 or not ref:
            addr = rng.randrange(M)
            val = rng.randrange(M)
            trie.store_guest(addr, val)
            ref[addr] = val
        else:
            addr = rng.choice(list(ref.keys())) if rng.random() < 0.7 else rng.randrange(M)
            assert trie.load_guest(addr) == ref.get(addr, 0)
    # Check exact cell-allocation bound: <= (5*ops + 1) * H < H^2
    assert trie.next_base <= (5 * ops + 2) * trie.H
    assert trie.host_loads <= 5 * ops
    assert trie.host_stores <= 5 * ops

    # Virtual input synthesis for Y = (prefix_bits || x_bits || 1^{s})
    prefix_bits = [1, 0, 1, 1, 0, 0, 1]
    x_bits = [rng.randrange(2) for _ in range(53)]
    s_ones = 137
    full_bits = prefix_bits + x_bits + [1] * s_ones
    w_guest = 24

    def pack_host(bits, w):
        words = []
        for off in range(0, len(bits), w):
            val = 0
            for b_i, bit in enumerate(bits[off:off + w]):
                val |= bit << b_i
            words.append(val)
        return words

    x_host = pack_host(x_bits, 12)  # host width = 12, guest width = 24

    def get_x_bit(pos):
        if pos < 0 or pos >= len(x_bits):
            return 0
        return (x_host[pos // 12] >> (pos % 12)) & 1

    def synth_guest_word(word_idx):
        start = word_idx * w_guest
        end = min(len(full_bits), start + w_guest)
        # Synthesize word directly from prefix constant, x_host, and unary ones mask
        out = 0
        p_len = len(prefix_bits)
        px_len = p_len + len(x_bits)
        for j in range(end - start):
            pos = start + j
            if pos < p_len:
                bit = prefix_bits[pos]
            elif pos < px_len:
                bit = get_x_bit(pos - p_len)
            else:
                bit = 1
            out |= bit << j
        return out

    expected_guest = pack_host(full_bits, w_guest)
    for idx, exp in enumerate(expected_guest):
        assert synth_guest_word(idx) == exp
    return ops, len(expected_guest)


# ---------------------------------------------------------------------------
# 3. Instrumented word-step simulator for the seeded write-once array
#    with half-word limb Barrett hashing and a sparse B-cell bit-scan table
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def next_prime(n):
    c = n + 1
    while not is_prime(c):
        c += 1
    return c


class InstrumentedSeededWArray:
    """Full Model-W write-once array implementing Section 4 of
    ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md:
    - half-word limb schoolbook multiplication & Barrett reduction (counted in word steps)
    - sparse B-cell bit-scan table TAB[2^i] = i (using u & (-u))
    - strict W-legality checker (every cell written <= 1 time, never loaded before written).
    """

    def __init__(self, w, beta, seed):
        assert w >= 20 and w % 2 == 0
        self.w = w
        self.beta = beta
        self.B = 1 << beta
        assert self.B * self.B <= w
        self.p, self.rho, self.a, self.b, self.c = seed
        self.k = w + 1
        self.half = w // 2
        self.mask_w = (1 << w) - 1
        self.mask_wp1 = (1 << (w + 1)) - 1
        self.mem = {}
        self.word_steps = 0
        self.probes = 0
        self.U = 0

        # Allocate sparse B-cell bit-scan table in upper half of address space
        self.tab_base = 1 << (w - 1)
        for i in range(self.B):
            self._store(self.tab_base + (1 << i), i)
            self.word_steps += 2

        # Regions by (kind, level)
        self.RS = w - math.ceil(math.log2(3 * (w // beta + 1))) - 1
        self.pres_ver = {}  # level -> (base_addr, num_words)
        self.runs = {}      # (level, r_idx) -> (entry_base, dir_base, n_coarse)
        self.run_clock = {} # (kind, level) -> next offset

    def _alloc_region(self, kind, level, size):
        key = (kind, level)
        off = self.run_clock.get(key, 0)
        assert off + size <= (1 << self.RS), "region overflow"
        self.run_clock[key] = off + size
        reg_id = kind * (self.w // self.beta + 1) + level
        return (reg_id << self.RS) + off

    def _store(self, addr, val):
        assert addr not in self.mem, f"W-VIOLATION: second write to {addr}"
        assert 0 <= val <= self.mask_w
        self.mem[addr] = val
        self.probes += 1
        self.word_steps += 1

    def _load(self, addr):
        assert addr in self.mem, f"W-VIOLATION: load unwritten {addr}"
        self.probes += 1
        self.word_steps += 1
        return self.mem[addr]

    def _barrett_reduce(self, z):
        # Model exact half-word limb operations: 6-limb x 3-limb -> fixed O(1) word steps
        self.word_steps += 18  # z1 shift, schoolbook z1*rho, qhat shift, qhat*p, subtract
        z1 = z >> (self.k - 1)
        qhat = (z1 * self.rho) >> (self.k + 1)
        r = z - qhat * self.p
        # Exactly two conditional subtractions (constant step count)
        self.word_steps += 4
        if r >= self.p:
            r -= self.p
        if r >= self.p:
            r -= self.p
        return r & self.mask_wp1

    def _hash(self, x):
        # h(x) = ((a*x + b)*x + c) mod p via 3 Barrett reductions
        t1 = self._barrett_reduce(self.a * x)
        t2 = self._barrett_reduce(t1 + self.b)
        t3 = self._barrett_reduce(t2 * x)
        h = self._barrett_reduce(t3 + self.c)
        self.word_steps += 4
        return h

    def _scan_bits(self, vec):
        """Iterate set bits of B-bit vector using u & (-u) and sparse B-cell table."""
        out = []
        u = vec & ((1 << self.B) - 1)
        while u:
            lsb = u & (-u)
            pos = self._load(self.tab_base + lsb)
            out.append(pos)
            u &= u - 1
            self.word_steps += 4
        return out

    def _presence_word_slot(self, fine_b):
        return fine_b >> self.beta, (fine_b & (self.B - 1)) * self.B

    def _build_level_run(self, level, entries):
        """Write sorted unique-address entries [(h', x, v)] into run slot r at `level`."""
        N = self.B ** level
        r = (self.U >> (level * self.beta)) & (self.B - 1)
        entry_base = self._alloc_region(0, level, 3 * max(1, len(entries)))
        dir_base = self._alloc_region(1, level, 2 * N)
        e_c = level * self.beta
        e_f = (level + 1) * self.beta
        shift_c = self.w - e_c
        shift_f = self.w - e_f

        # Write entries and coarse bucket starts/ends
        buckets = [[] for _ in range(N)]
        for h_prime, x, v in entries:
            buckets[h_prime >> shift_c].append((h_prime, x, v))
            self.word_steps += 2

        pos = 0
        fine_touched = set()
        for b_idx in range(N):
            start_off = pos
            for h_prime, x, v in buckets[b_idx]:
                self._store(entry_base + 3 * pos, h_prime)
                self._store(entry_base + 3 * pos + 1, x)
                self._store(entry_base + 3 * pos + 2, v)
                fine_touched.add(h_prime >> shift_f)
                pos += 1
                self.word_steps += 3
            self._store(dir_base + 2 * b_idx, start_off)
            self._store(dir_base + 2 * b_idx + 1, pos)
            self.word_steps += 2

        self.runs[(level, r)] = (entry_base, dir_base, N)

        # Write fresh presence version (size N words)
        new_pres = self._alloc_region(2, level, N)
        old_pres = self.pres_ver.get(level) if r > 0 else None
        bit_in_vec = self.B - 1 - r
        touched_by_word = {}
        for f_b in fine_touched:
            w_idx, bit_off = self._presence_word_slot(f_b)
            touched_by_word[w_idx] = touched_by_word.get(w_idx, 0) | (1 << (bit_off + bit_in_vec))
            self.word_steps += 3
        for w_idx in range(N):
            base_val = self._load(old_pres + w_idx) if old_pres is not None else 0
            self._store(new_pres + w_idx, base_val | touched_by_word.get(w_idx, 0))
            self.word_steps += 2
        self.pres_ver[level] = new_pres

    def update(self, x, v):
        h = self._hash(x)
        h_prime = h >> 1
        # Collect level-0..carry levels to merge
        carry_lvl = 0
        while ((self.U >> (carry_lvl * self.beta)) & (self.B - 1)) == self.B - 1:
            carry_lvl += 1

        if carry_lvl == 0:
            self._build_level_run(0, [(h_prime, x, v)])
        else:
            # Merge all runs from levels 0..carry_lvl-1 plus new item into carry_lvl
            # (newest wins on ties)
            latest = {}
            for lvl in range(carry_lvl - 1, -1, -1):
                for r in range(self.B - 1):
                    eb, db, N = self.runs[(lvl, r)]
                    # Scan coarse buckets in order
                    for b_idx in range(N):
                        s0 = self._load(db + 2 * b_idx)
                        s1 = self._load(db + 2 * b_idx + 1)
                        for off in range(s0, s1):
                            hp = self._load(eb + 3 * off)
                            kx = self._load(eb + 3 * off + 1)
                            kv = self._load(eb + 3 * off + 2)
                            latest[(hp, kx)] = kv
                            self.word_steps += 4
            latest[(h_prime, x)] = v
            merged = [(hp, kx, kv) for (hp, kx), kv in sorted(latest.items())]
            self._build_level_run(carry_lvl, merged)
            for lvl in range(carry_lvl):
                self.pres_ver.pop(lvl, None)
        self.U += 1
        self.word_steps += 3

    def read(self, q):
        h = self._hash(q)
        h_prime = h >> 1
        max_lvl = 0
        tmp = self.U
        while tmp > 0:
            max_lvl += 1
            tmp >>= self.beta
        for lvl in range(max_lvl):
            digit = (self.U >> (lvl * self.beta)) & (self.B - 1)
            if digit == 0:
                continue
            e_c = lvl * self.beta
            e_f = (lvl + 1) * self.beta
            c_b = h_prime >> (self.w - e_c)
            f_b = h_prime >> (self.w - e_f)
            w_idx, bit_off = self._presence_word_slot(f_b)
            pword = self._load(self.pres_ver[lvl] + w_idx)
            vec = (pword >> bit_off) & ((1 << self.B) - 1)
            self.word_steps += 6
            for bit_pos in self._scan_bits(vec):
                r = self.B - 1 - bit_pos
                eb, db, _ = self.runs[(lvl, r)]
                s0 = self._load(db + 2 * c_b)
                s1 = self._load(db + 2 * c_b + 1)
                for off in range(s0, s1):
                    hp = self._load(eb + 3 * off)
                    kx = self._load(eb + 3 * off + 1)
                    self.word_steps += 4
                    if (hp, kx) == (h_prime, q):
                        return self._load(eb + 3 * off + 2)
                    if (hp, kx) > (h_prime, q):
                        break
        return 0


def audit_instrumented_w_array():
    w, beta = 24, 2  # B = 4, B^2 = 16 <= 24
    p = next_prime(1 << w)
    rho = (1 << (2 * (w + 1))) // p
    rng = random.Random(20261129)
    n_ops = 400
    max_ratio = 0.0
    for family in ("uni", "rep", "ap", "cons", "hot", "absent"):
        a, b, c = rng.randrange(p), rng.randrange(p), rng.randrange(p)
        arr = InstrumentedSeededWArray(w, beta, (p, rho, a, b, c))
        ref = {}
        for t in range(n_ops):
            if family == "uni":
                x = rng.randrange(1 << 20)
                q = rng.randrange(1 << 20)
            elif family == "rep":
                x = (t % 16) * 7
                q = ((t % 16) * 7) + 1
            elif family == "ap":
                x = 100 + t * 32
                q = 100 + (t // 2) * 32
            elif family == "cons":
                x = t
                q = t // 2
            elif family == "hot":
                x = 42 if t % 2 == 0 else t
                q = 42
            else:
                x = 2 * t
                q = 2 * t + 1
            val = (t * 97 + 13) & ((1 << w) - 1)
            arr.update(x, val)
            ref[x] = val
            got = arr.read(q)
            assert got == ref.get(q, 0)
        denom = (2 * n_ops) * (math.floor(math.log(n_ops, 4)) + 1)
        max_ratio = max(max_ratio, arr.word_steps / denom)
    return round(max_ratio, 2)


if __name__ == "__main__":
    n_div = audit_knuth_division()
    trie_ops, virt_words = audit_radix_trie_and_virtual_input()
    w_ratio = audit_instrumented_w_array()
    print("4-digit Knuth Algorithm D divisions verified:", n_div)
    print("4-level radix trie ops & virtual input words verified:", trie_ops, virt_words)
    print("instrumented W-array (half-limb Barrett + sparse bit-scan) max word-steps/(ops*levels):", w_ratio)
