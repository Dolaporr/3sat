// Exact native suffix search on a supplied domain of at most 64 rows.
// The two-register predicate tables enumerate every unary/binary ALU followed
// by a literal or register comparison. A genuinely third live source is covered
// by the three-register table. The first-stage cut enumeration and the explicit
// scratch transition cover the other three-instruction shapes.
#pragma once
#include <unordered_map>
#include <unordered_set>
namespace qbits {
#include "native_four_bit_planes.hpp"
using Bits = uint64_t;
constexpr Bits ALL = ~Bits(0);
using Reg = std::vector<Word>;
using MC = std::array<Word, 16>;
struct UHash {
  size_t operator()(const Word &a) const noexcept {
    uint64_t h = a[0] * 0x9e3779b97f4a7c15ULL;
    h ^= a[1] + (h << 6) + (h >> 2);
    h ^= a[2] + (h << 6) + (h >> 2);
    h ^= a[3] + (h << 6) + (h >> 2);
    return h;
  }
};
Word word(int a) {
  return {(a & 1) ? ALL : 0, (a & 2) ? ALL : 0, (a & 4) ? ALL : 0,
          (a & 8) ? ALL : 0};
}
Word apply(int k, const Word &a, const Word &b) {
  if (k < 20)
    return operation(k, a, b, ALL);
  Word rem{}, quot{};
  Bits nonzero = b[0] | b[1] | b[2] | b[3];
  for (int d = 3; d >= 0; d--) {
    Bits ov = rem[3];
    rem = {a[d], rem[0], rem[1], rem[2]};
    Bits take = ov | ~less(rem, b, false);
    auto dif = operation(Sub, rem, b, ALL);
    for (int j = 0; j < 4; j++)
      rem[j] = mux(take, dif[j], rem[j]);
    quot[d] = take;
  }
  if (k == 20) {
    for (auto &p : quot)
      p &= nonzero;
    return quot;
  }
  if (k == 21)
    return quot;
  if (k == 22) {
    for (auto &p : rem)
      p &= nonzero;
    return rem;
  }
  return rem;
}
inline std::array<Bits, 5> comp(const Word &a, const Word &b) {
  Bits e0 = a[0] ^ b[0], e1 = a[1] ^ b[1], e2 = a[2] ^ b[2], e3 = a[3] ^ b[3];
  Bits eq = ~(e0 | e1 | e2 | e3);
  Bits lt = mux(e1, b[1], e0 & b[0]);
  lt = mux(e2, b[2], lt);
  lt = mux(e3, b[3], lt);
  Bits gt = ~(eq | lt);
  return {eq, lt, gt, lt ^ e3, gt ^ e3};
}
Word read(const Word &a, const MC &mem) {
  Word out{};
  for (int j = 0; j < 16; j++) {
    Bits u = equal(a, word(j), ALL);
    if (u)
      for (int k = 0; k < 4; k++)
        out[k] |= u & mem[j][k];
  }
  return out;
}
using F = std::vector<Bits>;
void uniq(F &a) {
  std::sort(a.begin(), a.end());
  a.erase(std::unique(a.begin(), a.end()), a.end());
}
// Finite two- and three-register predicate catalogues for the final ALU
// and comparison. Bit position j always denotes the same native program
// across every sampled input row.
namespace dpred {
using u64 = uint64_t;
template <size_t N> struct HashArray {
  size_t operator()(std::array<uint16_t, N> const &a) const {
    size_t h = 0;
    for (auto x : a)
      h = h * 0x9e3779b97f4a7c15ULL + x;
    return h;
  }
};
struct DBS {
  std::vector<u64> bits[2];
  int nwords = 0, entries = 0;
  void prepare(int n, int e) {
    nwords = (n + 63) / 64;
    entries = e;
    for (auto &v : bits)
      v.resize(size_t(e) * nwords);
  }
  void set(int id, int row, int y) {
    bits[y][size_t(row) * nwords + id / 64] |= u64(1) << (id % 64);
  }
  bool query(const uint16_t addr[], const uint8_t lab[], int count) const {
    if (!nwords)
      return false;
    const u64 *p[64];
    for (int i = 0; i < count; i++)
      p[i] = bits[lab[i]].data() + size_t(addr[i]) * nwords;
    for (int block = 0; block < nwords; block++) {
      u64 q = p[0][block];
      int i = 1;
      for (; q && i + 3 < count; i += 4)
        q &= p[i][block] & p[i + 1][block] & p[i + 2][block] & p[i + 3][block];
      for (; q && i < count; i++)
        q &= p[i][block];
      if (q)
        return true;
    }
    return false;
  }
};
template <int V> using Truth = std::array<uint16_t, V>;
using Tab2 = Truth<16>;
using RegTab = std::array<uint8_t, 256>;
inline uint8_t compare(int k, int a, int b) {
  if (k == 0)
    return a == b;
  if (k == 1)
    return a < b;
  if (k == 2)
    return a > b;
  if (k == 3)
    return (a ^ 8) < (b ^ 8);
  return (a ^ 8) > (b ^ 8);
}
struct Catalog {
  DBS two, three;
  Catalog() {
    std::array<RegTab, 18> raw;
    for (int j = 0; j < 18; j++)
      for (int x = 0; x < 16; x++)
        for (int a = 0; a < 16; a++)
          raw[j][16 * x + a] = j == 16 ? x : j == 17 ? a : j;
    std::set<RegTab> stage;
    for (int a = 0; a < 18; a++)
      for (int b = 0; b < 18; b++)
        if (a >= 16 || b >= 16)
          for (int k = 0; k < 24; k++) {
            RegTab v;
            for (int i = 0; i < 256; i++)
              v[i] = ::tables.op[k][raw[a][i]][raw[b][i]];
            stage.insert(v);
          }
    std::unordered_set<Tab2, HashArray<16>> uniq;
    for (const auto &w : stage)
      for (const auto &v : raw)
        for (int k = 0; k < 5; k++) {
          Tab2 a{};
          for (int i = 0; i < 256; i++)
            a[i / 16] |= compare(k, w[i], v[i]) << (i % 16);
          uniq.insert(a);
          for (auto &e : a)
            e = ~e;
          uniq.insert(a);
        }
    two.prepare(uniq.size(), 256);
    int id = 0;
    for (auto &a : uniq) {
      for (int i = 0; i < 256; i++)
        two.set(id, i, (a[i / 16] >> (i % 16)) & 1);
      id++;
    }
    // Only binary ALU tables with two distinct sources need a third live word.
    std::set<RegTab> binary;
    for (int ix = 0; ix <= 1; ix++)
      for (int k = 0; k < 24; k++) {
        RegTab a{};
        for (int x = 0; x < 16; x++)
          for (int y = 0; y < 16; y++)
            a[16 * x + y] = ::tables.op[k][ix ? y : x][ix ? x : y];
        binary.insert(a);
      }
    three.prepare(10 * binary.size(), 4096);
    id = 0;
    for (auto &tb : binary)
      for (int k = 0; k < 5; k++)
        for (int pol = 0; pol <= 1; pol++) {
          for (int i = 0; i < 256; i++)
            for (int b = 0; b < 16; b++)
              three.set(id, 16 * i + b, compare(k, tb[i], b) ^ pol);
          id++;
        }
  }
};
inline const Catalog &data() {
  static const Catalog d;
  return d;
}
using Values = std::array<uint8_t, 64>;
Values unpack(const Word &w) {
  Values v{};
  for (int i = 0; i < 64; i++)
    for (int k = 0; k < 4; k++)
      v[i] |= ((w[k] >> i) & 1) << k;
  return v;
}
struct Last {
  std::vector<Values> base;
  Values lab{};
  Last(const Reg &regs, Bits yes) {
    for (auto &a : regs)
      base.push_back(unpack(a));
    if (base.empty())
      base.push_back(Values{});
    for (int i = 0; i < 64; i++)
      lab[i] = (yes >> i) & 1;
  }
  bool check(const Word &r) const {
    auto reg = unpack(r);
    auto &db = data();
    uint16_t ad2[64], ad3[64];
    for (size_t i = 0; i < base.size(); i++) {
      const auto &a = base[i];
      uint16_t seen[2][16]{};
      bool collide = false;
      for (int j = 0; j < 64; j++) {
        ad2[j] = 16 * reg[j] + a[j];
        uint16_t val = 1u << a[j];
        int y = lab[j];
        collide |= (seen[1 - y][reg[j]] & val) != 0;
        seen[y][reg[j]] |= val;
      }
      if (!collide && db.two.query(ad2, lab.data(), 64))
        return true;
      for (size_t j = 0; j < base.size(); j++)
        if (i != j) {
          const auto &b = base[j];
          for (int l = 0; l < 64; l++)
            ad3[l] = 16 * ad2[l] + b[l];
          if (db.three.query(ad3, lab.data(), 64))
            return true;
        }
    }
    return false;
  }
};
// Any single raw ALU followed by one native comparison on an arbitrary
// branch area. Include all literal/single-source expressions in the two-input
// catalogue, then genuinely three-source predicates in the other catalogue.
bool on_area(const Reg &live, Bits yes, Bits area) {
  if (!(yes & area) || !(~yes & area))
    return true;
  std::vector<Values> vals;
  for (const Word &v : live)
    vals.push_back(unpack(v));
  if (vals.empty())
    vals.push_back({});
  uint8_t lab[64];
  int ix[64], n = 0;
  while (area) {
    int k = __builtin_ctzll(area);
    area &= area - 1;
    ix[n] = k;
    lab[n++] = (yes >> k) & 1;
  }
  const auto &db = data();
  uint16_t ab[64], abc[64];
  for (size_t i = 0; i < vals.size(); i++)
    for (size_t j = i; j < vals.size(); j++) {
      for (int l = 0; l < n; l++) {
        int k = ix[l];
        ab[l] = 16 * vals[i][k] + vals[j][k];
      }
      if (db.two.query(ab, lab, n))
        return true;
      if (i == j)
        continue;
      for (size_t h = 0; h < vals.size(); h++)
        if (h != i && h != j) {
          for (int l = 0; l < n; l++)
            abc[l] = 16 * ab[l] + vals[h][ix[l]];
          if (db.three.query(abc, lab, n))
            return true;
        }
    }
  return false;
}

} // namespace dpred

struct Fit {
  Bits yes, no;
  F pred0, bad0;
  Reg basic, live;
  MC memory;
  bool good(Bits g) const { return g == yes || g == no; }
  inline bool pair(const Word &a, const Word &b) const {
    for (auto g : comp(a, b))
      if (good(g))
        return true;
    return false;
  }
  // A comparison against a literal is an equality or an order threshold.
  bool one(const Word &a) const {
    if (!yes || !no)
      return true;
    // Equality with a literal only if all values on one outcome coincide.

    for (Bits s : {yes, no}) {
      Bits e = ALL;
      for (int k = 0; k < 4; k++) {
        if ((s & a[k]) == 0)
          e &= ~a[k];
        else if ((s & ~a[k]) == 0)
          e &= a[k];
        else {
          e = 0;
          break;
        }
      }
      if (e == s)
        return true;
    }
    // Recover extrema in unsigned and signed orders by narrowing bitwise.
    for (int orient = 0; orient < 2; orient++) {
      Bits p = yes, n = no;
      for (int k = 3; k >= 0; k--) {
        Bits v = a[k];
        if (k == 3 && orient)
          v = ~v;
        Bits pv = p & v, nz = n & ~v;
        if (pv && !nz) {
          p = pv;
          n = n & v;
        } else if (!pv && nz) {
          p = p & ~v;
          n = nz;
        } else if (pv && nz) {
          p = 0;
          break;
        } else
          return true; // max(YES) bit 0; min(NO) bit 1.
      }
      p = no;
      n = yes;
      for (int k = 3; k >= 0; k--) {
        Bits v = a[k];
        if (k == 3 && orient)
          v = ~v;
        Bits pv = p & v, nz = n & ~v;
        if (pv && !nz) {
          p = pv;
          n = n & v;
        } else if (!pv && nz) {
          p = p & ~v;
          n = nz;
        } else if (pv && nz) {
          p = 0;
          break;
        } else
          return true;
      }
    }
    return false;
  }
  bool last(const Word &w, const Word *extra = nullptr) const {
    for (const auto &a : live)
      if (pair(a, w))
        return true;
    return (extra && pair(*extra, w)) || one(w);
  }
  static bool can(const F &errors, Bits area) {
    for (auto b : errors)
      if ((b & area) == 0)
        return true;
    return false;
  }
  F errs(const F &preds) const {
    F out;
    out.reserve(2 * preds.size());
    for (auto c : preds) {
      out.push_back(yes ^ c);
      out.push_back(no ^ c);
    }
    return out;
  }
  bool two(const F &gs, const F &errors, Bits area) const {
    for (Bits g : gs)
      if (can(errors, g & area) && can(errors, ~g & area))
        return true;
    return false;
  }
  bool check(int ticks) {
    if (!yes || !no)
      return true;
    for (size_t a = 0; a < basic.size(); a++)
      for (size_t b = 0; b < a; b++)
        for (auto c : comp(basic[a], basic[b]))
          pred0.push_back(std::min(c, ~c));
    uniq(pred0);
    bad0 = errs(pred0);
    if (two(pred0, bad0, ALL))
      return true;
    std::unordered_set<Word, UHash> used;
    used.reserve(3000);
    Reg stage;
    auto add = [&](const Word &v) {
      if (used.insert(v).second)
        stage.push_back(v);
    };
    for (auto &u : basic) {
      add(read(u, memory));
      for (auto &v : basic) {
        if (&u < basic.data() + 16 && &v < basic.data() + 16)
          continue;
        for (int k = 0; k < 24; k++)
          add(apply(k, u, v));
      }
    }
    if (ticks == 2) {
      for (auto &w : stage)
        if (last(w))
          return true;
      return false;
    }
    F loadcuts;
    for (auto &v : basic) {
      auto w = read(v, memory);
      for (auto &b : basic)
        for (auto g : comp(w, b))
          loadcuts.push_back(std::min(g, ~g));
    }
    uniq(loadcuts);
    auto loaderr = errs(loadcuts);
    auto area_two = [&](Bits ar) {
      return two(pred0, bad0, ar) || can(loaderr, ar) ||
             dpred::on_area(live, yes, ar);
    };
    for (auto c : pred0)
      if (area_two(c) && area_two(~c))
        return true;
    for (auto &w : stage) {
      F fresh;
      fresh.reserve(5 * basic.size());
      for (auto &v : basic)
        for (auto g : comp(w, v))
          fresh.push_back(std::min(g, ~g));
      uniq(fresh);
      F errors = errs(fresh);
      for (auto c : fresh)
        if ((can(errors, c) || can(bad0, c)) &&
            (can(errors, ~c) || can(bad0, ~c)))
          return true;
    }
    // Two independent numerical results can be followed by a comparison.
    for (size_t i = 0; i < stage.size(); i++) {
      if (last(stage[i]))
        return true;
      for (size_t j = 0; j < i; j++)
        if (pair(stage[i], stage[j]))
          return true;
    }
    dpred::Last catalog(live, yes);
    for (auto &w : stage)
      if (catalog.check(w) || last(read(w, memory), &w))
        return true;
    for (auto &ptr : basic) {
      auto prev = read(ptr, memory);
      for (auto &addr : basic) {
        Bits match = equal(ptr, addr, ALL);
        if (!match)
          continue;
        for (auto &val : basic) {
          Word r;
          for (int k = 0; k < 4; k++)
            r[k] = mux(match, val[k], prev[k]);
          if (last(r))
            return true;
        }
      }
    }
    return false;
  }
};
} // namespace qbits
