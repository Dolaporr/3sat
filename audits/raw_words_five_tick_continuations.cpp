// Exhaust five further native instructions after the two full nibbles are in
// registers. The optional xyz case also grants the one-bit tail initially.
#define PINNED_NINE_NO_MAIN
#include "pinned_nine_bit_clock_from_memory.cpp"

// The sample verifier uses the scalar opcode tables initialized above.
#include "word_plane_three_tick_search.hpp"

namespace raw_five {
using Col = array<uint8_t, 512>;
using Memory = array<Col, 16>;
struct State {
  vector<Col> reg;
  Memory mem;
  Col tail_read{};
  array<bool, 3> live{true, true, true};
};
struct Action {
  int kind, a, b, op;
};
array<Col, 16> literal;
array<Col, 3> phys;
Col label, sensitive, needs_tail;
vector<int> all_rows;
bool scalar_only = false;
uint64_t terminals = 0, fast_refutations = 0, scalar_fallbacks = 0;
const Col &operand(const State &s, int n) {
  return n < 16 ? literal[n] : s.reg[n - 16];
}
bool equal(const Col &a, const Col &b, const vector<int> &d) {
  return all_of(d.begin(), d.end(), [&](int i) { return a[i] == b[i]; });
}
bool pure(const vector<int> &d) {
  return d.empty() || all_of(d.begin(), d.end(),
                             [&](int i) { return label[i] == label[d[0]]; });
}
Col value(const State &s, Action ac) {
  const auto &a = operand(s, ac.a);
  const auto &b = operand(s, ac.b);
  Col out{};
  if (ac.kind == 1)
    for (int i : all_rows)
      out[i] = s.mem[a[i]][i];
  else
    for (int i : all_rows)
      out[i] = tables.op[ac.op][a[i]][b[i]];
  return out;
}
bool alias(const State &s, const Col &v, const vector<int> &d) {
  for (int j = 0; j < 16 + int(s.reg.size()); j++)
    if (equal(v, operand(s, j), d))
      return true;
  return false;
}
array<vector<int>, 2> split(const State &s, const vector<int> &d, Action ac) {
  array<vector<int>, 2> parts;
  const auto &a = operand(s, ac.a);
  const auto &b = operand(s, ac.b);
  for (int i : d)
    parts[tables.cmp[ac.op][a[i]][b[i]]].push_back(i);
  return parts;
}
bool piecewise(const State &s, const Col &v, const vector<int> &d) {
  int n = 16 + s.reg.size();
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++)
      if (a >= 16 || b >= 16)
        for (int k = 0; k < 3; k++) {
          auto p = split(s, d, {3, a, b, k});
          if (!p[0].empty() && !p[1].empty() && alias(s, v, p[0]) &&
              alias(s, v, p[1]))
            return true;
        }
  return false;
}
vector<Action> actions(const State &s, const vector<int> &d, bool initial) {
  int n = 16 + s.reg.size();
  set<vector<uint8_t>> words, tests;
  set<vector<int>> memories;
  vector<Action> out;
  auto key = [&](const Col &v) {
    vector<uint8_t> w;
    w.reserve(d.size());
    for (int i : d)
      w.push_back(v[i]);
    return w;
  };
  for (int j = 0; j < n; j++)
    words.insert(key(operand(s, j)));
  for (int a = 0; a < n; a++) {
    Action act{1, a, 0, 0};
    if (words.insert(key(value(s, act))).second)
      out.push_back(act);
  }
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++) {
      const auto &v = operand(s, a);
      const auto &w = operand(s, b);
      if (a >= 16 || b >= 16) {
        for (int k = 0; k < 3; k++) {
          vector<uint8_t> truth;
          truth.reserve(d.size());
          int q = tables.cmp[k][v[d[0]]][w[d[0]]];
          bool varies = false;
          for (int i : d) {
            int y = tables.cmp[k][v[i]][w[i]] ^ q;
            truth.push_back(y);
            varies |= y;
          }
          if (varies && tests.insert(truth).second)
            out.push_back({3, a, b, k});
        }
        for (int k = 0; k < 24; k++) {
          Action ac{0, a, b, k};
          auto t = value(s, ac);
          if (words.insert(key(t)).second && (!initial || !piecewise(s, t, d)))
            out.push_back(ac);
        }
      }
      vector<int> delta;
      bool destroys = false;
      for (int i : d) {
        if (v[i] == 2 && !s.tail_read[i] && needs_tail[i]) {
          destroys = true;
          break;
        }
        if (s.mem[v[i]][i] != w[i])
          delta.push_back((16 * i + v[i]) * 16 + w[i]);
      }
      if (!destroys && !delta.empty() && memories.insert(delta).second)
        out.push_back({2, a, b, 0});
    }
  return out;
}
array<vector<int>, 3> projection(const vector<int> &d) {
  array<vector<int>, 3> p;
  for (int i : d) {
    p[phys[2][i]].push_back(i);
    if (sensitive[i])
      p[2].push_back(i);
  }
  return p;
}
unsigned available(const State &s, const vector<int> &d) {
  unsigned out = 0;
  for (int i : d) {
    int b = phys[2][i], v = label[i];
    if (s.live[b])
      out |= 1u << (2 * b + v);
    if (s.live[2] && sensitive[i] && v)
      out |= 16u;
  }
  return out;
}
State next(const State &s, const vector<int> &d, const array<vector<int>, 3> &p,
           Action ac) {
  State t = s;
  const auto &a = operand(s, ac.a);
  const auto &b = operand(s, ac.b);
  if (ac.kind <= 1) {
    auto w = value(s, ac);
    for (int j = 0; j < 3; j++)
      if (t.live[j] && !p[j].empty() && alias(s, w, p[j]))
        t.live[j] = false;
    t.reg.push_back(w);
    if (ac.kind == 1)
      for (int i : d)
        t.tail_read[i] |= a[i] == 2;
  } else {
    for (int j = 0; j < 3; j++)
      if (t.live[j] && !p[j].empty() &&
          all_of(p[j].begin(), p[j].end(),
                 [&](int i) { return s.mem[a[i]][i] == b[i]; }))
        t.live[j] = false;
    for (int i : d)
      t.mem[a[i]][i] = b[i];
  }
  return t;
}
bool scalar(const State &s, const vector<int> &d) {
  prefix_search::State q{};
  q.regs.resize(s.reg.size());
  vector<int> ids(d.size());
  iota(ids.begin(), ids.end(), 0);
  for (size_t j = 0; j < d.size(); j++) {
    int i = d[j];
    prefix_search::output[j] = label[i];
    for (int k = 0; k < 16; k++)
      q.memory[k][j] = s.mem[k][i];
    for (size_t k = 0; k < s.reg.size(); k++)
      q.regs[k][j] = s.reg[k][i];
  }
  return prefix_search::two_or_three(q, ids, 2388, 3);
}
bool sample64(const State &s, const vector<int> &d) {
  if (scalar_only)
    return scalar(s, d);
  qbits::Fit f;
  f.yes = 0;
  for (int j = 0; j < 64; j++)
    f.yes |= uint64_t(label[d[j % d.size()]]) << j;
  f.no = ~f.yes;
  auto pack = [&](const Col &v) {
    qbits::Word t{};
    for (int j = 0; j < 64; j++)
      for (int k = 0; k < 4; k++)
        t[k] |= uint64_t((v[d[j % d.size()]] >> k) & 1) << j;
    return t;
  };
  for (int k = 0; k < 16; k++) {
    f.basic.push_back(qbits::word(k));
    f.memory[k] = pack(s.mem[k]);
  }
  for (const auto &v : s.reg) {
    auto w = pack(v);
    if (find(f.basic.begin(), f.basic.end(), w) == f.basic.end()) {
      f.basic.push_back(w);
      f.live.push_back(w);
    }
  }
  return f.check(3);
}
bool fresh_three(const State &s, const vector<int> &d) {
  if (d.size() <= 64)
    return sample64(s, d);
  array<vector<int>, 2> side;
  for (int i : d)
    side[label[i]].push_back(i);
  for (unsigned seed : {734221u, 771937u, 991738u}) {
    auto group = side;
    mt19937 rng(seed);
    for (auto &g : group)
      shuffle(g.begin(), g.end(), rng);
    size_t np = min<size_t>(32, group[1].size()),
           nn = min<size_t>(64 - np, group[0].size());
    np = min<size_t>(64 - nn, group[1].size());
    vector<int> sample;
    for (size_t j = 0; j < max(np, nn); j++) {
      if (j < np)
        sample.push_back(group[1][j]);
      if (j < nn)
        sample.push_back(group[0][j]);
    }
    if (!sample64(s, sample)) {
      fast_refutations++;
      return false;
    }
  }
  scalar_fallbacks++;
  for (unsigned seed :
       {837729u, 9252741u, 917984u, 3472u, 801177u, 10873u, 813u, 707u}) {
    auto sample = d;
    shuffle(sample.begin(), sample.end(), mt19937(seed));
    if (sample.size() > 121)
      sample.resize(121);
    if (!scalar(s, sample))
      return false;
  }
  return true;
}
unordered_map<string, bool> seen_three;
bool three(const State &s, const vector<int> &d) {
  string k;
  k.reserve(d.size() * (4 + s.reg.size()));
  auto put = [&](int v) {
    k.push_back(char(v & 255));
    k.push_back(char(v >> 8));
  };
  put(d.size());
  put(s.reg.size());
  for (int i : d)
    put(i);
  for (auto &w : s.reg)
    for (int i : d)
      k.push_back(char(w[i]));
  for (int a = 0; a < 16; a++)
    for (int i : d)
      if (s.mem[a][i] != (a < 3 ? phys[a][i] : 0)) {
        put((a << 9) + i);
        k.push_back(char(s.mem[a][i]));
      }
  auto it = seen_three.find(k);
  if (it != seen_three.end())
    return it->second;
  terminals++;
  bool ok = fresh_three(s, d);
  if (seen_three.size() >= 100000)
    seen_three.clear();
  seen_three.emplace(std::move(k), ok);
  return ok;
}
bool search(const State &, const vector<int> &, int, unsigned);
bool apply(const State &s, const vector<int> &d, int ticks, unsigned want,
           const array<vector<int>, 3> &p, Action ac) {
  if (ac.kind != 3)
    return search(next(s, d, p, ac), d, ticks - 1, want);
  auto sides = split(s, d, ac);
  if (sides[0].size() > sides[1].size())
    swap(sides[0], sides[1]);
  array<State, 2> t = {s, s};
  unsigned avail[2];
  for (int k = 0; k < 2; k++) {
    for (int j = 0; j < 3; j++)
      if (!p[j].empty() &&
          includes(sides[k].begin(), sides[k].end(), p[j].begin(), p[j].end()))
        t[k].live[j] = false;
    avail[k] = available(t[k], sides[k]) & want;
  }
  if ((avail[0] | avail[1]) != want)
    return false;
  unsigned l = want & ~avail[1], r = want & ~avail[0], either = want & ~(l | r);
  if (ticks == 4)
    return search(t[0], sides[0], 3, l | either) &&
           search(t[1], sides[1], 3, r);
  for (unsigned a = either;; a = (a - 1) & either) {
    if (search(t[0], sides[0], ticks - 1, l | a) &&
        search(t[1], sides[1], ticks - 1, r | (either ^ a)))
      return true;
    if (!a)
      return false;
  }
}
bool search(const State &s, const vector<int> &d, int ticks, unsigned want) {
  if ((available(s, d) & want) != want)
    return false;
  if (pure(d))
    return true;
  if (ticks == 3)
    return three(s, d);
  auto p = projection(d);
  for (auto a : actions(s, d, false))
    if (apply(s, d, ticks, want, p, a))
      return true;
  return false;
}
int replay(bool xyz, int shard, int count) {
  State root{};
  for (int k = 0; k < 16; k++)
    literal[k].fill(k);
  for (int i = 0; i < 512; i++) {
    all_rows.push_back(i);
    int x = i % 16, y = i / 16 % 16, z = i / 256;
    phys[0][i] = x;
    phys[1][i] = y;
    phys[2][i] = z;
    label[i] = physical_cover({x, y, z}, 1);
    needs_tail[i] = label[i] != physical_cover({x, y, 1 - z}, 1);
    sensitive[i] = z && x >= 4 && y >= 4 && !physical_cover({x, y, 0}, 1);
  }
  for (int a = 0; a < 16; a++)
    root.mem[a] = a < 3 ? phys[a] : literal[0];
  root.reg = {phys[0], phys[1]};
  if (xyz) {
    root.reg.push_back(phys[2]);
    root.tail_read.fill(1);
  }
  auto p = projection(all_rows);
  auto aa = actions(root, all_rows, true);
  int checked = 0, open = 0;
  for (int i = shard; i < int(aa.size()); i += count) {
    seen_three.clear();
    terminals = fast_refutations = scalar_fallbacks = 0;
    auto a = aa[i];
    bool yes = apply(root, all_rows, 5, 31, p, a);
    checked++;
    open += yes;
    cout << "effect " << i << " op " << a.kind << "," << a.a << "," << a.b
         << "," << a.op << " unresolved " << yes << " suffixes " << terminals
         << endl;
  }
  cout << "DONE inventory " << aa.size() << " checked " << checked
       << " unresolved " << open << endl;
  return open != 0;
}
// The scalar interpreter calculates each truth-table entry independently of
// the bit-sliced formulas. Every generated suffix control fits in one word,
// so a comparison here uses the identical full row set in both engines.
int controls() {
  for (int a = 0; a < 16; ++a) {
    for (int b = 0; b < 16; ++b) {
      const auto x = qbits::word(a);
      const auto y = qbits::word(b);
      for (int k = 0; k < 24; ++k)
        if (qbits::apply(k, x, y) != qbits::word(tables.op[k][a][b]))
          return 1;
      const array<bool, 5> expected = {
          a == b, a < b, a > b, (a ^ 8) < (b ^ 8), (a ^ 8) > (b ^ 8)};
      const auto actual = qbits::comp(x, y);
      for (int k = 0; k < 5; ++k)
        if (actual[k] != (expected[k] ? ~uint64_t(0) : uint64_t(0)))
          return 1;
    }
  }
  mt19937 rng(830519);
  int positive = 0, negative = 0;
  for (int trial = 0; trial < 54; ++trial) {
    State st{};
    vector<int> d(32 + trial % 33);
    iota(d.begin(), d.end(), 0);
    st.reg.resize(2 + trial % 3);
    for (int row : d) {
      for (auto &w : st.reg)
        w[row] = rng() % 16;
      for (auto &cell : st.mem)
        cell[row] = rng() % 16;
      const int a = st.reg[0][row], b = st.reg[1][row];
      const int u = tables.op[(trial * 7) % 24][a][b];
      const int v = tables.op[(trial * 13 + 3) % 24][b][a];
      switch (trial % 6) {
      case 0: label[row] = rng() & 1; break;
      case 1: label[row] = (u ^ 8) < (v ^ 8); break;
      case 2: label[row] = (a == b ? 9 : st.mem[b][row]) < a; break;
      case 3: label[row] = st.mem[u][row] >= b; break;
      case 4: label[row] = a < b ? u == b : v < a; break;
      default: label[row] = u < 7 ? a < b : b == 12; break;
      }
    }
    const bool packed = sample64(st, d), interpreted = scalar(st, d);
    if (packed != interpreted || (trial % 6 != 0 && !packed)) {
      cerr << "suffix control disagreed on trial " << trial << '\n';
      return 1;
    }
    positive += packed;
    negative += !packed;
  }
  if (!positive || !negative)
    return 1;
  cout << "controls 6144 numerical 1280 comparison 54 suffix, "
       << positive << " feasible " << negative << " infeasible\n";
  return 0;
}
} // namespace raw_five
int main(int argc, char **argv) {
  if (argc == 2 && string(argv[1]) == "--controls")
    return raw_five::controls();
  if (argc < 2 || argc > 5)
    return 2;
  string mode = argv[1];
  if (mode != "xy" && mode != "xyz")
    return 2;
  int shard = argc > 2 ? stoi(argv[2]) : 0,
      count = argc > 3 ? stoi(argv[3]) : 1;
  if (shard < 0 || count <= shard)
    return 2;
  if (argc == 5) {
    if (string(argv[4]) != "--scalar")
      return 2;
    raw_five::scalar_only = true;
  }
  return raw_five::replay(mode == "xyz", shard, count);
}
