// Complete eight-tick search after z=M[2], r=M[z]. Initial stores
// normalize as described in the accompanying note. This checker retains all
// stores after the canonical third instruction. Generic three-tick refutations
// use actual 121-row subsets. A positive result is reported as unresolved.
#define PINNED_NINE_NO_MAIN
#include "pinned_nine_bit_clock_from_memory.cpp"
namespace mixed_machine {
using Col = std::array<uint8_t, 512>;
using Memory = std::array<Col, 16>;
struct State {
  vector<Col> regs;
  Memory memory;
};
array<Col, 16> literal;
vector<int> allrows;
Col output, need;
const Col &source(const State &s, int a) {
  return a < 16 ? literal[a] : s.regs[a - 16];
}
Col load(const State &s, const Col &ad) {
  Col o{};
  for (int i : allrows)
    o[i] = s.memory[ad[i]][i];
  return o;
}
Col math(const Col &a, const Col &b, int k) {
  Col o{};
  for (int i : allrows)
    o[i] = tables.op[k][a[i]][b[i]];
  return o;
}
bool same(const Col &a, const Col &b, const vector<int> &rows) {
  return all_of(rows.begin(), rows.end(), [&](int i) { return a[i] == b[i]; });
}
bool decided(const vector<int> &rows) {
  return rows.empty() || all_of(rows.begin(), rows.end(), [&](int i) {
           return output[i] == output[rows.front()];
         });
}
bool piecewise(const Col &v, const State &s, const vector<int> &rows) {
  const int K = 16 + s.regs.size();
  for (int a = 0; a < K; a++)
    for (int b = 0; b < K; b++)
      for (int k = 0; k < 3; k++) {
        if (a < 16 && b < 16)
          continue;
        array<vector<int>, 2> part;
        for (int i : rows)
          part[tables.cmp[k][source(s, a)[i]][source(s, b)[i]]].push_back(i);
        if (part[0].empty() || part[1].empty())
          continue;
        auto known = [&](const vector<int> &d) {
          for (int j = 0; j < K; j++)
            if (same(v, source(s, j), d))
              return true;
          return false;
        };
        if (known(part[0]) && known(part[1]))
          return true;
      }
  return false;
}

} // namespace mixed_machine
namespace joint_search {
using namespace mixed_machine;
struct Action {
  int kind, a, b, k;
};
struct RS {
  State data;
  Col seen;
  array<int, 2> waste{};
};
uint64_t n2, nmay3;
array<unsigned, 32> fiber;
Col lineid, phys_missing, raw_missing, tailword, physical[3];
vector<array<int, 3>> allowed[65536];

void init_tables() {
  for (auto &forms : allowed)
    forms.clear();
  const array<unsigned, 4> wanted = {0xa8a0, 0xa800, 0xece0, 0xec00};
  array<array<int, 16>, 17> unary;
  for (int j = 0; j < 17; j++)
    for (int x = 0; x < 16; x++)
      unary[j][x] = j < 16 ? j : x;
  auto cm = [](auto &a, auto &b, int k) {
    int c = 0;
    for (int x = 0; x < 16; x++)
      c |= tables.op[k][a[x]][b[x]] << x;
    return c;
  };
  set<int> cuts;
  for (auto &a : unary)
    for (auto &b : unary)
      for (int k = 14; k < 17; k++) {
        int g = cm(a, b, k);
        cuts.insert(g);
        cuts.insert(65535 ^ g);
      }
  for (int a = 0; a < 17; a++)
    for (int b = 0; b < 17; b++)
      if (a == 16 || b == 16) {
        for (int k = 14; k < 17; k++) {
          int g = cm(unary[a], unary[b], k);
          for (int w : wanted) {
            auto hit = [&](int d) {
              for (int q : cuts)
                if (((q ^ w) & d) == 0)
                  return true;
              return false;
            };
            if (hit(g) && hit(65535 ^ g))
              allowed[w].push_back({k + 12, a, b});
          }
        }
        for (int k = 0; k < 24; k++) {
          array<int, 16> col;
          for (int x = 0; x < 16; x++)
            col[x] = tables.op[k][unary[a][x]][unary[b][x]];
          set<int> f;
          for (auto &r : unary)
            for (int j = 14; j < 17; j++)
              for (int bit : {cm(col, r, j), cm(r, col, j)}) {
                f.insert(bit);
                f.insert(65535 ^ bit);
              }
          for (int w : wanted)
            if (f.count(w))
              allowed[w].push_back({k, a, b});
        }
      }
}
bool cut_finish(const State &s, const vector<int> &d) {
  if (decided(d))
    return true;
  int ng = 16 + s.regs.size();
  for (int a = 0; a < ng; a++)
    for (int b = 0; b < ng; b++) {
      if (a < 16 && b < 16)
        continue;
      auto &x = source(s, a), &y = source(s, b);
      // Surviving final eq, unsigned/signed < and > with either output
      // polarity.
      int yes = 31, no = 31;
      for (int i : d) {
        int v = x[i], w = y[i];
        int g = (v == w) | ((v < w) << 1) | ((v > w) << 2) |
                (((v ^ 8) < (w ^ 8)) << 3) | (((v ^ 8) > (w ^ 8)) << 4);
        if (output[i]) {
          yes &= g;
          no &= ~g;
        } else {
          yes &= ~g;
          no &= g;
        }
        if (!(yes | no))
          break;
      }
      if (yes | no)
        return true;
    }
  return false;
}
bool late_two(const State &st, const vector<int> &d, const vector<int> &late) {
  ++n2;
  if (decided(d))
    return true;
  int iu = 16 + int(st.regs.size()) - 1;
  // On every newly read line, only operand iu can vary with the line's nibble.
  // Build candidates from one line's exactly tabulated admissible forms.
  auto tokens = [&](int j, int row) {
    vector<int> opts;
    if (j == 16) {
      opts.push_back(iu);
      return opts;
    }
    for (int a = 0; a < iu; a++)
      if (source(st, a)[row] == j)
        opts.push_back(a);
    return opts;
  };
  // One representative of each still-unobserved full line suffices to classify
  // the other operands, which are constants until this first true nibble read.
  vector<int> witnesses;
  array<bool, 32> used{};
  for (int i : late) {
    int r = lineid[i];
    if (!used[r]) {
      witnesses.push_back(i);
      used[r] = true;
    }
  }
  assert(!witnesses.empty());
  auto firstrow = witnesses.front();
  set<array<int, 3>> candidates;
  for (auto x : allowed[fiber[lineid[firstrow]]])
    for (int a : tokens(x[1], firstrow))
      for (int b : tokens(x[2], firstrow))
        candidates.insert({x[0], a, b});
  for (auto [k, a, b] : candidates) {
    bool good = true;
    for (int i : witnesses) {
      array<int, 3> form{k, a == iu ? 16 : int(source(st, a)[i]),
                         b == iu ? 16 : int(source(st, b)[i])};
      const auto &tree = allowed[fiber[lineid[i]]];
      if (find(tree.begin(), tree.end(), form) == tree.end()) {
        good = false;
        break;
      }
    }
    if (!good)
      continue;
    if (k >= 26) {
      vector<int> pos, neg;
      for (int i : d)
        (tables.op[k - 12][source(st, a)[i]][source(st, b)[i]] ? pos : neg)
            .push_back(i);
      if (cut_finish(st, pos) && cut_finish(st, neg))
        return true;
    } else {
      State end = st;
      end.regs.push_back(math(source(st, a), source(st, b), k));
      if (cut_finish(end, d))
        return true;
    }
  }
  State last = st;
  last.regs.push_back(load(st, st.regs.back()));
  if (cut_finish(last, d))
    return true;
  return false;
}
// Match the generic three-tick checker against exactly the sampled physical
// rows. Projecting down to 121 columns lets the pinned and mixed audits use
// one scalar implementation of all final-program shapes.
bool maybe_three(const State &s, const vector<int> &domain) {
  if (decided(domain))
    return true;
  for (unsigned seed :
       {837729u, 9252741u, 917984u, 3472u, 801177u, 10873u, 813u, 707u}) {
    auto rows = domain;
    std::shuffle(rows.begin(), rows.end(), std::mt19937(seed));
    if (rows.size() > 121)
      rows.resize(121);
    prefix_search::State projected{};
    std::vector<int> indices(rows.size());
    std::iota(indices.begin(), indices.end(), 0);
    projected.regs.resize(s.regs.size());
    for (size_t k = 0; k < rows.size(); k++) {
      int i = rows[k];
      prefix_search::output[k] = output[i];
      for (int a = 0; a < 16; a++)
        projected.memory[a][k] = s.memory[a][i];
      for (size_t a = 0; a < s.regs.size(); a++)
        projected.regs[a][k] = s.regs[a][i];
    }
    if (!prefix_search::two_or_three(projected, indices, seed, 3))
      return false;
  }
  return true;
}
constexpr int T = 8;
Col firstraw;
RS initialize() {
  allrows.clear();
  fiber.fill(0);
  RS s{};
  for (int a = 0; a < 16; a++)
    literal[a].fill(a);
  for (int i = 0; i < 512; i++) {
    allrows.push_back(i);
    int x = i % 16, y = i / 16 % 16, z = i / 256;
    int f = z;
    physical[0][i] = x;
    physical[1][i] = y;
    physical[2][i] = z;
    output[i] = physical_cover({x, y, z}, 1);
    firstraw[i] = f ? y : x;
    phys_missing[i] = 1 - f;
    raw_missing[i] = f ? x : y;
    tailword[i] = z;
    lineid[i] = 16 * z + firstraw[i];
    fiber[lineid[i]] |= unsigned(output[i]) << raw_missing[i];
  }
  for (int i : allrows) {
    auto v = fiber[lineid[i]];
    assert(!v || v == 0xa8a0 || v == 0xa800 || v == 0xece0 || v == 0xec00);
    need[i] = v == 0 ? 0 : v == 0xa8a0 ? 3 : 2;
  }
  for (int a = 0; a < 16; a++)
    s.data.memory[a] = a < 3 ? physical[a] : literal[0];
  s.data.regs = {tailword, firstraw};
  s.waste = {1, 1};
  return s;
}
string desc(Action a) {
  return to_string(a.kind) + "," + to_string(a.a) + "," + to_string(a.b) + "," +
         to_string(a.k);
}
bool exact(const Col &v, const State &st, const vector<int> &d) {
  for (int i = 0; i < 16 + int(st.regs.size()); i++)
    if (same(v, source(st, i), d))
      return true;
  return false;
}
bool lost(const RS &s, const Col &ad, const vector<int> &d) {
  for (int i : d)
    if (ad[i] == phys_missing[i] && !s.seen[i] && need[i])
      return true;
  return false;
}
vector<Action> actions(const RS &s, const vector<int> &d, int tick,
                       bool initial) {
  bool force = false;
  for (int i : d)
    if (!s.seen[i] && need[i] && tick >= T - need[i]) {
      force = true;
      break;
    }
  int n = 16 + s.data.regs.size();
  set<vector<uint8_t>> words, cuts;
  set<vector<int>> stores;
  vector<Action> out;
  auto key = [&](const Col &v) {
    vector<uint8_t> t;
    t.reserve(d.size());
    for (int i : d)
      t.push_back(v[i]);
    return t;
  };
  for (int a = 0; a < n; a++)
    words.insert(key(source(s.data, a)));
  for (int a = 0; a < n; a++) {
    auto &ad = source(s.data, a);
    if (force && !all_of(d.begin(), d.end(), [&](int i) {
          return s.seen[i] || need[i] == 0 || tick < T - need[i] ||
                 ad[i] == phys_missing[i];
        }))
      continue;
    auto v = load(s.data, ad);
    auto w = key(v);
    if (words.insert(w).second)
      out.push_back({1, a, 0, 0});
  }
  if (force)
    return out;
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++) {
      const auto &v = source(s.data, a);
      const auto &w = source(s.data, b);
      if (a >= 16 || b >= 16) {
        for (int k = 0; k < 3; k++) {
          vector<uint8_t> c;
          c.reserve(d.size());
          int q = tables.cmp[k][v[d[0]]][w[d[0]]];
          bool varies = false;
          for (int i : d) {
            auto val = tables.cmp[k][v[i]][w[i]] ^ q;
            c.push_back(val);
            varies |= val;
          }
          if (varies && cuts.insert(c).second)
            out.push_back({3, a, b, k});
        }
        for (int k = 0; k < 24; k++) {
          auto val = math(v, w, k);
          auto c = key(val);
          if (words.insert(c).second &&
              (!initial || !piecewise(val, s.data, d)))
            out.push_back({0, a, b, k});
        }
      }
      if (lost(s, v, d))
        continue;
      vector<int> patch;
      for (int i : d)
        if (s.data.memory[v[i]][i] != w[i])
          patch.push_back((16 * i + v[i]) * 16 + w[i]);
      if (!patch.empty() && stores.insert(patch).second)
        out.push_back({2, a, b, 0});
    }
  return out;
}
array<vector<int>, 2> split(const RS &s, Action a, const vector<int> &d) {
  array<vector<int>, 2> parts;
  auto &x = source(s.data, a.a);
  auto &y = source(s.data, a.b);
  for (int i : d)
    parts[tables.cmp[a.k][x[i]][y[i]]].push_back(i);
  return parts;
}
uint64_t nall = 0;
// Bits 2*b+v require a low-erasure input of verdict v on pinned tail b.
struct DemandState {
  RS g;
};
array<vector<int>, 2> projections(const vector<int> &d) {
  array<vector<int>, 2> pp;
  for (int i : d)
    if (firstraw[i] >= 2)
      pp[tailword[i]].push_back(i);
  return pp;
}
unsigned available(const DemandState &s, const vector<int> &d) {
  unsigned m = 0;
  for (int i : d) {
    int b = tailword[i], v = output[i];
    if ((firstraw[i] >= 2) && s.g.waste[b] <= T - 7)
      m |= 1u << (2 * b + v);
  }
  return m;
}
DemandState datastep(const DemandState &s, Action a, const vector<int> &d,
                     const array<vector<int>, 2> &pp) {
  DemandState q = s;
  auto &x = source(s.g.data, a.a);
  auto &y = source(s.g.data, a.b);
  if (a.kind <= 1) {
    auto v = a.kind == 1 ? load(s.g.data, x) : math(x, y, a.k);
    for (int j = 0; j < 2; j++)
      if (q.g.waste[j] <= T - 7 && !pp[j].empty() && exact(v, s.g.data, pp[j]))
        q.g.waste[j]++;
    q.g.data.regs.push_back(v);
    if (a.kind == 1)
      for (int i : d) {
        q.g.seen[i] |= x[i] == phys_missing[i];
      }
  } else {
    for (int j = 0; j < 2; j++)
      if (q.g.waste[j] <= T - 7 && !pp[j].empty() &&
          all_of(pp[j].begin(), pp[j].end(),
                 [&](int i) { return s.g.data.memory[x[i]][i] == y[i]; }))
        q.g.waste[j]++;
    for (int i : d)
      q.g.data.memory[x[i]][i] = y[i];
  }
  return q;
}
bool obligations(const DemandState &, const vector<int> &, int, unsigned);
bool branch_ob(const DemandState &s, const vector<int> &d,
               const array<vector<int>, 2> &pp, int t, Action a,
               unsigned want) {
  auto parts = split(s.g, a, d);
  if (parts[0].size() > parts[1].size())
    swap(parts[0], parts[1]);
  array<DemandState, 2> st = {s, s};
  array<unsigned, 2> avail{};
  for (int k = 0; k < 2; k++) {
    for (int b = 0; b < 2; b++)
      if (!pp[b].empty() && includes(parts[k].begin(), parts[k].end(),
                                     pp[b].begin(), pp[b].end()))
        st[k].g.waste[b]++;
    avail[k] = available(st[k], parts[k]) & want;
  }
  if ((avail[0] | avail[1]) != want) {
    return false;
  }
  unsigned left = want & ~avail[1], right = want & ~avail[0],
           either = want & ~(left | right);
  // Every witness lies in some child. Obligations shared by the children may
  // choose their side independently. Supports multiple existential witnesses.
  for (unsigned a = either;; a = (a - 1) & either) {
    if (obligations(st[0], parts[0], t + 1, left | a) &&
        obligations(st[1], parts[1], t + 1, right | (either ^ a)))
      return true;
    if (!a)
      break;
  }
  return false;
}
bool action_ob(const DemandState &s, const vector<int> &d,
               const array<vector<int>, 2> &pp, int t, Action a,
               unsigned want) {
  if (a.kind == 3)
    return branch_ob(s, d, pp, t, a, want);
  auto next = datastep(s, a, d, pp);
  return obligations(next, d, t + 1, want);
}
bool obligations(const DemandState &s, const vector<int> &d, int t,
                 unsigned want) {
  if ((available(s, d) & want) != want) {
    return false;
  }
  ++nall;
  if (decided(d))
    return true;
  auto pp = projections(d);
  if (t == T)
    return cut_finish(s.g.data, d);
  if (t == T - 2) {
    vector<int> late;
    for (int i : d)
      if (!s.g.seen[i] && need[i])
        late.push_back(i);
    if (late.empty()) {
      ++nmay3;
      return maybe_three(s.g.data, d);
    }
    for (auto a : actions(s.g, d, t, false)) {
      auto st = datastep(s, a, d, pp);
      if ((available(st, d) & want) == want && late_two(st.g.data, d, late))
        return true;
    }
    return false;
  }
  for (auto a : actions(s.g, d, t, false))
    if (action_ob(s, d, pp, t, a, want))
      return true;
  return false;
}

int replay(int shard, int count) {
  auto s = initialize();
  init_tables();
  auto pr = projections(allrows);
  auto ax = actions(s, allrows, 3, true);
  int tried = 0, open = 0;
  for (int i = shard; i < int(ax.size()); i += count) {
    if (ax[i].kind == 2)
      continue;
    nall = nmay3 = n2 = 0;
    DemandState root{s};
    bool possible = action_ob(root, allrows, pr, 3, ax[i], 15);
    tried++;
    open += possible;
    std::cout << "effect " << i << " " << desc(ax[i]) << " possible "
              << possible << " nodes " << nall << " suffix3 " << nmay3
              << " late2 " << n2 << std::endl;
  }
  std::cout << "DONE inventory " << ax.size() << " checked " << tried
            << " unresolved " << open << std::endl;
  return open != 0;
}
} // namespace joint_search
int main(int argc, char **argv) {
  int shard = argc > 1 ? std::stoi(argv[1]) : 0,
      count = argc > 2 ? std::stoi(argv[2]) : 1;
  if (count <= 0 || shard < 0 || shard >= count)
    return 2;
  return joint_search::replay(shard, count);
}
