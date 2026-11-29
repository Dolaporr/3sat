// Exhaust the nine-bit cyclic selector's six-step clock on its two fixed
// tail fibers, starting from actual writable memory. Words have four bits.
// Include the existing cube_cycle_three_step_suffix.cpp in the include path.
// With no arguments, check all four choices of tail and first loaded nibble.
// --controls compares the specialized final two ticks to ordinary enumeration.
// --raw-four TAIL FIRST KEEP SHARD COUNT separately checks the four-tick lower
// bound with both raw registers granted (KEEP is a 16-bit mask on FIRST).
// Positional TAIL FIRST SHARD COUNT [KEEP] runs one shard of the six-tick test.
// A restricted KEEP must have its own raw-four lower bound checked first.
#define NATIVE_WIDTH 4
#define main pinned_tail_reference_entry
#include "cube_cycle_three_step_suffix.cpp"
#undef main

#include <numeric>
#include <random>

namespace prefix_search {
using Col = std::array<uint8_t, 256>;
using Memory = std::array<Col, 16>;
struct State {
  vector<Col> regs;
  Memory memory;
};
int first, missing, tail;
array<Col, 16> literal;
array<Col, 2> raw;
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
bool two_or_three(const State &s, vector<int> rows, unsigned salt, int ticks) {
  if (decided(rows))
    return true;
  shuffle(rows.begin(), rows.end(), mt19937(salt));
  basic.clear();
  labels.clear();
  target = 0;
  for (unsigned j = 0; j < 16; ++j) {
    C[j].fill(j);
    basic.push_back(C[j]);
  }
  array<Word, 16> mem;
  for (int j = 0; j < 16; ++j)
    for (int i = 0; i < N; ++i)
      mem[j][i] = s.memory[j][rows[i % rows.size()]];
  for (int i = 0; i < N; ++i) {
    int q = rows[i % rows.size()];
    labels.push_back(output[q]);
    if (output[q])
      target |= Mask(1) << i;
  }
  if (target == 0 || target == full)
    return true;
  for (auto &v : s.regs) {
    Word w;
    for (int i = 0; i < N; ++i)
      w[i] = v[rows[i % rows.size()]];
    if (find(basic.begin(), basic.end(), w) == basic.end())
      basic.push_back(w);
  }
  vector<const Word *> live;
  for (size_t j = 16; j < basic.size(); ++j)
    live.push_back(&basic[j]);
  auto lookup = [&](const Word &ad) {
    Word w;
    for (int i = 0; i < N; ++i)
      w[i] = mem[ad[i]][i];
    return w;
  };
  const auto g0 = guards(basic);
  if (two_tests(g0, full))
    return true;
  if (ticks == 2) {
    for (const auto &a : basic) {
      if (unary_or_pair(lookup(a), live))
        return true;
      for (const auto &b : basic)
        for (int k = 0; k < 24; ++k)
          if (unary_or_pair(gate(k, a, b), live))
            return true;
    }
    return false;
  }
  set<Word> stage;
  for (const auto &a : basic) {
    stage.insert(lookup(a));
    for (const auto &b : basic)
      for (int k = 0; k < 24; ++k)
        stage.insert(gate(k, a, b));
  }
  set<Mask> after;
  for (const Word &v : stage) {
    vector<Mask> cuts = g0;
    for (const auto &a : basic)
      for (int rev = 0; rev < 2; ++rev)
        for (int c = 0; c < 3; ++c) {
          Mask m = 0;
          for (int i = 0; i < N; ++i)
            if (rev ? tables.cmp[c][a[i]][v[i]] : tables.cmp[c][v[i]][a[i]])
              m |= Mask(1) << i;
          cuts.push_back(m);
          cuts.push_back(m ^ full);
          after.insert(m);
          after.insert(m ^ full);
        }
    if (two_tests(cuts, full))
      return true;
  }
  vector<Mask> next(after.begin(), after.end());
  for (Mask c : g0) {
    auto two = [&](Mask d) { return two_tests(g0, d) || finalcut(next, d); };
    if (two(c) && two(c ^ full))
      return true;
  }
  for (const Word &r : stage) {
    auto vars = live;
    vars.push_back(&r);
    for (const Word &s2 : stage)
      if (unary_or_pair(s2, vars))
        return true;
    auto operands = basic;
    operands.push_back(r);
    for (const Word &a : operands)
      for (int f = 0; f < 24; ++f)
        if (unary_or_pair(gate(f, r, a), vars) ||
            unary_or_pair(gate(f, a, r), vars))
          return true;
    if (unary_or_pair(lookup(r), vars))
      return true;
  }
  for (const auto &read : basic)
    for (const auto &ad : basic)
      for (const auto &val : basic) {
        Word q = lookup(read);
        for (int i = 0; i < N; ++i)
          if (read[i] == ad[i])
            q[i] = val[i];
        if (unary_or_pair(q, live))
          return true;
      }
  return false;
}
bool may_finish(const State &s, const vector<int> &rows, int ticks = 3) {
  for (unsigned seed :
       {837729u, 9252741u, 917984u, 3472u, 801177u, 10873u, 813u, 707u})
    if (!two_or_three(s, rows, seed, ticks))
      return false;
  return true;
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
} // namespace prefix_search

namespace neutral_search {
using namespace prefix_search;
struct Action {
  int kind, a, b, k;
};
struct RS {
  State data;
  Col seen;
};
struct Result {
  bool may = false, mix = false;
};
uint64_t n3, n2, nmay3;
array<unsigned, 16> fiber;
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
  array<bool, 16> used{};
  for (int i : late) {
    int r = raw[first][i];
    if (!used[r]) {
      witnesses.push_back(i);
      used[r] = true;
    }
  }
  assert(!witnesses.empty());
  auto firstrow = witnesses.front();
  set<array<int, 3>> candidates;
  for (auto x : allowed[fiber[raw[first][firstrow]]])
    for (int a : tokens(x[1], firstrow))
      for (int b : tokens(x[2], firstrow))
        candidates.insert({x[0], a, b});
  for (auto [k, a, b] : candidates) {
    bool good = true;
    for (int i : witnesses) {
      array<int, 3> form{k, a == iu ? 16 : int(source(st, a)[i]),
                         b == iu ? 16 : int(source(st, b)[i])};
      const auto &tree = allowed[fiber[raw[first][i]]];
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
  return false;
}
// may reports that the samples did not exclude every three-tick continuation.
// mix reports that a continuation may remain after requiring at least one
// positive branch with no free copy of the initially missing raw input word.
Result finish3(const RS &s, const vector<int> &d, bool already_free) {
  ++n3;
  if (decided(d))
    return {true, output[d.front()] != 0 && !already_free};
  vector<int> late;
  for (auto i : d)
    if (!s.seen[i] && need[i])
      late.push_back(i);
  if (late.empty()) {
    ++nmay3;
    bool r = may_finish(s.data, d);
    return {r, r && !already_free};
  }
  Result found;
  for (int a = 0; a < 16 + int(s.data.regs.size()); a++) {
    auto &ad = source(s.data, a);
    if (!all_of(late.begin(), late.end(),
                [&](int i) { return ad[i] == missing; }))
      continue;
    State st = s.data;
    auto v = load(st, ad);
    st.regs.push_back(v);
    bool free = already_free || same(v, raw[missing], d);
    if (found.may && free)
      continue;
    if (late_two(st, d, late)) {
      found.may = true;
      if (!free)
        return {true, true};
    }
  }
  return found;
}
Col vals(const RS &s, const Action &act) {
  if (act.kind == 0)
    return math(source(s.data, act.a), source(s.data, act.b), act.k);
  return load(s.data, source(s.data, act.a));
}
vector<Action> effects(const RS &s, const vector<int> &d, bool issecond) {
  int n = 16 + s.data.regs.size();
  vector<Action> actions;
  set<vector<int>> regcols, cutcols, stores;
  auto key = [&](const Col &v) {
    vector<int> t;
    for (int i : d)
      t.push_back(v[i]);
    return t;
  };
  for (int j = 0; j < n; j++)
    regcols.insert(key(source(s.data, j)));
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      auto &a = source(s.data, i), &b = source(s.data, j);
      if (i >= 16 || j >= 16)
        for (int k = 0; k < 3; k++) {
          vector<int> truth;
          for (int r : d)
            if (tables.cmp[k][a[r]][b[r]])
              truth.push_back(r);
          if (truth.empty() || truth.size() == d.size())
            continue;
          if (truth.front() == d.front()) {
            vector<int> complementary;
            set_difference(d.begin(), d.end(), truth.begin(), truth.end(),
                           back_inserter(complementary));
            truth.swap(complementary);
          }
          if (cutcols.insert(truth).second)
            actions.push_back({3, i, j, k});
        }
      if (j == 0) {
        auto v = load(s.data, a);
        if (regcols.insert(key(v)).second)
          actions.push_back({1, i, 0, 0});
      }
      if (i >= 16 || j >= 16)
        for (int k = 0; k < 24; k++) {
          auto v = math(a, b, k);
          if (!regcols.insert(key(v)).second)
            continue;
          // A comparison can reveal which of two old operands equals v;
          // duplicate the old suffix and substitute that operand on each side.
          if (issecond && piecewise(v, s.data, d))
            continue;
          actions.push_back({0, i, j, k});
        }
      vector<int> patch;
      bool loss = false;
      for (int r : d) {
        if (a[r] == missing && !s.seen[r] && need[r]) {
          loss = true;
          break;
        }
        if (s.data.memory[a[r]][r] != b[r]) {
          patch.push_back((r * 16 + a[r]) * 16 + b[r]);
        }
      }
      if (!loss && !patch.empty() && stores.insert(patch).second)
        actions.push_back({2, i, j, 0});
    }
  return actions;
}
RS afterdata(const RS &s, const Action &a) {
  RS st = s;
  if (a.kind <= 1) {
    st.data.regs.push_back(vals(s, a));
    if (a.kind == 1) {
      auto &addr = source(s.data, a.a);
      for (int r : allrows)
        if (addr[r] == missing)
          st.seen[r] = 1;
    }
  } else {
    auto &addr = source(s.data, a.a);
    auto &val = source(s.data, a.b);
    for (int r : allrows)
      st.data.memory[addr[r]][r] = val[r];
  }
  return st;
}
array<vector<int>, 2> sides(const RS &s, const Action &a,
                            const vector<int> &d) {
  array<vector<int>, 2> out;
  auto &x = source(s.data, a.a);
  auto &y = source(s.data, a.b);
  for (int i : d)
    out[tables.cmp[a.k][x[i]][y[i]]].push_back(i);
  return out;
}
Result combine(Result a, Result b) {
  return {a.may && b.may, a.may && b.may && (a.mix || b.mix)};
}
// If require_mix is true, test whether some accepting path might avoid the
// free-copy normalization. Exact all-row truth makes a copied raw word free on
// that branch when the original raw pair is granted. A long negative leaf may
// be truncated to NO in the resulting four-tick program.
Result four(const RS &s, const vector<int> &d, bool require_mix) {
  if (decided(d))
    return {true, output[d.front()] != 0};
  Result any;
  auto ap = effects(s, d, false);
  for (auto &a : ap) {
    Result outcome;
    if (a.kind == 3) {
      auto ds = sides(s, a, d);
      auto left = finish3(s, ds[0], false);
      if (!left.may)
        continue;
      outcome = combine(left, finish3(s, ds[1], false));
    } else {
      auto st = afterdata(s, a);
      bool free = a.kind <= 1 && same(st.data.regs.back(), raw[missing], d);
      if (free && require_mix)
        continue;
      outcome = finish3(st, d, free);
    }
    any.may = any.may || outcome.may;
    if (outcome.mix)
      return {true, true};
    if (any.may && !require_mix)
      return {true, false};
  }
  return any;
}
int main_search(int z, int j, int n, int firstword, int keep = 65535) {
  allrows.clear();
  n2 = n3 = nmay3 = 0;
  tail = z;
  first = firstword;
  missing = 1 - first;
  for (int i = 0; i < 256; i++) {
    allrows.push_back(i);
    raw[0][i] = i % 16;
    raw[1][i] = i / 16;
    output[i] = physical_cover({raw[0][i], raw[1][i], tail}, 1);
  }
  for (int g = 0; g < 16; g++) {
    int m = 0;
    for (int h = 0; h < 16; h++) {
      int i = first == 0 ? g + 16 * h : h + 16 * g;
      m |= output[i] << h;
    }
    fiber[g] = m;
  }
  for (int i : allrows)
    need[i] = fiber[raw[first][i]] != 0;
  RS start{};
  for (int k = 0; k < 16; k++) {
    literal[k].fill(k);
    start.data.memory[k] = k < 2 ? raw[k] : k == 2 ? literal[tail] : literal[0];
  }
  start.data.regs = {raw[first]};
  init_tables();
  vector<int> domain;
  for (int r : allrows)
    if (keep >> raw[first][r] & 1)
      domain.push_back(r);
  auto seconds = effects(start, domain, true);
  int totalsecond = seconds.size();
  int tried = 0, inconclusive = 0;
  for (int i = j; i < int(seconds.size()); i += n) {
    auto a = seconds[i];
    bool open = false;
    if (a.kind == 3) {
      auto ds = sides(start, a, domain);
      auto l = four(start, ds[0], true);
      // If the first side cannot provide a mixed solution, both sides must
      // still have some solution and the other must supply the nonfree path.
      if (!l.may)
        l = four(start, ds[0], false);
      if (l.may) {
        auto r = four(start, ds[1], !l.mix);
        open = r.may && (l.mix || r.mix);
      }
    } else {
      auto st = afterdata(start, a);
      bool free =
          a.kind <= 1 && same(st.data.regs.back(), raw[missing], domain);
      if (!free)
        open = four(st, domain, true).mix;
    }
    tried++;
    inconclusive += open;
    cout << "second " << i << " type " << a.kind << " a " << a.a << " b " << a.b
         << " k " << a.k << " possible " << open << " leaves " << n3
         << " last2 " << n2 << " unrestricted3 " << nmay3 << endl;
  }
  cout << "DONE tail " << tail << " first " << first << " shard " << j << "/"
       << n << " inventory " << totalsecond << " checked " << tried
       << " possible " << inconclusive << endl;
  return inconclusive != 0;
}
} // namespace neutral_search
namespace row_control {
using namespace neutral_search;
void check() {
  allrows.clear();
  init_tables();
  for (int k = 0; k < 16; k++)
    literal[k].fill(k);
  for (int i = 0; i < 256; i++) {
    allrows.push_back(i);
    raw[0][i] = i & 15;
    raw[1][i] = i >> 4;
  }
  mt19937 rng(29864326);
  uint64_t checked = 0, yes = 0, no = 0;
  for (tail = 0; tail < 2; tail++)
    for (first = 0; first < 2; first++) {
      missing = 1 - first;
      for (int i : allrows)
        output[i] = physical_cover({raw[0][i], raw[1][i], tail}, 1);
      array<vector<int>, 2> eligible;
      for (int r = 0; r < 16; r++) {
        unsigned f = 0;
        for (int h = 0; h < 16; h++)
          f |= output[first == 0 ? r + 16 * h : 16 * r + h] << h;
        fiber[r] = f;
        eligible[f != 0].push_back(r);
      }
      for (int trial = 0; trial < 550; trial++) {
        auto forced = eligible[1], optional = eligible[0];
        shuffle(forced.begin(), forced.end(), rng);
        shuffle(optional.begin(), optional.end(), rng);
        int n = 1 + rng() % min(7, int(forced.size())), e = rng() % n,
            extras = rng() % (1 + min(int(optional.size()), 7 - n));
        State s;
        for (int k = 0; k < 16; k++)
          s.memory[k] = k < 2 ? raw[k] : k == 2 ? literal[tail] : literal[0];
        s.regs = {raw[first]};
        Col arbitrary{}, old{}, newvalue{};
        vector<int> d, late;
        for (int r = 0; r < 16; r++) {
          int h = rng() % 16;
          for (int i : allrows)
            if (raw[first][i] == r)
              arbitrary[i] = h;
        }
        // Include prior words which depend on the hidden raw value only in a
        // disjoint collection of already observed fibers.
        for (int i : allrows) {
          int v = raw[first][i];
          auto loc = find(forced.begin(), forced.begin() + n, v);
          bool selected = loc != forced.begin() + n;
          bool early = selected && loc < forced.begin() + e;
          if (selected || find(optional.begin(), optional.begin() + extras,
                               v) != optional.begin() + extras)
            d.push_back(i);
          if (selected && !early)
            late.push_back(i);
          old[i] = early ? raw[missing][i] : 0;
          newvalue[i] = selected && !early ? raw[missing][i]
                        : trial % 2        ? 0
                                           : raw[missing][i];
        }
        if (trial % 3)
          s.regs.push_back(arbitrary);
        if (trial % 4)
          s.regs.push_back(old);
        for (unsigned j = 0; j < (rng() % 3); j++) {
          int at = 3 + rng() % 13;
          s.memory[at] = trial % 2 ? arbitrary : old;
        }
        s.regs.push_back(newvalue);
        bool a = late_two(s, d, late), b = two_or_three(s, d, 49013, 2);
        if (a != b)
          throw logic_error("terminal control mismatch");
        yes += a;
        no += !a;
        checked++;
      }
    }
  cout << "Compared " << checked << " full-domain two-step controls: " << yes
       << " YES, " << no << " NO." << endl;
}
} // namespace row_control
int raw_four(int z, int rawindex, int keep, int shard, int n,
             int sensitive_floor = -1) {
  using namespace neutral_search;
  allrows.clear();
  tail = z;
  first = rawindex;
  missing = 1 - first;
  vector<int> d;
  for (int i = 0; i < 256; i++) {
    allrows.push_back(i);
    raw[0][i] = i & 15;
    raw[1][i] = i >> 4;
    output[i] = physical_cover({raw[0][i], raw[1][i], tail}, 1);
    bool excluded = sensitive_floor >= 0 &&
                    (raw[0][i] < sensitive_floor || raw[1][i] < sensitive_floor ||
                     physical_cover({raw[0][i], raw[1][i], 0}, 1));
    if ((keep >> raw[first][i] & 1) && !excluded)
      d.push_back(i);
  }
  RS s{};
  for (int k = 0; k < 16; k++) {
    literal[k].fill(k);
    s.data.memory[k] = k < 2 ? raw[k] : k == 2 ? literal[tail] : literal[0];
  }
  s.data.regs = {raw[0], raw[1]};
  s.seen.fill(true);
  auto all = effects(s, d, false);
  int possible = 0, tried = 0;
  for (int j = shard; j < int(all.size()); j += n) {
    auto a = all[j];
    bool yes;
    if (a.kind == 3) {
      auto parts = sides(s, a, d);
      yes = may_finish(s.data, parts[0]) && may_finish(s.data, parts[1]);
    } else
      yes = may_finish(afterdata(s, a).data, d);
    tried++;
    if (yes) {
      possible++;
      cout << "OPEN " << j << " " << a.kind << " " << a.a << " " << a.b << " "
           << a.k << endl;
    }
  }
  if (shard == 0) {
    tried++;
    possible += may_finish(s.data, d);
  }
  cout << "DONE " << tail << " " << first << " " << keep << " " << shard << "/"
       << n << " of " << all.size() + 1 << " tried " << tried << " open "
       << possible << endl;
  return possible != 0;
}

#ifndef PINNED_NINE_NO_MAIN
int main(int argc, char **argv) {
  if (argc == 2 && std::string(argv[1]) == "--controls") {
    row_control::check();
    return 0;
  }
  if ((argc == 4 || argc == 5) &&
      std::string(argv[1]) == "--sensitive-raw-four") {
    int shard = std::stoi(argv[2]), count = std::stoi(argv[3]);
    int floor = argc == 5 ? std::stoi(argv[4]) : 0;
    if (count <= 0 || shard < 0 || shard >= count || floor < 0 || floor > 15)
      return 2;
    return raw_four(1, 0, 65535, shard, count, floor);
  }
  if (argc == 7 && std::string(argv[1]) == "--raw-four") {
    int t = std::stoi(argv[2]), first = std::stoi(argv[3]),
        keep = std::stoi(argv[4], nullptr, 0);
    int shard = std::stoi(argv[5]), count = std::stoi(argv[6]);
    if (t < 0 || t > 1 || first < 0 || first > 1 || keep <= 0 || keep > 65535 ||
        count <= 0 || shard < 0 || shard >= count)
      return 2;
    return raw_four(t, first, keep, shard, count);
  }
  if (argc == 5 || argc == 6) {
    int t = std::stoi(argv[1]), first = std::stoi(argv[2]),
        shard = std::stoi(argv[3]), count = std::stoi(argv[4]);
    if (t < 0 || t > 1 || first < 0 || first > 1 || count <= 0 || shard < 0 ||
        shard >= count)
      return 2;
    int keep = argc == 6 ? std::stoi(argv[5], nullptr, 0) : 65535;
    if (keep <= 0 || keep > 65535)
      return 2;
    return neutral_search::main_search(t, shard, count, first, keep);
  }
  if (argc != 1)
    return 2;
  int ans = 0;
  for (int tail : {0, 1})
    for (int first : {0, 1})
      ans |= neutral_search::main_search(tail, 0, 1, first);
  return ans;
}
#endif
