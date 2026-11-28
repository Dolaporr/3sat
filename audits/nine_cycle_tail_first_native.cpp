// Exhaust the native continuation once both four-bit words are in registers.
// Uses the scalar opcode tables and the short final-comparison tests of the
// existing cube-cycle verifier. Compile with -O3 -std=c++17.
#define NATIVE_WIDTH 4
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_cube_cycle_entry
#include "cube_cycle_three_step_suffix.cpp"
#undef main
#pragma GCC diagnostic pop
#include <numeric>
#include <random>

namespace tail_first {
using RowColumn = array<uint8_t, 256>;
using RowMemory = array<RowColumn, 16>;
enum class Kind { same, alu, load, store, branch };
struct Action {
  Kind kind;
  int a = 0, b = 0, f = 0;
};
struct Task {
  Action action;
  vector<int> rows;
  vector<int> other;
};

int raw(int k, int row) { return k == 16 ? row % 16 : k == 17 ? row / 16 : k; }
int initial(int row, int address, int tail) {
  return address == 0 ? row % 16 : address == 1 ? row / 16 : address == 2 ? tail : 0;
}

// Deduplicate on all 256 physical rows before taking any witness subsets.
vector<Task> prefixes(int tail) {
  vector<int> rows(256);
  iota(rows.begin(), rows.end(), 0);
  vector<Task> tasks = {{{Kind::same}, rows, {}}};
  set<RowColumn> available;
  for (int k = 0; k < 18; k++) {
    RowColumn r;
    for (int i : rows) r[i] = raw(k, i);
    available.insert(r);
  }
  set<RowColumn> cuts;
  set<RowMemory> memories;
  RowMemory original;
  for (int j = 0; j < 16; j++)
    for (int i : rows) original[j][i] = initial(i, j, tail);
  memories.insert(original);
  for (int a = 0; a < 18; a++) {
    RowColumn r;
    for (int i : rows) r[i] = initial(i, raw(a, i), tail);
    if (available.insert(r).second) tasks.push_back({{Kind::load, a}, rows, {}});
    for (int b = 0; b < 18; b++) {
      for (int f = 0; f < 24; f++) {
        for (int i : rows) r[i] = op(f, raw(a, i), raw(b, i));
        if (available.insert(r).second) tasks.push_back({{Kind::alu, a, b, f}, rows, {}});
      }
      auto mem = original;
      for (int i : rows) mem[raw(a, i)][i] = raw(b, i);
      if (memories.insert(mem).second) tasks.push_back({{Kind::store, a, b}, rows, {}});
      for (int c = 0; c < 3; c++) {
        vector<int> left, right;
        for (int i : rows) {
          r[i] = tables.cmp[c][raw(a, i)][raw(b, i)];
          (r[i] ? left : right).push_back(i);
        }
        if (left.empty() || right.empty()) continue;
        if (r[0]) for (auto &bit : r) bit ^= 1;
        if (cuts.insert(r).second)
          tasks.push_back({{Kind::branch, a, b, c}, left, right});
      }
    }
  }
  return tasks;
}

bool three_steps(int tail, vector<int> rows, Action first, unsigned seed) {
  shuffle(rows.begin(), rows.end(), mt19937(seed));
  basic.clear();
  labels.clear();
  target = 0;
  for (int j = 0; j < 16; j++) { C[j].fill(j); basic.push_back(C[j]); }
  for (int i = 0; i < N; i++) {
    int row = rows[i % rows.size()];
    X[i] = row % 16;
    Y[i] = row / 16;
    bool label = physical_cover({X[i], Y[i], tail}, 1);
    labels.push_back(label);
    if (label) target |= Mask(1) << i;
  }
  if (target == 0 || target == full) return true;
  auto source = [&](int k) -> const Word& { return k == 16 ? X : k == 17 ? Y : C[k]; };
  auto lookup = [&](const Word &addr) {
    Word v;
    for (int i = 0; i < N; i++) {
      int j = addr[i];
      v[i] = j == 0 ? X[i] : j == 1 ? Y[i] : j == 2 ? tail : 0;
      if (first.kind == Kind::store && j == source(first.a)[i])
        v[i] = source(first.b)[i];
    }
    return v;
  };
  basic.push_back(X);
  basic.push_back(Y);
  vector<const Word*> live = {&X, &Y};
  Word pre;
  if (first.kind == Kind::alu || first.kind == Kind::load) {
    pre = first.kind == Kind::load ? lookup(source(first.a))
                                   : gate(first.f, source(first.a), source(first.b));
    if (find(basic.begin(), basic.end(), pre) == basic.end()) {
      basic.push_back(pre);
      live.push_back(&pre);
    }
  }

  // One instruction that appends a result, retaining all old registers.
  set<Word> stage;
  for (const auto &a : basic) {
    stage.insert(lookup(a));
    for (const auto &b : basic)
      for (int f = 0; f < 24; f++) stage.insert(gate(f, a, b));
  }
  const auto g0 = guards(basic);
  set<Mask> after;
  for (const Word &v : stage) {
    vector<Mask> cuts = g0;
    for (const auto &a : basic)
      for (int rev = 0; rev < 2; rev++)
        for (int c = 0; c < 3; c++) {
          Mask m = 0;
          for (int i = 0; i < N; i++) {
            bool bit = rev ? tables.cmp[c][a[i]][v[i]] : tables.cmp[c][v[i]][a[i]];
            if (bit) m |= Mask(1) << i;
          }
          cuts.push_back(m); cuts.push_back(m ^ full);
          after.insert(m); after.insert(m ^ full);
        }
    if (two_tests(cuts, full)) return true;
  }
  const vector<Mask> g1(after.begin(), after.end());
  for (Mask c : g0) {
    auto two = [&](Mask d) { return two_tests(g0, d) || finalcut(g1, d); };
    if (two(c) && two(c ^ full)) return true;
  }
  for (const Word &r : stage) {
    auto vars = live;
    vars.push_back(&r);
    for (const Word &s : stage)
      if (unary_or_pair(s, vars)) return true;
    auto operands = basic;
    operands.push_back(r);
    for (const Word &a : operands)
      for (int f = 0; f < 24; f++)
        if (unary_or_pair(gate(f, r, a), vars) || unary_or_pair(gate(f, a, r), vars))
          return true;
    if (unary_or_pair(lookup(r), vars)) return true;
  }
  // A store that affects a verdict during these three ticks precedes a load
  // and its final comparison. All three raw operands may alias.
  for (const auto &read : basic)
    for (const auto &address : basic)
      for (const auto &value : basic) {
        Word r = lookup(read);
        for (int i = 0; i < N; i++) if (read[i] == address[i]) r[i] = value[i];
        if (unary_or_pair(r, live)) return true;
      }
  return false;
}
// Count the physical first effects following three direct loads. The exact
// cofactor clocks reject an effect redundant on either whole tail fiber.
array<pair<int, int>, 3> full_inventory() {
  using Both = array<RowColumn, 2>;
  using BothMem = array<RowMemory, 2>;
  array<Both, 19> rawcols;
  array<set<RowColumn>, 2> rawfiber;
  BothMem original;
  for (int t : {0, 1}) {
    for (int a = 0; a < 19; a++) {
      for (int i = 0; i < 256; i++)
        rawcols[a][t][i] = a == 18 ? t : raw(a, i);
      rawfiber[t].insert(rawcols[a][t]);
    }
    for (int j = 0; j < 16; j++)
      for (int i = 0; i < 256; i++) original[t][j][i] = initial(i, j, t);
  }
  set<Both> registers(rawcols.begin(), rawcols.end()), cuts;
  set<BothMem> memories = {original};
  array<pair<int,int>, 3> counts{};
  auto add_reg = [&](const Both &v) {
    if (!registers.insert(v).second) return;
    counts[0].first++;
    if (!rawfiber[0].count(v[0]) && !rawfiber[1].count(v[1])) counts[0].second++;
  };
  for (const auto &a : rawcols) {
    Both v;
    for (int t : {0, 1})
      for (int i = 0; i < 256; i++) v[t][i] = initial(i, a[t][i], t);
    add_reg(v);
    for (const auto &b : rawcols) {
      for (int f = 0; f < 24; f++) {
        for (int t : {0, 1})
          for (int i = 0; i < 256; i++) v[t][i] = op(f, a[t][i], b[t][i]);
        add_reg(v);
      }
      auto mem = original;
      for (int t : {0, 1})
        for (int i = 0; i < 256; i++) mem[t][a[t][i]][i] = b[t][i];
      if (memories.insert(mem).second) {
        counts[1].first++;
        if (mem[0] != original[0] && mem[1] != original[1]) counts[1].second++;
      }
      for (int c = 0; c < 3; c++) {
        bool split[2]{};
        for (int t : {0, 1})
          for (int i = 0; i < 256; i++) {
            v[t][i] = tables.cmp[c][a[t][i]][b[t][i]];
            if (v[t][i] != v[t][0]) split[t] = true;
          }
        if (!split[0] && !split[1] && v[0][0] == v[1][0]) continue;
        if (v[0][0]) for (auto &fiber : v) for (auto &bit : fiber) bit ^= 1;
        if (cuts.insert(v).second) {
          counts[2].first++;
          if (split[0] && split[1]) counts[2].second++;
        }
      }
    }
  }
  return counts;
}

} // namespace tail_first

int main(int argc, char **argv) {
  using namespace tail_first;
  if (argc == 2 && string(argv[1]) == "--full-prefixes") {
    const auto count = full_inventory();
    for (size_t i = 0; i < count.size(); i++) {
      const char *labels[] = {"new register", "changed memory", "comparison"};
      cout << labels[i] << ": " << count[i].second << "/" << count[i].first
           << " nontrivial on both tail fibers\n";
    }
    return 0;
  }
  if (argc != 1 && argc != 3) throw invalid_argument("optional arguments are shard and shard count");
  int shard = argc == 3 ? stoi(argv[1]) : 0, total = argc == 3 ? stoi(argv[2]) : 1;
  if (shard < 0 || shard >= total) throw invalid_argument("invalid shard");
  for (int tail : {0, 1}) {
    const auto cases = prefixes(tail);
    array<int, 5> inventory{};
    for (const auto &t : cases) inventory[static_cast<int>(t.action.kind)]++;
    cout << "tail " << tail << " inventory (unchanged, ALU, load, store, branch):";
    for (int j : inventory) cout << " " << j;
    cout << "\n";
    assert(cases.size() == 1143 && inventory[4] == 87);
    int count = 0;
    for (size_t n = shard; n < cases.size(); n += total) {
      const auto &t = cases[n];
      auto hard = [&](const vector<int> &rows) {
        // Impossibility on any one subset excludes that branch on all rows.
        for (unsigned seed : {837729u, 9252741u, 917984u, 3472u})
          if (!three_steps(tail, rows, t.action, seed)) return true;
        return false;
      };
      if (!hard(t.rows) && (t.other.empty() || !hard(t.other))) {
        cerr << "Witness subsets inconclusive at tail " << tail << " first effect " << n << "\n";
        return 1;
      }
      ++count;
    }
    cout << "Excluded " << count << " four-tick prefixes for tail " << tail << ".\n";
  }
  return 0;
}
