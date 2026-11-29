// Compile with the pinned-tail audit on the include path. Each reported
// impossibility is an exhaustive failure on an actual subset of inputs.
// The two-variable and preloaded-scratch cases use all 32 inputs.
#define PINNED_NINE_NO_MAIN
#include "pinned_nine_bit_clock_from_memory.cpp"

namespace raw_pair_normalization {
using namespace neutral_search;

struct Row {
  array<int, 16> memory{};
  vector<int> registers;
  int verdict;
};

Row physical(int x, int y, int z) {
  Row row;
  row.memory[0] = x;
  row.memory[1] = y;
  row.memory[2] = z;
  row.verdict = physical_cover({x, y, z}, 1);
  return row;
}

RS project(const vector<Row> &rows) {
  RS machine{};
  assert(!rows.empty() && rows.size() <= 121);
  allrows.clear();
  need.fill(0);
  machine.seen.fill(1);
  for (int j = 0; j < 16; ++j)
    literal[j].fill(j);
  machine.data.regs.resize(rows.front().registers.size());
  for (int i = 0; i < int(rows.size()); ++i) {
    allrows.push_back(i);
    output[i] = rows[i].verdict;
    for (int j = 0; j < 16; ++j)
      machine.data.memory[j][i] = rows[i].memory[j];
    for (int j = 0; j < int(rows[i].registers.size()); ++j)
      machine.data.regs[j][i] = rows[i].registers[j];
  }
  return machine;
}

bool small(const vector<Row> &rows, int ticks) {
  auto machine = project(rows);
  auto domain = allrows;
  if (ticks == 1)
    return cut_finish(machine.data, domain);
  if (ticks <= 3)
    return two_or_three(machine.data, domain, 18821, ticks);
  assert(ticks == 4);
  if (two_or_three(machine.data, domain, 18821, 3))
    return true;
  for (auto &a : effects(machine, domain, true)) {
    if (a.kind == 3) {
      auto sides0 = sides(machine, a, domain);
      if (two_or_three(machine.data, sides0[0], 18821, 3) &&
          two_or_three(machine.data, sides0[1], 18821, 3))
        return true;
    } else if (two_or_three(afterdata(machine, a).data, domain, 18821, 3)) {
      return true;
    }
  }
  return false;
}

// A negative test on one subset rules out a classifier on the full domain.
bool may_three(const vector<Row> &input) {
  if (input.size() <= 121)
    return small(input, 3);
  for (unsigned seed :
       {837729u, 9252741u, 917984u, 3472u, 801177u, 10873u, 813u, 707u}) {
    auto sample = input;
    shuffle(sample.begin(), sample.end(), mt19937(seed));
    sample.resize(121);
    if (!small(sample, 3))
      return false;
  }
  return true;
}

using Patch = pair<int, int>;
vector<Row> fixed_rows(int f, int r, int first_varying,
                       const vector<Patch> &patches) {
  vector<Row> rows;
  for (int z = 0; z <= 1; ++z)
    for (int u = 0; u < 16; ++u) {
      Row row = physical(f == 0 ? r : u, f == 0 ? u : r, z);
      for (auto [a, v] : patches)
        row.memory[a] = v;
      row.registers.push_back(row.memory[first_varying]);
      rows.push_back(row);
    }
  return rows;
}

int lines() {
  int checks = 0;
  // These are all the nonconstant ordered two-variable cofactor minima.
  int expected[2][16][2] = {{{0, 0},
                             {0, 0},
                             {0, 0},
                             {0, 0},
                             {0, 0},
                             {5, 5},
                             {6, 5},
                             {5, 5},
                             {0, 0},
                             {0, 0},
                             {5, 5},
                             {4, 5},
                             {0, 0},
                             {4, 5},
                             {5, 5},
                             {4, 5}},
                            {{0, 0},
                             {0, 0},
                             {0, 0},
                             {0, 0},
                             {0, 0},
                             {5, 5},
                             {5, 5},
                             {5, 5},
                             {0, 0},
                             {0, 0},
                             {5, 5},
                             {6, 6},
                             {0, 0},
                             {6, 6},
                             {5, 5},
                             {6, 6}}};
  for (int f = 0; f < 2; f++)
    for (int r = 0; r < 16; r++)
      for (int order = 0; order < 2; order++) {
        int cost = expected[f][r][order];
        if (!cost)
          continue;
        auto rows = fixed_rows(f, r, order ? 2 : 1 - f, {});
        int found = 6;
        for (int t = 2; t <= 5; t++)
          if (small(rows, t - 1)) {
            found = t;
            break;
          }
        if (found != cost) {
          cerr << "cofactor mismatch " << f << " " << r << " " << order << endl;
          return 1;
        }
        checks++;
      }
  cout << "Ordered cofactor minima reproduced through five ticks: " << checks
       << endl;
  return 0;
}

struct Unary {
  int a, b, op;
  array<int, 16> value;
};
int x_preparations() {
  vector<Row> base;
  for (int x = 0; x < 16; x++) {
    auto w = physical(x, 0, 0);
    w.registers = {x};
    base.push_back(w);
  }
  auto machine = project(base);
  auto d = allrows;
  int alus = 0, exotic = 0, possible_alu = 0, cuts = 0, open_cuts = 0;
  for (auto a : effects(machine, d, true)) {
    if (a.kind != 0 && a.kind != 3)
      continue;
    if (a.kind == 0) {
      alus++;
      Unary f{a.a, a.b, a.k, {}};
      for (int x = 0; x < 16; x++)
        f.value[x] = tables.op[a.k][a.a == 16 ? x : a.a][a.b == 16 ? x : a.b];
      if (f.value[6] != 2)
        continue;
      exotic++;
      vector<Row> rows;
      for (int z = 0; z <= 1; z++)
        for (int y = 0; y < 16; y++)
          for (int x = 0; x < 16; x++) {
            Row w = physical(x, y, z);
            int addr = f.value[x], v = w.memory[addr];
            w.registers = {x, addr, v, w.memory[v]};
            rows.push_back(w);
          }
      if (may_three(rows)) {
        possible_alu++;
        cout << "open ALU " << a.a << " " << a.b << " " << a.k << endl;
      }
    } else {
      cuts++;
      auto branch = [&](int x) {
        return tables.cmp[a.k][a.a == 16 ? x : a.a][a.b == 16 ? x : a.b];
      };
      bool any = false;
      for (int mode = 0; mode <= 1; mode++) {
        vector<Row> rows;
        for (int z = 0; z <= 1; z++)
          for (int y = 0; y < 16; y++)
            for (int x = 0; x < 16; x++)
              if (branch(x) == branch(6)) {
                Row w = physical(x, y, z);
                w.registers = {x, z, w.memory[mode ? z : 1]};
                rows.push_back(w);
              }
        any |= may_three(rows);
      }
      if (any) {
        open_cuts++;
        bool isolates = true;
        for (int x = 0; x < 16; x++)
          if (x != 6 && branch(x) == branch(6))
            isolates = false;
        if (!isolates) {
          cerr << "unresolved non-singleton x=6 branch" << endl;
          return 1;
        }
      }
    }
    // may_three constructs its own projected rows; the next root action
    // uses only the instruction tokens from this fixed first list.
  }
  cout << "x preparations: " << alus << " ALUs, " << exotic
       << " low addresses, " << possible_alu << " unresolved; " << cuts
       << " cuts, " << open_cuts << " isolated x=6 branch" << endl;
  return alus != 261 || exotic != 28 || possible_alu || cuts != 41 ||
         open_cuts != 1;
}

bool y_after_single(int addr, int value, int first_varying) {
  auto rows = fixed_rows(1, 11, first_varying, {{addr, value}});
  if (first_varying == 0)
    return small(rows, 4);
  // At z=0 the still-unseen x must be read immediately: A8A0 cannot
  // be completed in two ticks, even with the preceding scratch patch.
  for (bool indirect : {false, true}) {
    auto v = rows;
    for (auto &row : v)
      row.registers.push_back(row.memory[indirect ? row.registers[0] : 0]);
    if (small(v, 3))
      return true;
  }
  return false;
}

int y_single(int shard, int count) {
  int tested = 0, successful = 0;
  for (int i = shard; i < 256; i += count) {
    int a = i / 16, v = i % 16;
    if (a == 0 || a == 2)
      continue;
    bool xfirst = y_after_single(a, v, 0), zfirst = y_after_single(a, v, 2);
    if (xfirst != ((a == 4 || a == 5) && v != 0) || zfirst) {
      cerr << "single patch mismatch " << a << " " << v << " " << xfirst << " "
           << zfirst << endl;
      return 1;
    }
    tested++;
    successful += xfirst;
  }
  cout << "y=11 single patches " << tested << ", permitting x first "
       << successful << ", permitting z first 0" << endl;
  return 0;
}
int two_patches(int side, int shard, int count) {
  int tested = 0;
  if (side == 1) {
    int i = 0;
    for (int a : {4, 5})
      for (int v = 1; v < 16; v++)
        for (int w = 0; w < 16; w++, i++)
          if (i % count == shard) {
            if (small(fixed_rows(1, 11, 0, {{a, v}, {11, w}}), 3))
              return 1;
            tested++;
          }
  } else {
    int i = 0;
    for (int v = 1; v < 16; v++) {
      if ((v - 1) % count == shard && small(fixed_rows(0, 6, 1, {{6, v}}), 4))
        return 1;
      for (int a = 0; a < 16; a++)
        if (a != 6 && a != 1 && a != 2)
          for (int w = 0; w < 16; w++) {
            if (w == (a == 0 ? 6 : 0))
              continue;
            if ((i++) % count != shard)
              continue;
            if (small(fixed_rows(0, 6, 1, {{6, v}, {a, w}}), 3))
              return 1;
            tested++;
          }
    }
  }
  cout << (side == 1 ? "y=11" : "x=6") << " two-patch obstructions " << tested
       << endl;
  return 0;
}
} // namespace raw_pair_normalization

int main(int argc, char **argv) {
  using namespace raw_pair_normalization;
  if (argc < 2)
    return 2;
  string task = argv[1];
  int shard = argc > 2 ? stoi(argv[2]) : 0,
      count = argc > 3 ? stoi(argv[3]) : 1;
  if (shard < 0 || count <= shard)
    return 2;
  if (task == "lines")
    return lines();
  if (task == "x-preparations")
    return x_preparations();
  if (task == "y-single")
    return y_single(shard, count);
  if (task == "y-double")
    return two_patches(1, shard, count);
  if (task == "x-patches")
    return two_patches(0, shard, count);
  return 2;
}
