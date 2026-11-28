// Replay one next instruction, then exhaust the remaining suffix on up to 64 inputs.
#define main small_cycle_standalone_main
#include "small_cycle_word_ram_census.cpp"
#undef main

#include <fstream>
#include <iostream>

namespace {
struct Action {
  int kind, opcode, left, right;
};

// Operand numbers 0..7 are literals, followed by the preloaded words in order.
string checkAction(Action action, const Reg &operands, const Reg &regs,
                   const Mem &initial, M domain, int fuel) {
  Word a = operands.at(action.left), b = operands.at(action.right);
  if (action.kind == 0) {
    M cut;
    switch (action.opcode) {
    case 0: cut = eq(a, b); break;
    case 1: cut = lt(a, b); break;
    case 2: cut = slt(a, b); break;
    default: throw invalid_argument("invalid comparison");
    }
    if (!solve(fuel, domain & cut, regs, initial))
      return "true-child";
    if (!solve(fuel, domain & ~cut, regs, initial))
      return "false-child";
    return "survives";
  }

  Reg next = regs;
  Mem memory = initial;
  if (action.kind == 3) {
    for (int j = 0; j < 8; ++j)
      memory[j] = selectRows(eq(a, constant(j)), b, memory[j]);
    Reg observable = regs;
    observable.insert(observable.end(), memory.begin(), memory.end());
    if (!labelsDetermined(observable, domain))
      return "indistinguishable";
  } else {
    Word result;
    if (action.kind == 1 && action.opcode >= 0 && action.opcode < 24)
      result = apply(action.opcode, a, b);
    else if (action.kind == 2 && action.opcode == 0)
      result = load(a, memory);
    else
      throw invalid_argument("invalid next instruction");
    next.push_back(result);
    sort(next.begin(), next.end());
    next.erase(unique(next.begin(), next.end()), next.end());
  }
  return solve(fuel, domain, next, memory) ? "survives" : "no-suffix";
}
} // namespace

int main(int argc, char **argv) {
  try {
    if (argc < 5 || argc > 68)
      throw invalid_argument("expected FUEL LOADED ACTIONS and 1..64 distinct masks");
    int fuel = integer(argv[1], 0, 5);
    string loaded = argv[2];
    if (loaded != "0" && loaded != "1" && loaded != "2" &&
        loaded != "01" && loaded != "02" && loaded != "12" && loaded != "012")
      throw invalid_argument("LOADED must be 0, 1, 2, 01, 02, 12, or 012");
    ifstream actions(argv[3]);
    if (!actions)
      throw invalid_argument("could not open action list");

    Mem memory{};
    set<int> distinct;
    M domain = 0;
    for (int i = 4; i < argc; ++i) {
      int file = integer(argv[i], 0, 255);
      if (!distinct.insert(file).second)
        throw invalid_argument("duplicate mask");
      M lane = M(1) << (i - 4);
      domain |= lane;
      int rotated = ((file << 1) & 255) | (file >> 7);
      if ((file | rotated) != 255)
        target |= lane;
      for (int j = 0; j < 3; ++j)
        memory[j] = selectRows(lane, constant((file >> (3*j)) & 7), memory[j]);
    }
    Reg operands;
    for (int v = 0; v < 8; ++v)
      operands.push_back(constant(v));
    for (char digit : loaded)
      operands.push_back(memory[digit - '0']);
    Reg regs = operands;
    sort(regs.begin(), regs.end());
    regs.erase(unique(regs.begin(), regs.end()), regs.end());

    Action action;
    while (actions >> action.kind >> action.opcode >> action.left >> action.right) {
      string outcome = checkAction(action, operands, regs, memory, domain, fuel);
      cout << action.kind << " " << action.opcode << " " << action.left << " "
           << action.right << " " << outcome << "\n";
    }
    if (!actions.eof())
      throw invalid_argument("malformed action list");
  } catch (const exception &e) {
    cerr << "Invalid suffix census: " << e.what() << "\n";
    return 2;
  }
}
