// Exhaust five further instructions on a fiber with one fixed input word.
// Reuse the same all-opcode, writable-memory solver as the individual row tests.
#define main small_cycle_command_line
#include "small_cycle_word_ram_census.cpp"
#undef main

int main(int argc, char **argv) {
  try {
    if (argc < 2 || argc > 6 || argc % 2 != 0)
      throw invalid_argument("expected pinned word index, then zero, one or two address/value pairs");
    int pinned = integer(argv[1], 0, 2);
    width = 3;
    alphabet = 8;
    wordMask = 7;
    Mem memory{};
    Reg regs;
    for (int v = 0; v < alphabet; ++v)
      regs.push_back(constant(v));
    sort(regs.begin(), regs.end());
    M domain = 0;
    int lane = 0;
    for (int file = 0; file < 256; ++file) {
      if (((file >> (3*pinned)) & 7) != 3)
        continue;
      M bit = M(1) << lane++;
      domain |= bit;
      for (int i = 0; i < 8; ++i)
        if ((file & ((1 << i) | (1 << ((i+1)%8)))) == 0) {
          target |= bit;
          break;
        }
      for (int j = 0; j < 3; ++j)
        memory[j] = selectRows(bit, constant((file >> (3*j)) & 7), memory[j]);
    }
    for (int i = 2; i < argc; i += 2) {
      int address = integer(argv[i], 0, 7), value = integer(argv[i+1], 0, 7);
      if (address < 3 && address != pinned)
        throw invalid_argument("an unread varying input word would be destroyed");
      memory[address] = constant(value);
    }
    return solve(5, domain, regs, memory) ? 1 : 0;
  } catch (const invalid_argument &e) {
    fprintf(stderr, "%s\n", e.what());
    return 2;
  }
}
