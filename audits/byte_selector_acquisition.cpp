// Check all one- and two-operation address functions on the five private
// selector examples in the manuscript. Build with C++17 and run without args.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>

namespace {
constexpr unsigned width = 8;
constexpr unsigned size = 1u << width;
constexpr unsigned last = size - 1;
constexpr unsigned sign = size / 2;
constexpr unsigned opcode_count = 24;
constexpr unsigned all_rows = 31;
using Column = std::array<unsigned char, 5>;
using OpcodeTable = std::array<std::array<unsigned char, size>, size>;

const Column selectors{16, 22, 25, 27, 29};
const Column targets{64, 6, 128, 2, 4};
std::array<OpcodeTable, opcode_count> tables{};

unsigned arithmetic_right(unsigned a, unsigned b) {
    unsigned count = std::min(b, width);
    return a < sign ? a >> count : last - ((last - a) >> count);
}

unsigned word_operation(unsigned k, unsigned a, unsigned b) {
    unsigned shift = b % width;
    switch (k) {
    case 0: return a & b;
    case 1: return a | b;
    case 2: return a ^ b;
    case 3: return (a + b) & last;
    case 4: return (a - b) & last;
    case 5: return (a * b) & last;
    case 6: return b >= width ? 0 : (a << b) & last;
    case 7: return a >> std::min(b, width);
    case 8: return arithmetic_right(a, b);
    case 9: return (a << shift) & last;
    case 10: return a >> shift;
    case 11: return arithmetic_right(a, shift);
    case 12: return ((a << shift) | (a >> (width - shift))) & last;
    case 13: return ((a >> shift) | (a << (width - shift))) & last;
    case 14: return a == b;
    case 15: return a < b;
    case 16: return (a ^ sign) < (b ^ sign);
    case 17: return a != b;
    case 18: return a >= b;
    case 19: return (a ^ sign) >= (b ^ sign);
    case 20: return b ? a / b : 0;
    case 21: return b ? a / b : last;
    case 22: return b ? a % b : 0;
    case 23: return b ? a % b : a;
    default: std::abort();
    }
}

Column gate(unsigned op, const Column& a, const Column& b) {
    Column result{};
    for (unsigned i = 0; i < result.size(); ++i)
        result[i] = tables[op][a[i]][b[i]];
    return result;
}

unsigned agreement(const Column& values) {
    unsigned hits = 0;
    for (unsigned i = 0; i < targets.size(); ++i)
        if (values[i] == targets[i]) hits |= 1u << i;
    return hits;
}

bool fits_side(unsigned rows, const std::set<unsigned>& matches) {
    for (unsigned i = 0; i < targets.size(); ++i)
        for (unsigned j = 0; j < targets.size(); ++j)
            if ((rows & ~((1u << i) | (1u << j))) == 0) return true;
    for (unsigned hit : matches)
        if ((rows & ~hit) == 0) return true;
    return false;
}

bool matches_after(unsigned op, const Column& a, const Column& b) {
    for (unsigned i = 0; i < targets.size(); ++i)
        if (tables[op][a[i]][b[i]] != targets[i]) return false;
    return true;
}
} // namespace

int main() {
    for (unsigned k = 0; k < opcode_count; ++k)
        for (unsigned a = 0; a < size; ++a)
            for (unsigned b = 0; b < size; ++b)
                tables[k][a][b] = word_operation(k, a, b);

    std::array<Column, size + 1> operands{};
    for (unsigned a = 0; a < size; ++a) operands[a].fill(a);
    operands[size] = selectors;

    std::set<Column> unary;
    std::set<unsigned> cuts, matches;
    for (const auto& a : operands) {
        for (unsigned k = 0; k < opcode_count; ++k) {
            for (const auto& value : {gate(k, selectors, a), gate(k, a, selectors)}) {
                unary.insert(value);
                if (k >= 14 && k <= 19) {
                    unsigned cut = 0;
                    for (unsigned i = 0; i < targets.size(); ++i)
                        if (value[i]) cut |= 1u << i;
                    cuts.insert(cut);
                }
            }
        }
    }
    for (const auto& u : unary) {
        unsigned hit = agreement(u);
        matches.insert(hit);
        for (unsigned i = 0; i < targets.size(); ++i)
            if ((hit | (1u << i)) == all_rows) return 1;
    }
    for (unsigned cut : cuts)
        if (fits_side(cut, matches) && fits_side(all_rows ^ cut, matches)) return 1;

    std::uint64_t pairs = 0;
    for (const auto& u : unary) {
        for (unsigned i = 0; i <= operands.size(); ++i) {
            const auto& v = i == operands.size() ? u : operands[i];
            for (unsigned k = 0; k < opcode_count; ++k) {
                if (matches_after(k, u, v) || matches_after(k, v, u)) return 1;
                pairs += 2;
            }
        }
    }

    for (unsigned x = 0; x < size; ++x) {
        unsigned u = x & 6;
        unsigned v = word_operation(9, 64, x);
        assert((u == 0) != (v == 0));
        unsigned h = x % 8 < 2 ? 64u << (x % 8) : x & 6;
        assert((u | v) == h);
        for (unsigned b = 0; b < size; ++b) {
            bool base = word_operation(3, b, 1) < sign;
            assert(base != (word_operation(3, b, 129) < sign));
        }
    }
    std::cout << unary.size() << " unary maps and " << cuts.size()
              << " cuts on five selectors, " << pairs
              << " two-operation addresses excluded\n";
}
