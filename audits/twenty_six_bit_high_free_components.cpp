// Compile with c++ -std=c++20 -O3 twenty_six_bit_high_free_components.cpp.
// Five-bit native census for the finite selector files at lengths 23 through 29.
#include "five_bit_native_planes.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using Five = std::array<int, 5>;
using Row = std::array<unsigned char, 8>; // four local inputs, three results, optional outside singleton
using Components = std::array<int, 7>;
using OpTable = std::array<std::array<std::array<int, 32>, 32>, 20>;

OpTable make_table() {
    OpTable table{};
    for (int a = 0; a < 32; ++a) for (int b = 0; b < 32; ++b) {
        Word x{}, y{};
        for (int j = 0; j < 5; ++j) {
            x[j] = (a >> j) & 1;
            y[j] = (b >> j) & 1;
        }
        for (int f = And; f <= Sge; ++f) {
            auto z = operation(f, x, y, 1);
            for (int j = 0; j < 5; ++j) table[f][a][b] |= (z[j] & 1) << j;
        }
    }
    return table;
}

struct Instance {
    int length;
    Five center;
    int tip; // value of the outside source when length > 25
    int outside_site = 5;

    int site(int i) const { return i < outside_site ? i : i + 1; }

    int address_count() const { return (length + 4) / 5; }

    bool negative(const Five& words) const {
        unsigned file = unsigned(tip) << (5 * outside_site);
        for (int j = 0; j < 5; ++j) file |= unsigned(words[j]) << (5 * site(j));
        if (file >= (1u << length)) return false; // every counted witness must be legal
        int split = length / 2;
        unsigned positive = file & ((1u << split) - 1), negatives = file >> split;
        return (positive & negatives) != 0 || negatives == ((1u << (length - split)) - 1);
    }
};

bool compare(int guard, int x, int y) {
    switch (guard) {
        case 0: return x == y;
        case 1: return x < y;
        case 2: return y < x;
        case 3: return (x ^ 16) < (y ^ 16);
        case 4: return (y ^ 16) < (x ^ 16);
        default: throw std::runtime_error("unknown guard");
    }
}

bool redundant_order(int f, int x, int y) {
    return y < x && (f == And || f == Or || f == Xor || f == Add ||
                     f == Mul || f == Eq || f == Ne);
}

struct Arm {
    std::vector<int> sites;
    std::vector<Node> factors;
    Row base;
    int port;
    std::uint32_t sampled_negative_values;

    int evaluate(const OpTable& op, const Five& input, int address_count) const {
        Row row{};
        int n = 0;
        for (int site : sites) row[n++] = input[site];
        for (auto [f, x, y] : factors) {
            int v = op[f][row[x]][row[y]];
            if (base[n] < address_count && v != base[n]) return -1;
            row[n++] = v;
        }
        return row[port];
    }
};

struct Census {
    const OpTable& op;
    const Instance& instance;
    const Five& original;
    std::vector<int> sites;
    bool singleton_branch;
    std::vector<Arm>* arms;
    int outside = -1, port = -1, root_guard = -1;
    std::array<std::vector<int>, 32> singleton_guards;
    int size;
    Row base{};
    std::array<Node, 3> steps{};
    std::vector<Row> samples, extra_witnesses;
    long long final_checks = 0;

    Census(const OpTable& table, const Instance& file, int subset, bool check_branch = false,
           std::vector<Arm>* collect_arms = nullptr)
        : op(table), instance(file), original(file.center), singleton_branch(check_branch), arms(collect_arms), size(std::popcount(unsigned(subset))) {
        for (int j = 0; j < 5; ++j) if ((subset >> j) & 1) sites.push_back(j);
        for (int j = 0; j < size; ++j) base[j] = original[sites[j]];
        if (singleton_branch) {
            if (size != 4) throw std::runtime_error("singleton split needs four other sources");
            for (int j = 0; j < 5; ++j) if (!(subset & (1 << j))) outside = j;
            int raw = original[outside];
            base[7] = raw;
            for (int p = 0; p < 32; ++p) for (int guard = 0; guard < 5; ++guard) {
                Five row = original;
                bool possible = true;
                for (int val = 0; val < 32; ++val) {
                    row[outside] = val;
                    if (instance.negative(row) && compare(guard, raw, p) == compare(guard, val, p)) {
                        possible = false;
                        break;
                    }
                }
                if (possible) singleton_guards[p].push_back(guard);
            }
        }
        std::mt19937 random(418);
        for (int i = 0; i < 2000; ++i) {
            Row row{};
            for (int j = 0; j < size; ++j) {
                if (random() % 2 && i < 900) row[j] = base[j];
                else row[j] = random() % 3 == 0 ? 31 : random() % 32;
            }
            row[7] = base[7];
            if (negative(row)) samples.push_back(row);
        }
    }

    bool negative(const Row& row) const {
        Five words = original;
        for (int j = 0; j < size; ++j) words[sites[j]] = row[j];
        if (singleton_branch) words[outside] = row[7];
        return instance.negative(words);
    }

    bool preserves(Row row) const {
        for (int s = 0; s < size - 1; ++s) {
            auto [f, x, y] = steps[s];
            int output = size + s;
            row[output] = op[f][row[x]][row[y]];
            if (base[output] < instance.address_count() && row[output] != base[output]) return false;
        }
        return !singleton_branch || compare(root_guard, row[7], row[port]) ==
                                    compare(root_guard, base[7], base[port]);
    }

    void complete_check() {
        for (const Row& row : extra_witnesses) if (preserves(row)) return;
        int total_inputs = size + int(singleton_branch);
        for (unsigned code = 0; code < (1u << (5 * total_inputs)); ++code) {
            Row row{};
            for (int j = 0; j < size; ++j) row[j] = (code >> (5 * j)) & 31;
            if (singleton_branch) row[7] = (code >> (5 * size)) & 31;
            if (negative(row) && preserves(row)) {
                extra_witnesses.push_back(row);
                return;
            }
        }
        throw std::runtime_error("free component has no negative edit satisfying its observations");
    }

    void visit(int s, const Components& comp, const std::vector<int>& candidates) {
        int n = size + s;
        for (int x = 0; x < n; ++x) for (int y = 0; y < n; ++y) {
            if (comp[x] & comp[y]) continue; // any such factor would close a cycle
            // Keep every previous wire available to later factors, allowing fanout.
            Components joined = comp;
            int connected = comp[x] | comp[y];
            for (int j = 0; j < n; ++j) if (comp[j] & connected) joined[j] = connected;
            joined[n] = connected;
            for (int f = And; f <= Sge; ++f) {
                if (redundant_order(f, x, y)) continue;
                int center = op[f][base[x]][base[y]];
                base[n] = center;
                steps[s] = {f, x, y};
                // Pin every possible first-load address even if it is never observed.
                // A branch is represented by its pinned 0/1 predicate result.
                if (s == size - 2 && arms) {
                    // The last comparison has only one wire from this arm. An
                    // already bad local edit preserving that wire kills every partner.
                    for (int q = 0; q <= n; ++q) {
                        std::uint32_t bad = 0, base_bit = std::uint32_t(1) << base[q];
                        for (int i : candidates) {
                            const Row& row = samples[i];
                            int v = op[f][row[x]][row[y]];
                            if (center < instance.address_count() && center != v) continue;
                            bad |= std::uint32_t(1) << (q == n ? v : row[q]);
                            if (bad & base_bit) break;
                        }
                        if (!(bad & base_bit)) {
                            std::vector<Node> factors(steps.begin(), steps.begin() + s + 1);
                            arms->push_back({sites, factors, base, q, bad});
                        }
                    }
                } else if (s == size - 2 && singleton_branch) {
                    for (port = 0; port <= n; ++port) {
                        for (int guard : singleton_guards[base[port]]) {
                            root_guard = guard;
                            ++final_checks;
                            bool witness = std::any_of(candidates.begin(), candidates.end(), [&](int i) {
                                const Row& row = samples[i];
                                int v = op[f][row[x]][row[y]];
                                return (center >= instance.address_count() || center == v) &&
                                       compare(guard, row[7], port == n ? v : row[port]) ==
                                       compare(guard, base[7], base[port]);
                            });
                            if (!witness) complete_check();
                        }
                    }
                } else if (s == size - 2) {
                    if (center >= instance.address_count() && !candidates.empty()) continue;
                    ++final_checks;
                    bool witness = std::any_of(candidates.begin(), candidates.end(), [&](int i) {
                        return center >= instance.address_count() || op[f][samples[i][x]][samples[i][y]] == center;
                    });
                    if (!witness) complete_check();
                } else {
                    std::vector<int> remaining;
                    for (int i : candidates) {
                        int v = op[f][samples[i][x]][samples[i][y]];
                        if (center < instance.address_count() && v != center) continue;
                        samples[i][n] = v;
                        remaining.push_back(i);
                    }
                    visit(s + 1, joined, remaining);
                }
            }
        }
    }

    void run() {
        Components comp{};
        for (int j = 0; j < size; ++j) comp[j] = 1 << j;
        std::vector<int> candidates(samples.size());
        std::iota(candidates.begin(), candidates.end(), 0);
        visit(0, comp, candidates);
    }
};

void check_pair_triple(const OpTable& table, const Instance& instance) {
    const Five& center = instance.center;
    std::vector<Five> samples, extra_witnesses;
    std::mt19937 random(82);
    for (int i = 0; i < 6000; ++i) {
        Five row = center;
        for (int j = 0; j < 5; ++j) if (i > 1500 || random() % 2) row[j] = random() % 32;
        if (instance.negative(row)) samples.push_back(row);
    }
    for (unsigned pair = 1; pair < 32; ++pair) {
        if (std::popcount(pair) != 2) continue;
        std::vector<Arm> left, right;
        Census(table, instance, pair, false, &left).run();
        Census(table, instance, 31 ^ pair, false, &right).run();
        int complete_guards = 0;
        for (const Arm& a : left) for (const Arm& b : right) for (int g = 0; g < 5; ++g) {
            int x = a.base[a.port], y = b.base[b.port];
            bool target = compare(g, x, y);
            bool killed_locally = false;
            for (int v = 0; v < 32; ++v) {
                if (((a.sampled_negative_values >> v) & 1) && compare(g, v, y) == target)
                    killed_locally = true;
                if (((b.sampled_negative_values >> v) & 1) && compare(g, x, v) == target)
                    killed_locally = true;
            }
            if (killed_locally) continue;
            ++complete_guards;
            auto witness = [&](const Five& row) {
                int u = a.evaluate(table, row, instance.address_count());
                int v = b.evaluate(table, row, instance.address_count());
                return u >= 0 && v >= 0 && compare(g, u, v) == target;
            };
            if (std::any_of(extra_witnesses.begin(), extra_witnesses.end(), witness) ||
                std::any_of(samples.begin(), samples.end(), witness)) continue;
            bool found = false;
            for (unsigned code = 0; code < (1u << 25); ++code) {
                Five row{};
                for (int j = 0; j < 5; ++j) row[j] = (code >> (5 * j)) & 31;
                if (instance.negative(row) && witness(row)) {
                    extra_witnesses.push_back(row);
                    found = true;
                    break;
                }
            }
            if (!found) throw std::runtime_error("pair/triple comparison has no negative edit");
        }
        std::cout << "Final pair/triple comparison, pair mask " << pair << ", "
                  << complete_guards << " guards after local pruning.\n";
    }
}

void verify_pivots(const Instance& file) {
    if (file.negative(file.center)) throw std::runtime_error("negative center file");
    for (int i = 0; i < 5; ++i) {
        if (file.center[i] < file.address_count() && file.center[i] != file.site(i))
            throw std::runtime_error("raw wire can pin a different marked address");
        bool pivotal = false;
        Five row = file.center;
        for (int v = 0; v < 32; ++v) {
            row[i] = v;
            if (file.negative(row)) pivotal = true;
        }
        if (!pivotal) throw std::runtime_error("missing pivotal edit");
    }
    if (file.address_count() == 6) {
        Instance edit = file;
        bool pivotal = false;
        for (int v = 0; v < 32; ++v) {
            edit.tip = v;
            if (edit.negative(file.center)) pivotal = true;
        }
        if (!pivotal) throw std::runtime_error("missing outside-source pivot");
    }
}

int main() {
    auto table = make_table();
    const Instance repeated{26, {12, 12, 12, 12, 12}, 0};
    const Instance descendant{26, {6, 25, 13, 22, 17}, 0};
    const Instance next{27, descendant.center, 2};
    verify_pivots(next);
    // Only bit 26 differs. The common zero in bit 25 prevents an all-negative bank.
    for (unsigned code = 0; code < (1u << 25); ++code) {
        Five words{};
        for (int j = 0; j < 5; ++j) words[j] = (code >> (5 * j)) & 31;
        if (next.negative(words) != descendant.negative(words))
            throw std::runtime_error("26-to-27 high-word slices differ");
    }
    for (const Instance& file : {repeated, descendant, Instance{23, {6,25,19,13,4}, 0},
                                 Instance{24, {6,25,5,27,8}, 0}, Instance{25, {6,25,5,27,8}, 0},
                                 Instance{28, {6,25,21,12,5}, 3, 4}, Instance{29, {6,25,21,12,5}, 3, 4}}) {
        verify_pivots(file);
        std::cout << "Length " << file.length << ", first word " << file.center[0] << "\n";
        for (unsigned subset = 1; subset < 32; ++subset) {
            int size = std::popcount(subset);
            if (size < 2 || size > 4) continue;
            Census census(table, file, subset);
            census.run();
            std::cout << "High-source mask " << subset << ", " << census.final_checks
                      << " final checks, every tree has a negative edit.\n";
        }
        if (file.center == repeated.center) continue;
        for (unsigned subset = 1; subset < 32; ++subset) {
            if (std::popcount(subset) != 4) continue;
            Census census(table, file, subset, true);
            census.run();
            std::cout << "Final singleton/four comparison, four mask " << subset << ", "
                      << census.final_checks << " final checks.\n";
        }
        check_pair_triple(table, file);
    }
}
