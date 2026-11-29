// c++ -std=c++17 -O3 audits/extremal_sign_seed_census.cpp -o /tmp/seed-census
// /tmp/seed-census
// /tmp/seed-census --histogram | sha256sum
//
// Two distinguished disjoint positive guards on three variables each. For each
// of their nine cross-pairs choose two DISTINCT heads from the remaining four
// variables. Choices at a pair are unordered; variable names are distinct.
// The histogram gives counts by the number of pivotal Horn rows among the 18.
// The two guards have no pivotal sign since the all-true assignment survives.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Count = std::uint64_t;
using Digits = std::array<int, 9>;
using Perm3 = std::array<int, 3>;

constexpr int cells = 9, choices = 6, signs = 18;
constexpr int classes = 9;
constexpr std::array<const char*, classes> names = {
    "identity/identity", "identity/transposition", "identity/3-cycle",
    "transposition/transposition", "transposition/3-cycle", "3-cycle/3-cycle",
    "swap:identity", "swap:transposition", "swap:3-cycle"
};

struct Clause {
    Mask ordinary = 0, switched = 0;
};

struct Choice {
    std::array<int, 2> head{};
    std::array<Clause, 2> row{};
    Mask one = 0, two = 0;
};

struct Symmetry {
    int kind = 0;
    bool swaps = false;
    std::array<int, cells> target{};
    std::array<std::array<int, choices>, cells> rename_choice{};
    // Position-weighted digit of the image of each local choice.
    std::array<std::array<int, choices>, cells> image{};
};

int cycle_type(const Perm3& p) {
    int fixed = (p[0] == 0) + (p[1] == 1) + (p[2] == 2);
    return fixed == 3 ? 0 : fixed == 1 ? 1 : 2;
}

int conjugacy_class(const Perm3& left, const Perm3& right, bool swap) {
    if (swap) {
        Perm3 square_on_left{};
        for (int i = 0; i < 3; ++i) square_on_left[i] = right[left[i]];
        return 6 + cycle_type(square_on_left);
    }
    int a = cycle_type(left), b = cycle_type(right);
    if (a > b) std::swap(a, b);
    constexpr int unordered_type[3][3] = {{0, 1, 2}, {-1, 3, 4}, {-1, -1, 5}};
    return unordered_type[a][b];
}

struct OrbitCensus {
    std::vector<Symmetry> group;
    std::vector<signed char> marked;
    std::array<std::array<Count, 73>, signs + 1> by_size{};
    std::array<std::array<Count, classes>, signs + 1> fixed_pairs{};
    std::array<unsigned, classes> class_sizes{};

    OrbitCensus(const std::vector<Symmetry>& all, bool allow_swap, int total)
        : marked(total, -1) {
        for (const auto& s : all) {
            if (!s.swaps || allow_swap) {
                group.push_back(s);
                ++class_sizes[s.kind];
            }
        }
    }

    void record(int ordinal, const Digits& digits, int pivotal) {
        if (marked[ordinal] != -1) {
            assert(marked[ordinal] == pivotal);
            return;
        }
        unsigned orbit_size = 0, stabilizer_size = 0;
        std::array<unsigned, classes> stabilizer{};
        for (const auto& s : group) {
            int index = 0;
            for (int i = 0; i < cells; ++i) index += s.image[i][digits[i]];
            if (marked[index] == -1) {
                marked[index] = static_cast<signed char>(pivotal);
                ++orbit_size;
            } else {
                assert(marked[index] == pivotal);
            }
            if (index == ordinal) {
                ++stabilizer_size;
                ++stabilizer[s.kind];
            }
        }
        assert(orbit_size * stabilizer_size == group.size());
        ++by_size[pivotal][orbit_size];
        // Each indicated type is conjugacy-invariant (also a union of
        // conjugacy classes for the ordered-guard subgroup). Its stabilizer
        // intersection has the same size at all points of this orbit.
        for (int k = 0; k < classes; ++k)
            fixed_pairs[pivotal][k] += orbit_size * stabilizer[k];
    }

    Count count(int p) const {
        return std::accumulate(by_size[p].begin(), by_size[p].end(), Count{0});
    }

    void verify(int p, Count labeled) const {
        Count weighted = 0, fixed = 0;
        for (int size = 1; size <= 72; ++size) weighted += size * by_size[p][size];
        for (auto n : fixed_pairs[p]) fixed += n;
        assert(weighted == labeled && fixed == count(p) * group.size());
    }
};

struct SeedCensus {
    std::array<std::array<Choice, choices>, cells> option{};
    std::array<int, cells + 1> power{};
    std::array<Mask, signs + 1> prefix{};
    Mask required = 0, guard_models = 0;
    Digits digits{};
    std::array<Count, signs + 1> labeled{};
    std::vector<Symmetry> all;

    SeedCensus() {
        power[0] = 1;
        for (int i = 0; i < cells; ++i) power[i + 1] = choices * power[i];
        std::vector<int> rectangles;
        for (int truth = 0; truth < 64; ++truth) {
            if ((truth & 7) && (truth & 56)) {
                guard_models |= Mask{1} << truth;
                if (truth != 63) rectangles.push_back(truth);
            }
        }
        assert(rectangles.size() == 48);
        required = (Mask{1} << rectangles.size()) - 1;
        prefix[0] = guard_models;
        for (int i = 0; i < cells; ++i) {
            int a = i / 3, b = 3 + i % 3, k = 0;
            for (int h = 0; h < 6; ++h) for (int j = h + 1; j < 6; ++j) {
                if (h == a || h == b || j == a || j == b) continue;
                auto& c = option[i][k++];
                c.head = {h, j};
                for (int truth = 0; truth < 64; ++truth) {
                    bool body = (truth & (1 << a)) && (truth & (1 << b));
                    for (int s = 0; s < 2; ++s) {
                        bool head = (truth & (1 << c.head[s])) != 0;
                        if (!body || head) c.row[s].ordinary |= Mask{1} << truth;
                        if (!body || !head) c.row[s].switched |= Mask{1} << truth;
                    }
                }
                // Independent cut count for every nonempty proper rectangle.
                for (unsigned r = 0; r < rectangles.size(); ++r) {
                    int u = rectangles[r];
                    if (!(u & (1 << a)) || !(u & (1 << b))) continue;
                    int out = !(u & (1 << h)) + !(u & (1 << j));
                    if (out >= 1) c.one |= Mask{1} << r;
                    if (out >= 2) c.two |= Mask{1} << r;
                }
            }
            assert(k == choices);
        }
        Perm3 left = {0, 1, 2};
        do {
            Perm3 right = {0, 1, 2};
            do {
                for (bool swap : {false, true}) {
                    Symmetry s;
                    s.swaps = swap;
                    s.kind = conjugacy_class(left, right, swap);
                    auto rename = [&](int v) {
                        if (v < 3) return left[v] + (swap ? 3 : 0);
                        return right[v - 3] + (swap ? 0 : 3);
                    };
                    for (int i = 0; i < cells; ++i) {
                        int a = rename(i / 3), b = rename(3 + i % 3);
                        if (a >= 3) std::swap(a, b);
                        int target = 3 * a + (b - 3);
                        s.target[i] = target;
                        for (int k = 0; k < choices; ++k) {
                            auto heads = option[i][k].head;
                            for (auto& h : heads) h = rename(h);
                            std::sort(heads.begin(), heads.end());
                            int out = 0;
                            while (out < choices && option[target][out].head != heads) ++out;
                            assert(out < choices);
                            s.rename_choice[i][k] = out;
                            s.image[i][k] = power[target] * out;
                        }
                    }
                    all.push_back(s);
                }
            } while (std::next_permutation(right.begin(), right.end()));
        } while (std::next_permutation(left.begin(), left.end()));
        assert(all.size() == 72);
    }

    void visit(int i, int ordinal, Mask once, Mask twice, OrbitCensus& ordered,
               OrbitCensus& unordered) {
        if (i == cells) {
            // 64 valuations in parallel. For every row evaluate the entire
            // changed formula by conjoining its true prefix and suffix.
            Mask suffix = ~Mask{0};
            int pivotal = 0;
            for (int k = cells - 1; k >= 0; --k) {
                const auto& opt = option[k][digits[k]];
                for (int j = 1; j >= 0; --j) {
                    const auto& c = opt.row[j];
                    if ((prefix[2 * k + j] & c.switched & suffix) == 0) ++pivotal;
                    suffix &= c.ordinary;
                }
            }
            assert((pivotal == signs) == (twice == required));
            ++labeled[pivotal];
            ordered.record(ordinal, digits, pivotal);
            unordered.record(ordinal, digits, pivotal);
            return;
        }
        for (int k = 0; k < choices; ++k) {
            const auto& c = option[i][k];
            digits[i] = k;
            prefix[2*i+1] = prefix[2*i] & c.row[0].ordinary;
            prefix[2*i+2] = prefix[2*i+1] & c.row[1].ordinary;
            visit(i + 1, ordinal + power[i] * k, once | c.one,
                  twice | c.two | (once & c.one), ordered, unordered);
        }
    }

    // Direct fixed-point check, independent of stabilizer double counting.
    // One choice at a fresh cell determines the choices in its entire cycle.
    Count fixed_extremizers(const Symmetry& symmetry, Digits assignment) const {
        int i = 0;
        while (i < cells && assignment[i] >= 0) ++i;
        if (i == cells) {
            Mask once = 0, twice = 0;
            for (int j = 0; j < cells; ++j) {
                const auto& o = option[j][assignment[j]];
                twice |= o.two | (once & o.one);
                once |= o.one;
            }
            return twice == required;
        }
        Count count = 0;
        for (int k = 0; k < choices; ++k) {
            auto next = assignment;
            int j = i, val = k;
            do {
                next[j] = val;
                val = symmetry.rename_choice[j][val];
                j = symmetry.target[j];
            } while (j != i);
            if (val == k) count += fixed_extremizers(symmetry, next);
        }
        return count;
    }
};

int main(int argc, char** argv) {
    const bool histogram = argc == 2 && std::string(argv[1]) == "--histogram";
    if (argc > 1 && !histogram) {
        std::cerr << "Usage: seed-census [--histogram]\n";
        return EXIT_FAILURE;
    }
    SeedCensus census;
    OrbitCensus ordered(census.all, false, census.power[9]);
    OrbitCensus unordered(census.all, true, census.power[9]);
    census.visit(0, 0, 0, 0, ordered, unordered);
    assert(std::accumulate(census.labeled.begin(), census.labeled.end(), Count{0})
           == static_cast<Count>(census.power[9]));
    Digits free;
    free.fill(-1);
    for (const auto& s : census.all) {
        if (s.kind == 0) continue; // identity was checked on the full cube above
        const auto count = census.fixed_extremizers(s, free);
        assert(count * unordered.class_sizes[s.kind] == unordered.fixed_pairs[signs][s.kind]);
    }
    std::cout << "pivotal,labeled,ordered_guard_orbits,unordered_guard_orbits\n";
    for (int p = 0; p <= signs; ++p) {
        ordered.verify(p, census.labeled[p]);
        unordered.verify(p, census.labeled[p]);
        std::cout << p << ',' << census.labeled[p] << ',' << ordered.count(p)
                  << ',' << unordered.count(p) << '\n';
    }
    if (histogram) return EXIT_SUCCESS;
    for (const OrbitCensus* census_orbits : {&ordered, &unordered}) {
        const auto& o = *census_orbits;
        std::cout << "p=18 group=" << o.group.size() << " orbit_size:orbits";
        for (int k = 1; k <= 72; ++k) {
            if (o.by_size[signs][k]) std::cout << ' ' << k << ':' << o.by_size[signs][k];
        }
        std::cout << '\n';
    }
    std::cout << "p=18 symmetry_type,group_elements,fixed_labeled_per_element\n";
    for (int k = 0; k < classes; ++k) {
        auto size = unordered.class_sizes[k];
        auto count = unordered.fixed_pairs[signs][k];
        assert(size > 0 && count % size == 0);
        std::cout << names[k] << ',' << size << ',' << count / size << '\n';
    }
}
