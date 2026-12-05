// Independent exact check of the double-subdivided 12-cycle exclusion.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
constexpr int length = 12;
constexpr int field = 5;
using Bits = std::array<std::uint64_t, 12>;
using Boundary = std::array<int, 8>;
using Cycle = std::array<int, length>;

void check(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

int sum(const Boundary& boundary, unsigned subset) {
    int total = 0;
    for (; subset; subset &= subset - 1) total += boundary[std::countr_zero(subset)];
    return total;
}

int rank_bound(int terminals) {
    std::array<int, field> permutation{0, 1, 2, 3, 4};
    int total = 0, order = 0;
    do {
        int character = -1;
        for (int i = 0; i < field; ++i) character += (permutation[i] == i);
        int power = 1;
        for (int j = 0; j < terminals; ++j) power *= character;
        total += power;
        ++order;
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    check(total % order == 0, "nonintegral character average");
    return total / order;
}

struct Basis {
    unsigned width;
    int rank = 0;
    std::vector<Bits> pivot;

    explicit Basis(unsigned columns) : width((columns + 63) / 64), pivot(columns) {}

    void add(Bits row) {
        for (unsigned limb = 0; limb < width; ++limb) {
            while (row[limb]) {
                const auto lead = 64 * limb + std::countr_zero(row[limb]);
                auto& slot = pivot[lead];
                if (!slot[limb]) {
                    slot = row;
                    ++rank;
                    return;
                }
                for (unsigned j = limb; j < width; ++j) row[j] ^= slot[j];
            }
        }
    }
};

struct End {
    int size;
    int bound;
    std::vector<Boundary> boundary;
    std::vector<Bits> row;
    std::vector<std::vector<unsigned>> partition;

    explicit End(int spokes) : size(spokes + 2), bound(rank_bound(size)) {
        const unsigned full = (1u << size) - 1;
        std::vector<unsigned> blocks;
        // Choose the next block around the least unused terminal.
        std::function<void(unsigned)> divide = [&](unsigned left) {
            if (!left) {
                partition.push_back(blocks);
                return;
            }
            const unsigned anchor = left & (0u - left), tail = left ^ anchor;
            for (unsigned subset = tail; subset; subset = (subset - 1) & tail) {
                blocks.push_back(anchor | subset);
                divide(tail ^ subset);
                blocks.pop_back();
            }
        };
        divide(full);
        check(partition.size() <= 64 * Bits{}.size(), "partition capacity exceeded");
        Basis all(partition.size());
        for (unsigned encoding = 0; encoding < (1u << (2 * (size - 1))); ++encoding) {
            Boundary b{1};
            unsigned digits = encoding;
            for (int j = 1; j < size; ++j, digits >>= 2) b[j] = 1 + (digits & 3u);
            if (sum(b, full) % field) continue;
            Bits incidence{};
            for (unsigned j = 0; j < partition.size(); ++j) {
                const auto& blocks = partition[j];
                if (std::ranges::all_of(blocks, [&](unsigned block) { return sum(b, block) % field == 0; }))
                    incidence[j / 64] |= std::uint64_t{1} << (j % 64);
            }
            all.add(incidence);
            row.push_back(incidence);
            boundary.push_back(b);
        }
        check(all.rank == bound, "full binary rank differs from character average");
        std::cout << "m=" << size << " rows=" << row.size() << " columns="
                  << partition.size() << " rank=" << all.rank << '\n';
    }
};

bool admissible(std::string_view word, int a) {
    const int b = 10 - a;
    if (std::min(a, b) < 4) return false;
    // A nonconstant cycle side with fewer than four crossings is one proper interval.
    for (int first = 0; first < length; ++first) {
        int mismatch = a;
        for (int span = 1; span < length; ++span) {
            const char label = word[(first + span - 1) % length];
            mismatch += (label == 'b') - (label == 'a');
            if (mismatch < 2) return false;
        }
    }
    return true;
}

bool first_in_orbit(const std::string& word, bool equal) {
    const int v = word.find('v');
    for (int anchor : {0, v}) {
        for (int step : {1, -1}) {
            for (int sides = 0; sides <= int(equal); ++sides) {
                std::string candidate;
                for (int i = 0; i < length; ++i) {
                    char label = word[(anchor + step * i + length) % length];
                    if (anchor && (label == 'u' || label == 'v')) label = label == 'u' ? 'v' : 'u';
                    if (sides && (label == 'a' || label == 'b')) label = label == 'a' ? 'b' : 'a';
                    candidate += label;
                }
                if (candidate < word) return false;
            }
        }
    }
    return true;
}

std::vector<Cycle> contributions(std::string_view word, char side, const End& end) {
    std::vector<Cycle> result;
    result.reserve(end.boundary.size());
    for (const auto& boundary : end.boundary) {
        Cycle prefix{};
        int next_spoke = 2, running = 0;
        for (int i = 0; i < length; ++i) {
            if (word[i] == 'u') running += boundary[0];
            if (word[i] == 'v') running += boundary[1];
            if (word[i] == side) running += boundary[next_spoke++];
            prefix[i] = running % field;
        }
        check(next_spoke == end.size && prefix.back() == 0, "misbound cycle terminals");
        result.push_back(prefix);
    }
    return result;
}

bool direct(std::string_view word, const Boundary& left, const Boundary& right) {
    // Use actual incoming spoke values and each possible starting edge.
    for (int multiplier = 1; multiplier < field; ++multiplier) {
        Cycle incoming{};
        int a = 2, b = 2;
        for (int i = 0; i < length; ++i) {
            switch (word[i]) {
                case 'u': incoming[i] = left[0] + multiplier * right[0]; break;
                case 'v': incoming[i] = left[1] + multiplier * right[1]; break;
                case 'a': incoming[i] = left[a++]; break;
                case 'b': incoming[i] = multiplier * right[b++]; break;
            }
        }
        if (std::ranges::any_of(incoming, [](int x) { return x % field == 0; })) continue;
        for (int start = 1; start < field; ++start) {
            int edge = start;
            bool works = true;
            for (int arrival : incoming) {
                edge = (edge + arrival) % field;
                works &= edge != 0;
            }
            check(edge == start, "cycle did not close");
            if (works) return true;
        }
    }
    return false;
}

using Neighbors = std::array<std::vector<std::vector<unsigned>>, 2>;

Neighbors build(const std::string& word, const End& a, const End& b, std::size_t& probes) {
    const auto left = contributions(word, 'a', a), right = contributions(word, 'b', b);
    Neighbors neighbors{std::vector<std::vector<unsigned>>(left.size()),
                        std::vector<std::vector<unsigned>>(right.size())};
    for (unsigned i = 0; i < left.size(); ++i) {
        for (unsigned j = 0; j < right.size(); ++j) {
            bool compatible = false;
            // Each end is independently gauged to +1 outward at u. The flow
            // on the right is multiplied by q, and (1 + q) must be nonzero.
            for (int q = 1; q <= 3 && !compatible; ++q) {
                if ((a.boundary[i][1] + q * b.boundary[j][1]) % field == 0) continue;
                unsigned seen = 1;
                for (int k = 0; k < length - 1 && seen != 31; ++k)
                    seen |= 1u << ((left[i][k] + q * right[j][k]) % field);
                compatible = seen != 31;
            }
            // Deterministic sparse cross-check against the edge-by-edge solver.
            if (i % 71 == 0 && j % 109 == 0) {
                check(compatible == direct(word, a.boundary[i], b.boundary[j]),
                      "prefix and direct compatibility disagree");
                ++probes;
            }
            if (!compatible) continue;
            neighbors[0][i].push_back(j);
            neighbors[1][j].push_back(i);
        }
    }
    return neighbors;
}

bool refute(const std::array<End, 2>& end, const Neighbors& neighbors,
            std::size_t& zero_steps) {
    std::array<Basis, 2> zeros{Basis(end[0].partition.size()), Basis(end[1].partition.size())};
    std::array<std::vector<bool>, 2> dead{std::vector<bool>(end[0].row.size()),
                                         std::vector<bool>(end[1].row.size())};
    for (bool changed = true; changed;) {
        changed = false;
        for (unsigned s : {0u, 1u}) {
            const unsigned other = 1 - s;
            for (unsigned i = 0; i < dead[s].size(); ++i) {
                if (dead[s][i]) continue;
                const auto& compatible = neighbors[s][i];
                if (zeros[other].rank + int(compatible.size()) < end[other].bound) continue;
                auto test = zeros[other];
                for (unsigned j : compatible) {
                    if (!dead[other][j]) test.add(end[other].row[j]);
                    if (test.rank == end[other].bound) break;
                }
                if (test.rank != end[other].bound) continue;
                changed = true;
                dead[s][i] = true;
                ++zero_steps;
                zeros[s].add(end[s].row[i]);
                if (zeros[s].rank == end[s].bound) return true;
            }
        }
    }
    return false;
}
}

int main(int argc, char** argv) try {
    const bool empty = argc == 2 && std::string_view(argv[1]) == "--empty";
    check(argc == 1 || empty, "usage: redteam6_check [--empty]");
    for (int a : {4, 5}) {
        const std::array<End, 2> end{End(a), End(10 - a)};
        std::string suffix = std::string(a, 'a') + std::string(10 - a, 'b') + "v";
        int labelled = 0, accepted = 0, classes = 0;
        std::size_t zero_steps = 0, probes = 0;
        do {
            const std::string word = "u" + suffix;
            // Every anchored word accounts for 12 labelled words.
            labelled += length;
            if (!admissible(word, a)) continue;
            accepted += length;
            if (!first_in_orbit(word, a == 5)) continue;
            ++classes;
            auto neighbors = build(word, end[0], end[1], probes);
            if (empty)
                for (auto& side : neighbors)
                    for (auto& list : side) list.clear();
            if (!refute(end, neighbors, zero_steps)) {
                std::cerr << "unresolved case " << word << '\n';
                return 1;
            }
        } while (std::next_permutation(suffix.begin(), suffix.end()));
        std::cout << a << '+' << 10 - a << " labelled=" << labelled
                  << " admissible=" << accepted << " orbits=" << classes
                  << " forced_zeros=" << zero_steps << " direct_probes=" << probes << '\n';
    }
    std::cout << "PASS\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
