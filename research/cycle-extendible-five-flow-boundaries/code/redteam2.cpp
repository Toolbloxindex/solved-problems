// Independent exact checker for the finite claims of SPAN-BARRIER.md.
// Compile with g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
constexpr int n = 12;
constexpr unsigned all = (1u << n) - 1;
using Mask = unsigned;
using Word = std::uint64_t;
using Boundary = std::array<int, n>;
using Row = std::vector<Word>;
using Permutation = std::array<int, n>;
using Pattern = std::array<Mask, 2>;

void require(bool test, const char* message) {
    if (!test) throw std::runtime_error(message);
}

std::vector<Permutation> dihedral() {
    std::vector<Permutation> group;
    for (int direction : {1, -1}) {
        for (int shift = 0; shift < n; ++shift) {
            Permutation map{};
            for (int i = 0; i < n; ++i) map[i] = (shift + direction * i + n) % n;
            group.push_back(map);
        }
    }
    return group;
}

unsigned packed(const Boundary& boundary) {
    unsigned code = 0;
    for (int value : boundary) code = 4 * code + value - 1;
    return code;
}

bool has_flow(const Boundary& boundary, Mask omitted = 0) {
    for (int first = 1; first <= 4; ++first) {
        int edge = first;
        for (int i = 0; i < n; ++i) {
            if (!(omitted & (1u << i))) edge = (edge + boundary[i]) % 5;
            if (!edge) break;
        }
        if (edge == first) return true;
    }
    return false;
}

struct Geometry {
    const std::vector<Permutation> maps = dihedral();
    std::array<std::array<Mask, all + 1>, 2 * n> images{};
    std::map<Pattern, unsigned> patterns;
    unsigned count = 0;

    Geometry() {
        for (unsigned g = 0; g < maps.size(); ++g) {
            for (Mask mask = 1; mask <= all; ++mask) {
                images[g][mask] = images[g][mask & (mask - 1)]
                    | (1u << maps[g][std::countr_zero(mask)]);
            }
        }
        std::vector<Mask> edges;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) edges.push_back((1u << i) | (1u << j));
        }
        for (Mask edge : edges) {
            for (Mask other : edges) {
                if (edge >= other || (edge & other) || patterns.contains({edge, other})) continue;
                for (const auto& image : images) {
                    const auto [low, high] = std::minmax(image[edge], image[other]);
                    patterns[{low, high}] = count;
                }
                ++count;
            }
        }
    }
};

// A partition is keyed by the ordered list of its disjoint block masks.
// Generate all singleton-free partitions as restricted-growth strings.
struct Incidence {
    explicit Incidence(const Geometry& geometry) : geometry(geometry) {
        std::array<Mask, n> blocks{};
        enumerate(0, 0, blocks);
    }

    static Word append(Word code, Mask block) {
        // The least element determines order. Its bit is redundant because
        // previous blocks already determine the least unassigned element.
        const unsigned least = std::countr_zero(block);
        return (code << (n - 1 - least)) | (block >> (least + 1));
    }

    static Word key(const std::array<Mask, n>& blocks, unsigned size) {
        std::array<Mask, n> ordered{};
        for (unsigned i = 0; i < size; ++i) ordered[std::countr_zero(blocks[i])] = blocks[i];
        Word code = 1;
        for (Mask block : ordered) {
            if (block) code = append(code, block);
        }
        return code;
    }

    void enumerate(int i, unsigned size, std::array<Mask, n>& blocks) {
        if (i == n) {
            for (unsigned j = 0; j < size; ++j) {
                if (std::has_single_bit(blocks[j])) return;
            }
            Word code = key(blocks, size);
            if (orbit.contains(code)) return;
            for (const auto& image : geometry.images) {
                std::array<Mask, n> transformed{};
                for (unsigned j = 0; j < size; ++j) transformed[j] = image[blocks[j]];
                orbit.emplace(key(transformed, size), count);
            }
            ++count;
            return;
        }
        for (unsigned j = 0; j <= size; ++j) {
            blocks[j] |= 1u << i;
            enumerate(i + 1, size + (j == size), blocks);
            blocks[j] ^= 1u << i;
        }
    }

    Row row(const Boundary& boundary) const {
        std::array<unsigned char, all + 1> sums{};
        // Compute every subset sum by adding one coordinate at a time.
        for (unsigned i = 0; i < n; ++i) {
            for (Mask mask = 0; mask < (1u << i); ++mask) {
                sums[mask | (1u << i)] = (sums[mask] + boundary[i]) % 5;
            }
        }
        Row result((count + 63) / 64);
        toggle(all, 1, sums, result);
        return result;
    }

    void toggle(Mask left, Word code, const auto& sums, Row& row) const {
        if (!left) {
            unsigned col = orbit.at(code);
            row[col / 64] ^= Word{1} << (col % 64);
            return;
        }
        Mask first = left & -left;
        Mask rest = left ^ first;
        for (Mask other = rest; other; other = (other - 1) & rest) {
            Mask block = first | other;
            if (!sums[block]) toggle(left ^ block, append(code, block), sums, row);
        }
    }

    const Geometry& geometry;
    std::unordered_map<Word, unsigned> orbit;
    unsigned count = 0;
};

// Highest-column pivots. A frozen echelon basis gives a linear remainder
// map, and further eliminations of those remainders measure quotient rank.
struct Echelon {
    explicit Echelon(unsigned columns) : pivots(columns) {}

    bool eliminate(Row& row, bool insert) {
        for (int i = int(row.size()) - 1; i >= 0; --i) {
            Word scan = row[i];
            while (scan) {
                unsigned bit = std::bit_width(scan) - 1;
                Row& pivot = pivots[64 * i + bit];
                if (pivot.empty()) {
                    if (insert) {
                        row.resize(i + 1);
                        pivot = std::move(row);
                        ++rank;
                        return true;
                    }
                } else {
                    for (int j = 0; j <= i; ++j) row[j] ^= pivot[j];
                }
                scan = row[i] & ((Word{1} << bit) - 1);
            }
        }
        return false;
    }

    std::vector<Row> pivots;
    unsigned rank = 0;
};

void supports(const Geometry& geometry, const Boundary& boundary, auto& singles, auto& pairs) {
    std::vector<Mask> compatible;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (boundary[i] + boundary[j] != 5) continue;
            Mask edge = (1u << i) | (1u << j);
            compatible.push_back(edge);
            int distance = std::min(j - i, n - j + i);
            if (has_flow(boundary, edge)) singles[distance - 1] = true;
        }
    }
    for (Mask first : compatible) {
        for (Mask second : compatible) {
            if (first < second && !(first & second) && has_flow(boundary, first | second)) {
                pairs[geometry.patterns.at({first, second})] = true;
            }
        }
    }
}
}

int main() {
    const Geometry geometry;
    require(geometry.count == 84 && geometry.patterns.size() == 1485, "template coverage");
    const Incidence incidence(geometry);
    require(incidence.count == 25421 && incidence.orbit.size() == 580317, "column enumeration");
    Echelon cycle(incidence.count);
    std::vector<Boundary> bad;
    std::vector<bool> visited(1u << (2 * n));
    constexpr int inverse[] = {0, 1, 3, 2, 4};
    unsigned normalized_good = 0;
    unsigned good_orbits = 0;
    // Fix the *last* coordinate to 1, and determine the first by balance.
    for (unsigned code = 0; code < (1u << (2 * (n - 2))); ++code) {
        Boundary boundary{};
        boundary.back() = 1;
        int total = 1;
        for (int i = 1; i < n - 1; ++i) {
            boundary[i] = 1 + ((code >> (2 * (n - 2 - i))) & 3);
            total += boundary[i];
        }
        boundary.front() = (5 - total % 5) % 5;
        if (!boundary.front()) continue;
        const bool good = has_flow(boundary);
        normalized_good += good;
        if (visited[packed(boundary)]) continue;
        for (const auto& map : geometry.maps) {
            Boundary image{};
            int scale = inverse[boundary[map.back()]];
            for (int i = 0; i < n; ++i) image[i] = scale * boundary[map[i]] % 5;
            visited[packed(image)] = true;
        }
        if (good) {
            ++good_orbits;
            Row row = incidence.row(boundary);
            cycle.eliminate(row, true);
        } else {
            bad.push_back(boundary);
        }
    }
    require(normalized_good == 130813 && good_orbits == 5697 && bad.size() == 29825,
            "boundary coverage");
    require(cycle.rank == 5446, "cycle rank");
    std::cout << "C12 normalized good=" << normalized_good << " good orbits=" << good_orbits
              << " bad orbits=" << bad.size() << " cycle rank=" << cycle.rank << std::endl;

    std::vector<Echelon> singles(6, Echelon(incidence.count));
    std::vector<Echelon> pairs(geometry.count, Echelon(incidence.count));
    constexpr unsigned single_target = 6226;
    constexpr unsigned pair_target = 5698;
    unsigned remaining = singles.size() + pairs.size();
    for (const Boundary& boundary : bad) {
        std::array<bool, 6> single_support{};
        std::array<bool, 84> pair_support{};
        supports(geometry, boundary, single_support, pair_support);
        // Each orbit column is invariant. One eligible alignment gives the
        // same row for every template in its orbit by dihedral transport.
        Row remainder;
        auto update = [&](auto& bases, const auto& support, unsigned target) {
            for (unsigned i = 0; i < bases.size(); ++i) {
                if (!support[i] || cycle.rank + bases[i].rank == target) continue;
                if (remainder.empty()) {
                    remainder = incidence.row(boundary);
                    cycle.eliminate(remainder, false);
                }
                Row row = remainder;
                bases[i].eliminate(row, true);
                if (cycle.rank + bases[i].rank == target) --remaining;
            }
        };
        update(pairs, pair_support, pair_target);
        update(singles, single_support, single_target);
        if (!remaining) break;
    }
    require(!remaining, "union rank targets");
    std::cout << "Six single-pair union ranks >= " << single_target
              << "; all 84 two-pair union ranks >= " << pair_target << '\n';
}
