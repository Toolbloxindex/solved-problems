// Exact finite replay of the double-subdivided exterior cut reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
constexpr int cycle_size = 12;
constexpr unsigned cycle_mask = (1u << cycle_size) - 1;
constexpr int max_columns = 715;
constexpr int limbs = (max_columns + 63) / 64;
using Row = std::array<std::uint64_t, limbs>;
using Boundary = std::array<int, 8>;
using PartialSums = std::array<int, cycle_size>;
using Lists = std::array<std::vector<std::vector<int>>, 2>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

struct Basis {
    std::array<Row, max_columns> pivots{};
    int rank = 0;

    void insert(Row row, int width) {
        for (int i = width - 1; i >= 0; --i) {
            while (row[i]) {
                int column = 64 * i + int(std::bit_width(row[i])) - 1;
                const Row& pivot = pivots[column];
                if (!pivot[i]) {
                    pivots[column] = row;
                    ++rank;
                    return;
                }
                for (int j = 0; j <= i; ++j) row[j] ^= pivot[j];
            }
        }
    }
};

struct TerminalSpace {
    int terminals;
    int dimension;
    int width;
    std::vector<Boundary> boundaries;
    std::vector<Row> rows;

    TerminalSpace(int size, int first_cut_value) : terminals(size) {
        // Character formula in the proof for the characteristic-zero dimension.
        dimension = ((1 << (2 * size)) + 10 * (1 << size) + 20
                     + (size % 2 ? -44 : 44)) / 120;
        Boundary state{};
        state[size - 2] = first_cut_value;
        auto enumerate_values = [&](auto&& recurse, int i, int sum) -> void {
            if (i == size - 2) {
                state[size - 1] = (5 - sum % 5) % 5;
                if (state[size - 1]) boundaries.push_back(state);
                return;
            }
            for (int value = 1; value <= 4; ++value) {
                state[i] = value;
                recurse(recurse, i + 1, sum + value);
            }
        };
        enumerate_values(enumerate_values, 0, first_cut_value);

        std::vector<std::vector<unsigned>> columns;
        std::array<unsigned, 8> blocks{};
        auto enumerate_partitions = [&](auto&& recurse, int i, int used) -> void {
            if (i == size) {
                std::vector<unsigned> partition(blocks.begin(), blocks.begin() + used);
                if (std::ranges::none_of(partition, [](unsigned b) { return std::has_single_bit(b); }))
                    columns.push_back(std::move(partition));
                return;
            }
            for (int j = 0; j <= used; ++j) {
                blocks[j] |= 1u << i;
                recurse(recurse, i + 1, std::max(used, j + 1));
                blocks[j] ^= 1u << i;
            }
        };
        enumerate_partitions(enumerate_partitions, 0, 0);
        require(columns.size() <= max_columns, "column limit exceeded");
        width = int((columns.size() + 63) / 64);
        rows.resize(boundaries.size());
        Basis whole;
        for (std::size_t k = 0; k < boundaries.size(); ++k) {
            const auto& boundary = boundaries[k];
            std::array<int, 256> sum{};
            for (unsigned set = 1; set < (1u << size); ++set)
                sum[set] = sum[set & (set - 1)] + boundary[std::countr_zero(set)];
            for (std::size_t c = 0; c < columns.size(); ++c)
                if (std::ranges::all_of(columns[c], [&](unsigned block) { return sum[block] % 5 == 0; }))
                    rows[k][c / 64] |= std::uint64_t{1} << (c % 64);
            whole.insert(rows[k], width);
        }
        require(whole.rank == dimension, "whole-space binary rank mismatch");
        std::cout << "terminals=" << terminals << " first-cut=" << first_cut_value
                  << " boundaries=" << boundaries.size() << " columns=" << columns.size()
                  << " rank=" << whole.rank << '\n';
    }
};

bool cut_allowed(const std::string& word) {
    unsigned end[2]{};
    for (int i = 0; i < cycle_size; ++i)
        if (word[i] < '2') end[word[i] - '0'] |= 1u << i;
    for (unsigned side = 0; side <= cycle_mask; ++side) {
        unsigned shifted = ((side << 1) | (side >> (cycle_size - 1))) & cycle_mask;
        int crossings = std::popcount(side ^ shifted);
        if (crossings >= 4) continue;
        int spokes = std::popcount(end[0] & ~side) + std::popcount(end[1] & side);
        if (2 + crossings + spokes < 6) return false;
    }
    return true;
}

std::string representative(std::string word, bool equal_ends) {
    std::string best = word;
    for (int exchange = 0; exchange <= int(equal_ends); ++exchange) {
        for (int middles = 0; middles < 2; ++middles) {
            for (int direction = 0; direction < 2; ++direction) {
                for (int i = 0; i < cycle_size; ++i) {
                    best = std::min(best, word);
                    std::rotate(word.begin(), word.begin() + 1, word.end());
                }
                std::reverse(word.begin(), word.end());
            }
            for (char& label : word) if (label >= '2') label = label == '2' ? '3' : '2';
        }
        for (char& label : word) if (label <= '1') label = label == '0' ? '1' : '0';
    }
    return best;
}

std::map<std::string, int> orders(int left_spokes, int& total_words) {
    std::map<std::string, int> groups;
    std::string word = std::string(left_spokes, '0') + std::string(10 - left_spokes, '1') + "23";
    do {
        ++total_words;
        if (cut_allowed(word)) ++groups[representative(word, left_spokes == 5)];
    } while (std::next_permutation(word.begin(), word.end()));
    return groups;
}

std::vector<PartialSums> sums(const std::string& word, const TerminalSpace& space, char end) {
    std::vector<PartialSums> result;
    result.reserve(space.boundaries.size());
    for (const Boundary& boundary : space.boundaries) {
        PartialSums partial{};
        int spoke = 0;
        int prefix = 0;
        for (int j = 0; j < cycle_size; ++j) {
            if (word[j] == end) prefix += boundary[spoke++];
            if (word[j] == '2') prefix += boundary[space.terminals - 2];
            if (word[j] == '3') prefix += boundary[space.terminals - 1];
            partial[j] = prefix % 5;
        }
        require(spoke == space.terminals - 2 && partial.back() == 0, "bad boundary balance");
        result.push_back(partial);
    }
    return result;
}

Lists compatible_rows(const std::string& word, const TerminalSpace& left, const TerminalSpace& right) {
    Lists compatible;
    const auto a = sums(word, left, '0'), b = sums(word, right, '1');
    compatible[0].resize(a.size());
    compatible[1].resize(b.size());
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < b.size(); ++j) {
            for (int t = 2; t <= 4; ++t) {
                if ((left.boundaries[i][left.terminals - 1]
                       + t * right.boundaries[j][right.terminals - 1]) % 5 == 0)
                    continue;
                unsigned starts = 0b11110;
                for (int k = 0; k < cycle_size && starts; ++k)
                    starts &= ~(1u << ((25 - a[i][k] - t * b[j][k]) % 5));
                if (starts) {
                    compatible[0][i].push_back(int(j));
                    compatible[1][j].push_back(int(i));
                    break;
                }
            }
        }
    return compatible;
}

bool refutes(const TerminalSpace& left, const TerminalSpace& right, const Lists& compatible,
             std::size_t& exclusions) {
    const std::array<const TerminalSpace*, 2> spaces{&left, &right};
    std::array<Basis, 2> forced;
    std::array<std::vector<bool>, 2> zero{
        std::vector<bool>(left.rows.size()), std::vector<bool>(right.rows.size())};
    bool progress;
    do {
        progress = false;
        for (int s : {1, 0}) {
            const auto& this_side = *spaces[s];
            const auto& other = *spaces[1 - s];
            for (std::size_t i = 0; i < this_side.rows.size(); ++i) {
                if (zero[s][i]) continue;
                const auto& possible = compatible[s][i];
                if (forced[1 - s].rank + int(possible.size()) < other.dimension) continue;
                Basis test = forced[1 - s];
                for (int j : possible) {
                    if (!zero[1 - s][j]) test.insert(other.rows[j], other.width);
                    if (test.rank == other.dimension) break;
                }
                if (test.rank != other.dimension) continue;
                progress = true;
                ++exclusions;
                zero[s][i] = true;
                forced[s].insert(this_side.rows[i], this_side.width);
                if (forced[s].rank == this_side.dimension) return true;
            }
        }
    } while (progress);
    return false;
}
}

int main(int argc, char** argv) try {
    const bool control = argc == 2 && std::string_view(argv[1]) == "--empty-compatibility";
    require(argc == 1 || control, "usage: stage6_verify_double_cut [--empty-compatibility]");
    std::size_t exclusions = 0;
    for (int left_spokes : {4, 5}) {
        const TerminalSpace left(left_spokes + 2, 1), right(12 - left_spokes, 4);
        int all = 0, admissible = 0;
        const auto groups = orders(left_spokes, all);
        const auto before = exclusions;
        for (const auto& [word, multiplicity] : groups) {
            auto compatible = compatible_rows(word, left, right);
            if (control)
                for (auto& side : compatible) for (auto& rows : side) rows.clear();
            require(refutes(left, right, compatible, exclusions),
                    "rank propagation left an admissible order unresolved");
            admissible += multiplicity;
        }
        require(groups.size() == (left_spokes == 4 ? 409 : 282)
                && admissible == (left_spokes == 4 ? 18480 : 24024)
                && all == (left_spokes == 4 ? 27720 : 33264), "order totals mismatch");
        std::cout << left_spokes << '+' << 10 - left_spokes << " spokes: " << all
                  << " labelled orders tested, " << admissible << " admissible, "
                  << groups.size() << " verified orbits, " << exclusions - before
                  << " forced-zero steps\n";
    }
    std::cout << "PASS: every admissible order refuted\n";
} catch (const std::exception& e) {
    std::cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
