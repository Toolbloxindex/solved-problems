// Symmetry-averaged partition-incidence screening over F_2.
// The cycle row count supplies a rational upper bound for comparison.
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = unsigned;
using Word = std::uint64_t;
using Row = std::vector<Word>;
using State = std::vector<int>;
using Clock = std::chrono::steady_clock;

struct ColumnOrbits {
    unsigned full;
    std::vector<Word> block_keys;
    std::vector<std::vector<Mask>> permutations;
    std::unordered_map<Word, unsigned> index;
    unsigned count = 0;

    explicit ColumnOrbits(int n)
        : full((1u << n) - 1), block_keys(full + 1),
          permutations(2 * n, std::vector<Mask>(full + 1)) {
        for (Mask block = 1; block <= full; ++block) {
            unsigned representative = std::countr_zero(block);
            for (Mask bits = block; bits; bits &= bits - 1) {
                unsigned i = std::countr_zero(bits);
                block_keys[block] |= Word(representative) << (4 * i);
            }
            Mask rest = block & (block - 1);
            for (int offset = 0; offset < n; ++offset) {
                permutations[offset][block] = permutations[offset][rest]
                    | (1u << ((offset + representative) % n));
                permutations[offset + n][block] = permutations[offset + n][rest]
                    | (1u << ((offset + n - representative) % n));
            }
        }
        std::vector<Mask> blocks;
        assign(full, 0, blocks);
    }

    void assign(Mask left, Word key, std::vector<Mask>& blocks) {
        if (!left) {
            if (index.contains(key)) return;
            for (const auto& permutation : permutations) {
                Word image = 0;
                for (Mask block : blocks) image |= block_keys[permutation[block]];
                index.emplace(image, count);
            }
            ++count;
            return;
        }
        Mask first = left & -left;
        Mask others = left ^ first;
        for (Mask part = others; part; part = (part - 1) & others) {
            Mask block = part | first;
            blocks.push_back(block);
            assign(left ^ block, key | block_keys[block], blocks);
            blocks.pop_back();
        }
    }

    void fill(Row& row, const std::vector<int>& sums, Mask left, Word key) const {
        if (!left) {
            unsigned col = index.at(key);
            row[col / 64] ^= Word{1} << (col % 64);
            return;
        }
        Mask first = left & -left;
        Mask others = left ^ first;
        for (Mask part = others; part; part = (part - 1) & others) {
            Mask block = part | first;
            if (sums[block] == 0) fill(row, sums, left ^ block, key | block_keys[block]);
        }
    }

    Row row(const State& state) const {
        std::vector<int> sums(full + 1);
        for (Mask block = 1; block <= full; ++block) {
            sums[block] = (state[std::countr_zero(block)] + sums[block & (block - 1)]) % 5;
        }
        Row result((count + 63) / 64);
        fill(result, sums, full, 0);
        return result;
    }
};

bool extends(const State& state, int a = -1, int b = -1) {
    unsigned residues = 1;
    int position = 0;
    for (int i = 0; i < int(state.size()); ++i) {
        if (i == a || i == b) continue;
        position = (position + state[i]) % 5;
        residues |= 1u << position;
    }
    return position == 0 && residues != 31;
}

unsigned distances(const State& state) {
    const int n = int(state.size());
    unsigned support = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int d = std::min(j - i, n - j + i);
            if ((support >> d) & 1u) continue;
            if ((state[i] + state[j]) % 5 == 0 && extends(state, i, j)) {
                support |= 1u << d;
            }
        }
    }
    return support;
}

struct BoundaryRows {
    std::vector<State> good;
    std::vector<std::pair<State, unsigned>> replacement_only;
    unsigned orbit_count = 0;
    unsigned covered_by_distance[8] = {};

    explicit BoundaryRows(int n) {
        std::vector<bool> used(1u << (2 * n));
        const int inverse[] = {0, 1, 3, 2, 4};
        for (unsigned tail = 0; tail < (1u << (2 * (n - 2))); ++tail) {
            State state(n, 1);
            int sum = 1;
            for (int i = 1; i < n - 1; ++i) {
                state[i] = 1 + ((tail >> (2 * (i - 1))) & 3);
                sum += state[i];
            }
            int last = (5 - sum % 5) % 5;
            if (!last) continue;
            state.back() = last;
            unsigned key = (tail << 2) | ((last - 1u) << (2 * (n - 1)));
            if (used[key]) continue;
            ++orbit_count;
            for (int offset = 0; offset < n; ++offset) {
                for (int direction : {-1, 1}) {
                    unsigned image = 0;
                    for (int j = 0; j < n; ++j) {
                        int value = state[(offset + direction * j + n) % n];
                        image |= (value * inverse[state[offset]] % 5 - 1u) << (2 * j);
                    }
                    used[image] = true;
                }
            }
            unsigned support = distances(state);
            for (int d = 1; d <= n / 2; ++d) {
                covered_by_distance[d] += (support >> d) & 1u;
            }
            if (extends(state)) good.push_back(std::move(state));
            else if (support) replacement_only.emplace_back(std::move(state), support);
        }
    }
};

class Basis {
public:
    explicit Basis(unsigned columns) : basis(columns) {}

    bool insert(Row row) {
        for (unsigned i = 0; i < row.size(); ++i) {
            while (row[i]) {
                unsigned pivot = 64 * i + std::countr_zero(row[i]);
                if (basis[pivot].empty()) {
                    basis[pivot] = std::move(row);
                    ++rank;
                    return true;
                }
                for (unsigned j = i; j < row.size(); ++j) row[j] ^= basis[pivot][j];
            }
        }
        return false;
    }

    Row remainder(Row row) const {
        for (unsigned i = 0; i < row.size(); ++i) {
            Word pending = row[i];
            while (pending) {
                unsigned pivot = 64 * i + std::countr_zero(pending);
                if (basis[pivot].empty()) {
                    pending &= pending - 1;
                } else {
                    for (unsigned j = i; j < row.size(); ++j) row[j] ^= basis[pivot][j];
                    pending = row[i] & (~Word{0} << (pivot % 64));
                }
            }
        }
        return row;
    }

    unsigned rank = 0;

private:
    std::vector<Row> basis;
};

#ifndef LTS_PARTITION_INCIDENCE_LIBRARY
int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("pass one cycle length");
    int n = std::stoi(argv[1]);
    if (n < 5 || n > 13) throw std::invalid_argument("length must be 5 through 13");
    auto start = Clock::now();
    ColumnOrbits columns(n);
    BoundaryRows rows(n);
    std::cout << "n=" << n << " modulus=2 partition_orbits=" << columns.count
              << " all_boundary_orbits=" << rows.orbit_count
              << " cycle_orbits=" << rows.good.size()
              << " replacement_only_orbits=" << rows.replacement_only.size()
              << std::endl;
    Basis cycle(columns.count);
    for (const auto& state : rows.good) cycle.insert(columns.row(state));
    std::cout << "cycle_rank_mod2=" << cycle.rank << std::endl;
    std::vector<unsigned> outside(n / 2 + 1);
    std::vector<unsigned> union_extra(n / 2 + 1);
    std::vector<Basis> extra;
    for (int d = 0; d <= n / 2; ++d) extra.emplace_back(columns.count);
    for (const auto& [state, support] : rows.replacement_only) {
        for (int d = 1; d <= n / 2; ++d) union_extra[d] += (support >> d) & 1u;
        Row residual = cycle.remainder(columns.row(state));
        if (std::ranges::all_of(residual, [](Word word) { return !word; })) continue;
        for (int d = 1; d <= n / 2; ++d) {
            if ((support >> d) & 1u) {
                ++outside[d];
                extra[d].insert(residual);
            }
        }
    }
    for (int d = 1; d <= n / 2; ++d) {
        std::cout << "distance=" << d << " replacement_orbits=" << rows.covered_by_distance[d]
                  << " union_orbits=" << rows.good.size() + union_extra[d]
                  << " rows_outside_cycle_span_mod2=" << outside[d]
                  << " union_rank_mod2=" << cycle.rank + extra[d].rank << '\n';
    }
    std::cout << "wall_s=" << std::chrono::duration<double>(Clock::now() - start).count()
              << '\n';
}
#endif
