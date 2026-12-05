// Independent replay of Stage 7 proof trees. Only the proof records are shared
// with the search: terminal partitions, cycle cuts and flow tests are rebuilt.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int n = 12;
constexpr int max_width = 54;
using U = std::uint64_t;
using Values = std::array<int, 9>;
using Row = std::array<U, max_width>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

int power(int base, int exp) {
    int value = 1;
    while (exp--) value *= base;
    return value;
}

int rank_bound(int terminals) {
    int sum = 0;
    std::array<int, 5> permutation{0, 1, 2, 3, 4};
    do {
        int trace = -1;
        for (int i = 0; i < 5; ++i) trace += permutation[i] == i;
        sum += power(trace, terminals);
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    require(sum % 120 == 0, "nonintegral character average");
    return sum / 120;
}

struct Span {
    std::vector<U> pivots;
    int width;
    int rank = 0;
    explicit Span(int words) : pivots(64 * words * words), width(words) {}

    void insert(Row row) {
        for (int limb = width - 1; limb >= 0; --limb) {
            while (row[limb]) {
                int pos = 64 * limb + std::bit_width(row[limb]) - 1;
                auto pivot = pivots.begin() + pos * width;
                if (!pivot[limb]) {
                    std::copy_n(row.begin(), width, pivot);
                    ++rank;
                    return;
                }
                for (int j = 0; j <= limb; ++j) row[j] ^= pivot[j];
            }
        }
    }

    bool has_pivot(int column) const {
        return pivots[column * width + column / 64] != 0;
    }
};

struct End {
    int terminals;
    int rank;
    int width;
    std::vector<Values> values;
    std::vector<Row> rows;

    End(int spokes, int shared) : terminals(spokes + 2), rank(rank_bound(terminals)) {
        for (int id = 0; id < power(4, spokes); ++id) {
            Values state{};
            int sum = shared;
            state[spokes] = shared;
            for (int j = 0; j < spokes; ++j) {
                state[j] = 1 + ((id >> (2 * (spokes - 1 - j))) & 3);
                sum += state[j];
            }
            state[spokes + 1] = (5 - sum % 5) % 5;
            if (state[spokes + 1] != 0) values.push_back(state);
        }

        std::vector<std::vector<unsigned>> columns;
        std::array<unsigned, 9> blocks{};
        auto enumerate = [&](auto&& recurse, int i, int used) -> void {
            if (i == terminals) {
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
        enumerate(enumerate, 0, 0);
        width = (columns.size() + 63) / 64;
        require(width <= max_width, "column limit");
        Span whole(width);
        for (const auto& state : values) {
            std::array<int, 512> sums{};
            for (unsigned b = 1; b < (1u << terminals); ++b) {
                int bit = std::bit_width(b) - 1;
                sums[b] = sums[b ^ (1u << bit)] + state[bit];
            }
            Row row{};
            for (std::size_t k = 0; k < columns.size(); ++k)
                if (std::ranges::all_of(columns[k], [&](unsigned b) { return sums[b] % 5 == 0; }))
                    row[k / 64] |= U{1} << (k % 64);
            whole.insert(row);
            rows.push_back(row);
        }
        require(whole.rank == rank, "constructed rank does not match character average");
        std::vector<int> retained;
        for (int col = 0; col < 64 * width; ++col)
            if (whole.has_pivot(col)) retained.push_back(col);
        require(int(retained.size()) == rank, "pivot count mismatch");
        for (Row& row : rows) {
            Row small{};
            for (int i = 0; i < rank; ++i)
                if ((row[retained[i] / 64] >> (retained[i] % 64)) & 1)
                    small[i / 64] |= U{1} << (i % 64);
            row = small;
        }
        width = (rank + 63) / 64;
    }

    bool satisfies(int index, const std::vector<unsigned>& partition,
                   const std::vector<unsigned>& splits) const {
        auto sum = [&](unsigned block) {
            int value = 0;
            for (int i = 0; i < terminals; ++i)
                if ((block >> i) & 1) value += values[index][i];
            return value % 5;
        };
        return std::ranges::all_of(partition, [&](unsigned block) { return sum(block) == 0; })
            && std::ranges::all_of(splits, [&](unsigned block) { return sum(block) != 0; });
    }
};

bool allowed(const std::string& word) {
    constexpr unsigned cycle = (1u << n) - 1;
    unsigned spokes[2]{};
    for (int i = 0; i < n; ++i) {
        if (word[i] != '2') spokes[word[i] - '0'] |= 1u << i;
    }
    for (unsigned s = 0; s <= cycle; ++s) {
        unsigned shift = ((s << 1) | (s >> (n - 1))) & cycle;
        int cost = 2 + std::popcount(s ^ shift) + std::popcount(s & spokes[1])
                     + std::popcount(~s & spokes[0]);
        if (cost < 6) return false;
    }
    return true;
}

std::map<std::string, int> cases(int spokes) {
    // Fix the sole middle spoke at the seam. Each admissible seam word
    // represents twelve labelled words by rotation, even in a reflection orbit.
    std::string seam = std::string(spokes, '0') + std::string(11 - spokes, '1') + '2';
    std::map<std::string, int> expected;
    do {
        if (!allowed(seam)) continue;
        std::string rotated = seam;
        std::string canonical = seam;
        for (int reverse = 0; reverse < 2; ++reverse) {
            for (int start = 0; start < n; ++start) {
                canonical = std::min(canonical, rotated);
                std::rotate(rotated.begin(), rotated.begin() + 1, rotated.end());
            }
            std::reverse(rotated.begin(), rotated.end());
        }
        expected[canonical] += n;
    } while (std::next_permutation(seam.begin(), seam.end() - 1));
    return expected;
}

using Relation = std::array<std::vector<std::vector<int>>, 2>;

Relation make_relation(const std::string& word, const End& left, const End& right, bool empty) {
    Relation neighbors;
    neighbors[0].resize(left.values.size());
    neighbors[1].resize(right.values.size());
    if (empty) return neighbors;
    std::array<int, n> position;
    std::array<int, 2> next{};
    for (int k = 0; k < n; ++k)
        if (word[k] != '2') position[k] = next[word[k] - '0']++;
    require(next[0] == left.terminals - 2 && next[1] == right.terminals - 2,
            "wrong terminal count");
    for (std::size_t i = 0; i < left.values.size(); ++i)
        for (std::size_t j = 0; j < right.values.size(); ++j) {
            const Values& a = left.values[i];
            const Values& b = right.values[j];
            int middle = (a[left.terminals - 1] + b[right.terminals - 1]) % 5;
            if (middle == 0) continue;
            unsigned initial = 0b11110;
            int prefix = 0;
            for (int k = 0; k < n && initial; ++k) {
                int arrival = word[k] == '2' ? middle
                              : word[k] == '0' ? a[position[k]] : b[position[k]];
                prefix = (prefix + arrival) % 5;
                initial &= ~(1u << ((5 - prefix) % 5));
            }
            if (initial) {
                neighbors[0][i].push_back(int(j));
                neighbors[1][j].push_back(int(i));
            }
        }
    return neighbors;
}

struct Knowledge {
    std::array<Span, 2> zeros;
    std::array<std::vector<bool>, 2> absent;

    Knowledge(const End& left, const End& right)
        : zeros{Span(left.width), Span(right.width)},
          absent{std::vector<bool>(left.rows.size()), std::vector<bool>(right.rows.size())} {}

    void force_zero(int side, int index, const End& end) {
        if (!absent[side][index]) {
            absent[side][index] = true;
            if (zeros[side].rank < end.rank) zeros[side].insert(end.rows[index]);
        }
    }
};

struct Stats {
    std::uint64_t rank_steps = 0;
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;
};

void replay(std::istream& in, const std::array<const End*, 2>& ends, const Relation& neighbors,
            Knowledge state, Stats& stats, int depth = 0) {
    require(depth <= 1000, "proof too deep");
    ++stats.nodes;
    char op;
    int side;
    while (true) {
        require(bool(in >> op >> side) && (side == 0 || side == 1), "missing rule");
        if (op != 'F') break;
        int index;
        require(bool(in >> index) && index >= 0 && index < int(ends[side]->rows.size()),
                "invalid candidate");
        require(!state.absent[side][index], "redundant forced-zero rank step");
        int other = 1 - side;
        Span trial = state.zeros[other];
        for (int j : neighbors[side][index]) {
            if (trial.rank == ends[other]->rank) break;
            if (!state.absent[other][j]) trial.insert(ends[other]->rows[j]);
        }
        require(trial.rank == ends[other]->rank, "conditional zeros do not span");
        state.force_zero(side, index, *ends[side]);
        ++stats.rank_steps;
    }
    if (op == 'R') {
        require(state.zeros[side].rank == ends[side]->rank, "forced zeros do not span");
        ++stats.leaves;
        return;
    }
    require(op == 'C' || op == 'T', "unknown opcode");
    int count;
    require(bool(in >> count) && count >= 1 && count <= 4, "bad closure count");
    std::vector<unsigned> blocks(count);
    unsigned used = 0;
    unsigned all = (1u << ends[side]->terminals) - 1;
    for (unsigned& block : blocks) {
        require(bool(in >> block) && !(block & ~all) && !(block & used)
                && std::popcount(block) >= 2 && std::popcount(block) <= (op == 'C' ? 3 : 4),
                "bad closure block");
        used |= block;
    }
    require(used == all, "incomplete closure partition");
    std::vector<unsigned> splits;
    if (op == 'T') {
        int split_count;
        unsigned split;
        require(side == 0 && ends[side]->terminals == 6 && count == 2,
                "quartet closure only applies to the six-terminal end");
        require(bool(in >> split_count >> split) && split_count == 1
                && std::popcount(split) == 2 && std::ranges::any_of(blocks, [&](unsigned block) {
                    return std::popcount(block) == 4 && (split & block) == split;
                }), "invalid quartet split");
        splits.push_back(split);
    }
    bool child = false;
    for (int i = 0; i < int(ends[side]->rows.size()); ++i) {
        if (state.absent[side][i] || !ends[side]->satisfies(i, blocks, splits)) continue;
        child = true;
        Knowledge next = state;
        for (int j : neighbors[side][i]) next.force_zero(1 - side, j, *ends[1 - side]);
        replay(in, ends, neighbors, std::move(next), stats, depth + 1);
    }
    if (!child) ++stats.leaves;
}
}  // namespace

int main(int argc, char** argv) try {
    require(argc >= 2 && argc <= 4, "usage: stage7_replay <4|5> [--partial] [--empty]");
    int spokes = std::stoi(argv[1]);
    require(spokes == 4 || spokes == 5, "invalid split");
    bool partial = false, empty = false;
    for (int i = 2; i < argc; ++i) {
        const std::string flag = argv[i];
        if (flag == "--partial") partial = true;
        else if (flag == "--empty") empty = true;
        else require(false, "unknown flag");
    }

    const End left(spokes, 1), right(11 - spokes, 4);
    auto expected = cases(spokes);
    int labelled = 0;
    for (const auto& [word, weight] : expected) labelled += weight;
    require(expected.size() == (spokes == 4 ? 125u : 191u)
            && labelled == (spokes == 4 ? 2904 : 4488), "cut coverage mismatch");
    std::cout << "independent coverage: " << expected.size() << " classes, " << labelled
              << " labelled orders; ranks " << left.rank << ',' << right.rank << '\n';
    std::string token;
    int checked = 0, checked_labelled = 0;
    Stats stats;
    bool ended = true;
    while (std::cin >> token) {
        if (token == "stage7-v1") {
            require(ended, "missing end of certificate shard");
            ended = false;
        } else if (token == "end") {
            require(!ended, "unexpected end of certificate shard");
            ended = true;
        } else {
            require(!ended && token == "case", "bad certificate token");
            std::string word;
            int weight;
            require(bool(std::cin >> word >> weight), "missing case header");
            auto it = expected.find(word);
            require(it != expected.end() && it->second == weight, "bad or repeated order");
            expected.erase(it);
            auto neighbors = make_relation(word, left, right, empty);
            replay(std::cin, {&left, &right}, neighbors, Knowledge(left, right), stats);
            ++checked;
            checked_labelled += weight;
            std::cout << word << " PASS\n";
        }
    }
    require(ended && checked > 0 && (partial || expected.empty()), "certificate coverage incomplete");
    std::cout << "PASS: " << checked << " classes, " << checked_labelled << " labelled, "
              << stats.nodes << " nodes, " << stats.leaves << " leaves, " << stats.rank_steps
              << " conditional rank exclusions\n";
} catch (const std::exception& e) {
    std::cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
