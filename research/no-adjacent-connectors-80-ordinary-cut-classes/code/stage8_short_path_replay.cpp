// Adapted from the Tomás Correia project Stage 7 independent proof-tree replay.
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

    explicit End(int spokes) : terminals(spokes), rank(rank_bound(terminals)) {
        for (int id = 0; id < power(4, spokes - 1); ++id) {
            Values state{};
            state[0] = 1;
            int sum = 1;
            for (int j = 1; j < spokes; ++j) {
                state[j] = 1 + ((id >> (2 * (spokes - 1 - j))) & 3);
                sum += state[j];
            }
            if (sum % 5 == 0) values.push_back(state);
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
        spokes[word[i] - '0'] |= 1u << i;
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
    std::map<std::string, int> expected;
    for (unsigned mask = 0; mask < (1u << n); ++mask) {
        if (std::popcount(mask) != spokes) continue;
        std::string word(n, '1');
        for (int i = 0; i < n; ++i)
            if ((mask >> i) & 1) word[i] = '0';
        if (!allowed(word)) continue;
        std::string canonical = word;
        for (int exchange = 0; exchange <= (spokes == n/2); ++exchange) {
            std::string reversed(word.rbegin(), word.rend());
            for (const std::string& base : {word, reversed}) {
                const std::string doubled = base + base;
                for (int offset = 0; offset < n; ++offset)
                    canonical = std::min(canonical, doubled.substr(offset, n));
            }
            for (char& ch : word) ch = ch == '0' ? '1' : '0';
        }
        ++expected[canonical];
    }
    return expected;
}

using Relation = std::array<std::vector<std::vector<int>>, 2>;

Relation make_relation(const std::string& word, const End& left, const End& right,
                       int required, bool empty) {
    Relation neighbors;
    neighbors[0].resize(left.values.size());
    neighbors[1].resize(right.values.size());
    if (empty) return neighbors;
    std::array<int, n> position;
    std::array<int, 2> next{};
    for (int k = 0; k < n; ++k)
        position[k] = next[word[k] - '0']++;
    require(next[0] == left.terminals && next[1] == right.terminals, "wrong terminal count");
    for (std::size_t i = 0; i < left.values.size(); ++i)
        for (std::size_t j = 0; j < right.values.size(); ++j) {
            const Values& a = left.values[i];
            const Values& b = right.values[j];
            int good_scales = 0;
            for (int t = 1; t < 5; ++t) {
                bool extends = false;
                for (int seed = 1; seed < 5 && !extends; ++seed) {
                    int edge = seed;
                    for (int k = 0; k < n && edge; ++k) {
                        int arrival = word[k] == '0' ? a[position[k]] : t * b[position[k]];
                        edge = (edge + arrival) % 5;
                    }
                    extends = edge != 0;
                    require(!extends || edge == seed, "invalid boundary balance");
                }
                good_scales += extends;
            }
            if (good_scales >= required) {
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
                && std::popcount(block) >= 2 && std::popcount(block) <= (op == 'C' ? 3 : 8),
                "bad closure block");
        used |= block;
    }
    require(used == all, "incomplete closure partition");
    std::vector<unsigned> splits;
    if (op == 'T') {
        int split_count;
        require(bool(in >> split_count) && split_count >= 1 && split_count <= 5,
                "invalid split count");
        for (int i = 0; i < split_count; ++i) {
            unsigned split;
            require(bool(in >> split) && std::popcount(split) >= 2 &&
                       std::ranges::any_of(blocks, [&](unsigned block) {
                           return (split & block) == split && !(split & (block & -block))
                                  && std::popcount(block ^ split) >= 2;
                       }), "invalid internal tree split");
            for (unsigned old : splits) {
                unsigned intersection = split & old;
                require(split != old && (!intersection || intersection == split || intersection == old),
                        "incompatible internal tree splits");
            }
            splits.push_back(split);
        }
        for (unsigned block : blocks) {
            int required = std::max(0, std::popcount(block) - 3);
            int found = std::ranges::count_if(splits, [&](unsigned split) {
                return (split & block) == split;
            });
            require(found == required, "incomplete internal tree splits");
        }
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
    require(argc == 1 || (argc == 2 && std::string(argv[1]) == "--empty"), "usage: stage8_short_path_replay [--empty]");
    bool empty = argc == 2;
    std::string token;
    int spokes, scales;
    require(bool(std::cin >> token >> spokes >> scales) && token == "stage8-short-path-v1"
            && spokes >= 4 && spokes <= 6 && scales >= 2 && scales <= 4,
            "invalid certificate header");

    const End left(spokes), right(12 - spokes);
    auto expected = cases(spokes);
    int labelled = 0;
    for (const auto& [word, weight] : expected) labelled += weight;
    constexpr int expected_classes[]{23, 33, 31};
    constexpr int expected_labelled[]{387, 684, 816};
    require(expected.size() == unsigned(expected_classes[spokes - 4])
                && labelled == expected_labelled[spokes - 4], "cut coverage mismatch");
    std::cout << "independent coverage: " << expected.size() << " classes, " << labelled
              << " labelled orders; ranks " << left.rank << ',' << right.rank << '\n';
    int checked = 0, checked_labelled = 0;
    Stats stats;
    while (std::cin >> token && token != "end") {
        require(token == "case", "bad certificate token");
        std::string word;
        int weight;
        require(bool(std::cin >> word >> weight), "missing case header");
        auto it = expected.find(word);
        require(it != expected.end() && it->second == weight, "bad or repeated order");
        expected.erase(it);
        auto neighbors = make_relation(word, left, right, scales, empty);
        replay(std::cin, {&left, &right}, neighbors, Knowledge(left, right), stats);
        ++checked;
        checked_labelled += weight;
        std::cout << word << " PASS\n";
    }
    require(token == "end" && checked > 0 && !(std::cin >> token), "incomplete certificate");
    for (const auto& [word, weight] : expected)
        std::cout << word << " UNRESOLVED " << weight << '\n';
    std::cout << "PASS: " << checked << " classes, " << checked_labelled << " labelled, "
              << stats.nodes << " nodes, " << stats.leaves << " leaves, " << stats.rank_steps
              << " conditional rank exclusions\n";
} catch (const std::exception& e) {
    std::cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
