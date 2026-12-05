// Independent spot replay of Stage 7 certificates. Input is a sequence of case
// headers followed by their proof trees, extracted by redteam7_orders.py.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
using Limb = std::uint64_t;
using Row = std::array<Limb, 54>;
using Partition = std::vector<Mask>;

void check(bool good, const char* message) {
    if (!good) throw std::runtime_error(message);
}

std::vector<Partition> partitions(Mask free) {
    if (free == 0) return {Partition{}};
    std::vector<Partition> result;
    const Mask first = free & -free;
    const Mask rest = free ^ first;
    for (Mask extra = rest; extra; extra = (extra - 1) & rest) {
        auto tails = partitions(rest ^ extra);
        for (auto& tail : tails) {
            tail.push_back(first | extra);
            result.push_back(std::move(tail));
        }
    }
    return result;
}

struct Basis {
    int limbs;
    std::vector<Row> pivot;
    std::vector<int> history;

    explicit Basis(int width) : limbs((width + 63) / 64), pivot(limbs * 64) {}

    int rank() const { return static_cast<int>(history.size()); }

    void add(Row row) {
        for (int limb = 0; limb < limbs; ++limb) {
            while (row[limb]) {
                int p = 64 * limb + std::countr_zero(row[limb]);
                if (pivot[p][limb] == 0) {
                    pivot[p] = row;
                    history.push_back(p);
                    return;
                }
                for (int j = limb; j < limbs; ++j) row[j] ^= pivot[p][j];
            }
        }
    }

    void restore(int size) {
        while (rank() > size) {
            int p = history.back();
            pivot[p][p / 64] = 0;
            history.pop_back();
        }
    }
};

struct Boundary {
    std::array<int, 9> value{};
    std::array<unsigned char, 512> sum{};
};

struct End {
    int spokes;
    int dimension;
    std::vector<Boundary> boundary;
    std::vector<Row> rows;

    End(int n, int edge) : spokes(n) {
        int terminals = spokes + 2;
        int power4 = 1 << (2 * terminals);
        int power2 = 1 << terminals;
        // Sizes of the S5 conjugacy classes grouped by number of fixed points.
        dimension = (power4 + 10 * power2 + 20 + (terminals % 2 ? -44 : 44)) / 120;
        Mask size = 1u << terminals;
        auto columns = partitions(size - 1);
        check(columns.size() <= 54 * 64, "too many columns");
        Basis big(static_cast<int>(columns.size()));
        Boundary state;
        state.value[spokes] = edge;
        auto list = [&](auto&& recurse, int i, int total) -> void {
            if (i < spokes) {
                for (int value = 1; value <= 4; ++value) {
                    state.value[i] = value;
                    recurse(recurse, i + 1, total + value);
                }
                return;
            }
            state.value[spokes + 1] = (5 - total % 5) % 5;
            if (state.value[spokes + 1] == 0) return;
            for (Mask m = 1; m < size; ++m) {
                int first = std::countr_zero(m);
                state.sum[m] = (state.sum[m & (m - 1)] + state.value[first]) % 5;
            }
            Row row{};
            for (std::size_t p = 0; p < columns.size(); ++p) {
                bool balanced = true;
                for (Mask part : columns[p]) balanced &= state.sum[part] == 0;
                if (balanced) row[p / 64] |= Limb{1} << (p % 64);
            }
            big.add(row);
            rows.push_back(row);
            boundary.push_back(state);
        };
        list(list, 0, edge);
        check(big.rank() == dimension, "incidence rank differs from ceiling");
        for (Row& row : rows) {
            Row projected{};
            for (int i = 0; i < dimension; ++i) {
                int p = big.history[i];
                if ((row[p / 64] >> (p % 64)) & 1)
                    projected[i / 64] |= Limb{1} << (i % 64);
            }
            row = projected;
        }
    }
};

using Neighbors = std::array<std::vector<std::vector<int>>, 2>;

Neighbors compatibility(const std::string& word, const End& a, const End& b, bool empty) {
    Neighbors neighbors{std::vector<std::vector<int>>(a.rows.size()),
                        std::vector<std::vector<int>>(b.rows.size())};
    std::array<int, 12> terminal{};
    int left = 0, right = 0;
    for (int i = 0; i < 12; ++i) {
        if (word[i] == '0') terminal[i] = left++;
        if (word[i] == '1') terminal[i] = right++;
    }
    check(left == a.spokes && right == b.spokes, "wrong split");
    if (empty) return neighbors;
    for (std::size_t i = 0; i < a.rows.size(); ++i) {
        const auto& x = a.boundary[i].value;
        for (std::size_t j = 0; j < b.rows.size(); ++j) {
            const auto& y = b.boundary[j].value;
            int middle = (x[a.spokes + 1] + y[b.spokes + 1]) % 5;
            if (middle == 0) continue;
            std::array<int, 12> incoming{};
            for (int k = 0; k < 12; ++k) {
                if (word[k] == '0') incoming[k] = x[terminal[k]];
                else if (word[k] == '1') incoming[k] = y[terminal[k]];
                else incoming[k] = middle;
            }
            for (int seed = 1; seed <= 4; ++seed) {
                int flow = seed;
                for (int value : incoming) {
                    flow = (flow + value) % 5;
                    if (flow == 0) break;
                }
                if (flow == seed) {
                    neighbors[0][i].push_back(static_cast<int>(j));
                    neighbors[1][j].push_back(static_cast<int>(i));
                    break;
                }
            }
        }
    }
    return neighbors;
}

struct Side {
    const End& end;
    Basis basis;
    std::vector<bool> absent;
    std::vector<int> forced;

    explicit Side(const End& graph) : end(graph), basis(graph.dimension), absent(graph.rows.size()) {}

    void exclude(int index) {
        if (absent[index]) return;
        absent[index] = true;
        forced.push_back(index);
        if (basis.rank() < end.dimension) basis.add(end.rows[index]);
    }

    void restore(std::size_t size, int rank) {
        basis.restore(rank);
        while (forced.size() > size) {
            absent[forced.back()] = false;
            forced.pop_back();
        }
    }

    bool spans_with(const std::vector<int>& indices) {
        int saved = basis.rank();
        for (int index : indices) {
            if (basis.rank() == end.dimension) break;
            if (!absent[index]) basis.add(end.rows[index]);
        }
        bool full = basis.rank() == end.dimension;
        basis.restore(saved);
        return full;
    }
};

struct Replay {
    const Neighbors& neighbors;
    std::array<Side, 2> side;
    int nodes = 0, exclusions = 0, quartets = 0;

    void subtree() {
        ++nodes;
        auto mark = std::array{side[0].forced.size(), side[1].forced.size()};
        auto rank = std::array{side[0].basis.rank(), side[1].basis.rank()};
        char rule;
        int s;
        while (true) {
            check(bool(std::cin >> rule >> s) && (s == 0 || s == 1), "expected a rule");
            if (rule != 'F') break;
            int id;
            check(bool(std::cin >> id) && id >= 0 && id < static_cast<int>(side[s].absent.size())
                  && !side[s].absent[id], "invalid candidate");
            check(side[1 - s].spans_with(neighbors[s][id]), "conditional rows do not span");
            side[s].exclude(id);
            ++exclusions;
        }
        if (rule == 'R') {
            check(side[s].basis.rank() == side[s].end.dimension, "zero rows do not span");
        } else {
            branch(rule, s);
        }
        for (int k = 0; k < 2; ++k) side[k].restore(mark[k], rank[k]);
    }

    void branch(char rule, int s) {
        check(rule == 'T' || rule == 'C', "unknown rule");
        auto& current = side[s];
        auto& opposite = side[1 - s];
        Mask full = (1u << (current.end.spokes + 2)) - 1;
        Mask covered = 0, four = 0;
        int count;
        check(bool(std::cin >> count) && count >= 1 && count <= 4, "bad component count");
        Partition parts;
        for (int k = 0; k < count; ++k) {
            Mask mask;
            check(bool(std::cin >> mask) && (mask & ~full) == 0 && (mask & covered) == 0,
                  "invalid terminal mask");
            int size = std::popcount(mask);
            check(size >= 2 && size <= (rule == 'T' ? 4 : 3), "bad component size");
            if (size == 4) four = mask;
            covered |= mask;
            parts.push_back(mask);
        }
        check(covered == full, "incomplete closure");
        Mask split = 0;
        if (rule == 'T') {
            int splits;
            check(s == 0 && full == 63 && count == 2 && four != 0, "bad quartet closure");
            check(bool(std::cin >> splits >> split) && splits == 1 && std::popcount(split) == 2
                  && (split & four) == split, "bad quartet bipartition");
            ++quartets;
        }
        for (std::size_t i = 0; i < current.absent.size(); ++i) {
            if (current.absent[i]) continue;
            const auto& sums = current.end.boundary[i].sum;
            bool matches = true;
            for (Mask part : parts) matches &= sums[part] == 0;
            if (!matches || (split && sums[split] == 0)) continue;
            auto size = opposite.forced.size();
            int rank = opposite.basis.rank();
            for (int j : neighbors[s][i]) opposite.exclude(j);
            subtree();
            opposite.restore(size, rank);
        }
    }
};
}  // namespace

int main(int argc, char** argv) try {
    check(argc == 2 || argc == 3, "usage: redteam7_check 4|5 [--empty]");
    int spokes = std::stoi(argv[1]);
    check(spokes == 4 || spokes == 5, "invalid spoke split");
    bool empty = argc == 3;
    check(!empty || std::string(argv[2]) == "--empty", "unknown flag");
    End a(spokes, 1), b(11 - spokes, 4);
    std::cout << "Ranks " << a.dimension << ',' << b.dimension << '\n';
    std::string header, word;
    int weight;
    int cases = 0;
    while (std::cin >> header) {
        check(header == "case" && bool(std::cin >> word >> weight) && word.size() == 12
              && word.find_first_not_of("012") == std::string::npos
              && word.find('2') == word.rfind('2') && word.find('2') != std::string::npos,
              "invalid case header");
        auto graph = compatibility(word, a, b, empty);
        Replay replay{graph, {Side(a), Side(b)}};
        replay.subtree();
        ++cases;
        std::cout << word << " PASS " << replay.nodes << " nodes, " << replay.exclusions
                  << " exclusions, " << replay.quartets << " quartet nodes\n";
    }
    check(cases != 0, "missing case");
} catch (const std::exception& error) {
    std::cerr << "REJECT: " << error.what() << '\n';
    return 1;
}
