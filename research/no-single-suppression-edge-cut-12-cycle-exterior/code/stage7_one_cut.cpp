// Stage 7 paired and tripled closures for a two-edge cut with one suppression edge.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int cycle_size = 12;
using Boundary = std::array<int, 9>;
using Indices = std::vector<int>;
using Word = std::array<int, cycle_size>;
using Mask = std::vector<std::uint64_t>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

struct Network {
    std::vector<Boundary> boundaries;
    std::vector<Indices> closures;
    int spokes;

    Network(int spoke_count, int gauge) : spokes(spoke_count) {
        Boundary boundary{};
        boundary[spokes] = gauge;
        auto enumerate = [&](auto&& recurse, int i, int sum) -> void {
            if (i == spokes) {
                boundary[spokes + 1] = (5 - sum % 5) % 5;
                if (boundary[spokes + 1]) boundaries.push_back(boundary);
                return;
            }
            for (int value = 1; value <= 4; ++value) {
                boundary[i] = value;
                recurse(recurse, i + 1, sum + value);
            }
        };
        enumerate(enumerate, 0, gauge);

        std::vector<unsigned> blocks;
        auto partition = [&](auto&& recurse, unsigned unused) -> void {
            if (unused == 0) {
                Indices support;
                for (std::size_t i = 0; i < boundaries.size(); ++i) {
                    const auto& row = boundaries[i];
                    bool valid = true;
                    for (unsigned block : blocks) {
                        int sum = 0;
                        for (; block; block &= block - 1) sum += row[std::countr_zero(block)];
                        if (sum % 5 != 0) {
                            valid = false;
                            break;
                        }
                    }
                    if (valid) support.push_back(int(i));
                }
                require(!support.empty(), "empty closure");
                closures.push_back(std::move(support));
                return;
            }
            unsigned first = unused & -unused;
            unsigned rest = unused ^ first;
            for (unsigned b = rest; b; b = (b - 1) & rest) {
                if (std::popcount(b) > 2) continue;
                blocks.push_back(first | b);
                recurse(recurse, rest ^ b);
                blocks.pop_back();
            }
        };
        partition(partition, (1u << (spokes + 2)) - 1);
    }
};

std::string key(const Word& word) {
    std::string best(cycle_size, '9');
    for (int direction : {-1, 1})
        for (int start = 0; start < cycle_size; ++start) {
            std::string transformed;
            for (int j = 0; j < cycle_size; ++j)
                transformed.push_back(char('0' + word[(cycle_size + start + direction * j) % cycle_size]));
            best = std::min(best, transformed);
        }
    return best;
}

std::map<std::string, int> orders(int spokes, int& labelled) {
    Word word{};
    std::fill(word.begin() + spokes, word.end() - 1, 1);
    word.back() = 2;
    std::map<std::string, int> result;
    do {
        ++labelled;
        bool admissible = true;
        // A proper cyclic interval is the only type of part with two cycle crossings.
        // Zero crossings already cost at least four spokes; four or more suffice alone.
        for (int start = 0; start < cycle_size; ++start) {
            int cost = spokes;
            for (int len = 1; len < cycle_size; ++len) {
                int label = word[(start + len - 1) % cycle_size];
                cost += (label == 1) - (label == 0);
                if (cost < 2) admissible = false;
            }
        }
        if (admissible) ++result[key(word)];
    } while (std::next_permutation(word.begin(), word.end()));
    return result;
}

std::vector<Word> prefixes(const std::string& word, const Network& end, char label) {
    std::vector<Word> result;
    result.reserve(end.boundaries.size());
    for (const auto& boundary : end.boundaries) {
        int position = 0;
        int value = 0;
        Word prefix;
        for (int i = 0; i < cycle_size; ++i) {
            if (word[i] == label) value += boundary[position++];
            if (word[i] == '2') value += boundary[end.spokes + 1];
            prefix[i] = value % 5;
        }
        require(position == end.spokes && (value + boundary[end.spokes]) % 5 == 0,
                "invalid end prefix");
        result.push_back(prefix);
    }
    return result;
}

bool present(const Mask& mask, int index) {
    return (mask[index / 64] >> (index % 64)) & 1;
}

struct Search {
    const std::array<const Network*, 2> ends;
    std::array<std::vector<Mask>, 2> neighbors;
    std::uint64_t nodes = 0;
    std::uint64_t limit;
    std::array<Indices, 2> witness;

    Search(const std::string& word, const Network& a, const Network& b, std::uint64_t node_limit)
        : ends{&a, &b}, limit(node_limit) {
        for (int s : {0, 1})
            neighbors[s].assign(ends[s]->boundaries.size(),
                                Mask((ends[1 - s]->boundaries.size() + 63) / 64));
        const auto left = prefixes(word, a, '0');
        const auto right = prefixes(word, b, '1');
        for (std::size_t i = 0; i < left.size(); ++i)
            for (std::size_t j = 0; j < right.size(); ++j) {
                if ((a.boundaries[i][a.spokes + 1] + b.boundaries[j][b.spokes + 1]) % 5 == 0)
                    continue;
                unsigned seen = 1;
                for (int k = 0; k < cycle_size - 1 && seen != 31; ++k)
                    seen |= 1u << ((left[i][k] + right[j][k]) % 5);
                if (seen == 31) continue;
                neighbors[0][i][j / 64] |= std::uint64_t{1} << (j % 64);
                neighbors[1][j][i / 64] |= std::uint64_t{1} << (i % 64);
            }
    }

    // status: 0 infeasible, 1 feasible, 2 budget exhausted.
    int solve(const std::array<Mask, 2>& alive, std::array<Indices, 2>& chosen,
              const std::array<Indices, 2>& remaining) {
        if (++nodes > limit) return 2;
        if (remaining[0].empty() && remaining[1].empty()) {
            witness = chosen;
            return 1;
        }
        int side = -1;
        Indices candidates;
        for (int s : {0, 1}) {
            for (int closure : remaining[s]) {
                Indices possible;
                for (int i : ends[s]->closures[closure]) {
                    if (present(alive[s], i)) possible.push_back(i);
                    if (side >= 0 && possible.size() >= candidates.size()) break;
                }
                if (possible.empty()) return 0;
                if (side < 0 || possible.size() < candidates.size()) {
                    side = s;
                    candidates = std::move(possible);
                }
            }
        }
        for (int i : candidates) {
            auto next = alive;
            for (std::size_t p = 0; p < next[1 - side].size(); ++p)
                next[1 - side][p] &= ~neighbors[side][i][p];
            auto pending = remaining;
            std::erase_if(pending[side], [&](int closure) {
                const auto& rows = ends[side]->closures[closure];
                return std::binary_search(rows.begin(), rows.end(), i);
            });
            chosen[side].push_back(i);
            int status = solve(next, chosen, pending);
            if (status != 0) return status;
            chosen[side].pop_back();
        }
        return 0;
    }

    int run() {
        std::array<Indices, 2> pending;
        std::array<Mask, 2> alive;
        for (int s : {0, 1}) {
            pending[s].resize(ends[s]->closures.size());
            std::iota(pending[s].begin(), pending[s].end(), 0);
            alive[s].assign(neighbors[1-s][0].size(), ~std::uint64_t{0});
        }
        std::array<Indices, 2> chosen;
        int status = solve(alive, chosen, pending);
        if (status == 1) {
            for (int s : {0, 1})
                for (const auto& rows : ends[s]->closures)
                    require(std::ranges::any_of(witness[s], [&](int i) {
                        return std::binary_search(rows.begin(), rows.end(), i);
                    }), "witness does not meet a closure");
            for (int i : witness[0])
                for (int j : witness[1])
                    require(!present(neighbors[0][i], j), "witness has a compatible pair");
        }
        return status;
    }
};
}

int main(int argc, char** argv) try {
    require(argc >= 2 && argc <= 4, "usage: stage7_one_cut <4|5> [node limit] [order]");
    int spokes = std::stoi(argv[1]);
    require(spokes == 4 || spokes == 5, "invalid split");
    auto limit = argc >= 3 ? std::stoull(argv[2]) : 1000;
    Network left(spokes, 1), right(11 - spokes, 4);
    int labelled = 0;
    auto classes = orders(spokes, labelled);
    std::cout << "orders=" << labelled << " classes=" << classes.size()
              << " boundaries=" << left.boundaries.size() << ',' << right.boundaries.size()
              << " closures=" << left.closures.size() << ',' << right.closures.size() << std::endl;
    std::array<int, 3> status_counts{}, labels{};
    for (const auto& [word, weight] : classes) {
        if (argc == 4 && word != argv[3]) continue;
        Search search(word, left, right, limit);
        int status = search.run();
        ++status_counts[status];
        labels[status] += weight;
        std::cout << word << " labelled=" << weight << " status=" << status
                  << " nodes=" << search.nodes;
        if (status == 1 && argc == 4)
            for (const auto& rows : search.witness) {
                std::cout << " witness";
                for (int i : rows) std::cout << ' ' << i;
                std::cout << " /";
            }
        std::cout << std::endl;
    }
    for (int status : {0, 1, 2})
        std::cout << "status=" << status << " classes=" << status_counts[status]
                  << " labelled=" << labels[status] << '\n';
} catch (const std::exception& e) {
    std::cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
