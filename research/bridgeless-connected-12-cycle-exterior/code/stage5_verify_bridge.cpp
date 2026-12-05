// Standalone verifier for the finite bridge-exterior reductions. C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Residues = std::array<int, 8>;
using Incidence = std::array<std::uint64_t, 12>;
using Mask = std::vector<unsigned char>;
using Available = std::array<Mask, 2>;
constexpr unsigned all_cycle = (1u << 12) - 1;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

int mod5(int value) { return (value % 5 + 5) % 5; }

struct Basis {
    std::array<Incidence, 12 * 64> pivot{};
    int rank = 0;

    void insert(Incidence row) {
        for (int limb = int(row.size()) - 1; limb >= 0; --limb) {
            while (row[limb]) {
                int column = limb * 64 + int(std::bit_width(row[limb])) - 1;
                const auto& base = pivot[column];
                if (!base[limb]) {
                    pivot[column] = row;
                    ++rank;
                    return;
                }
                for (int j = 0; j <= limb; ++j) row[j] ^= base[j];
            }
        }
    }
};

struct Space {
    int m;
    int rank;
    std::vector<Residues> states;
    std::vector<Incidence> rows;

    Space(int terminals, int bridge): m(terminals) {
        // Rank upper bounds over Q furnished by the written character argument.
        rank = m == 6 ? 40 : m == 7 ? 147 : 568;
        int count = 1 << (2 * (m - 1));
        for (int encoded = 0; encoded < count; ++encoded) {
            Residues state{};
            int sum = bridge;
            for (int i = 0; i < m - 1; ++i) {
                state[i] = 1 + ((encoded >> (2 * (m - 2 - i))) & 3);
                sum += state[i];
            }
            state[m - 1] = bridge;
            if (sum % 5 == 0) states.push_back(state);
        }
        rows.resize(states.size());
        int columns = 0;
        std::array<unsigned, 8> blocks{};
        auto enumerate = [&](auto&& recurse, int i, int used) -> void {
            if (i == m) {
                for (int j = 0; j < used; ++j) if (std::has_single_bit(blocks[j])) return;
                require(columns < int(12 * 64), "too many columns");
                for (std::size_t k = 0; k < states.size(); ++k) {
                    bool balanced = true;
                    for (int j = 0; j < used; ++j) {
                        if (sum(states[k], blocks[j]) % 5 != 0) { balanced = false; break; }
                    }
                    if (balanced) rows[k][columns / 64] |= std::uint64_t(1) << (columns % 64);
                }
                ++columns;
                return;
            }
            for (int j = 0; j <= used; ++j) {
                blocks[j] ^= 1u << i;
                recurse(recurse, i + 1, std::max(used, j + 1));
                blocks[j] ^= 1u << i;
            }
        };
        enumerate(enumerate, 0, 0);
        require(columns == (m == 6 ? 41 : m == 7 ? 162 : 715), "partition count");
        Basis basis;
        for (const auto& row : rows) basis.insert(row);
        require(basis.rank == rank, "full modular rank");
    }

    static int sum(const Residues& state, unsigned block) {
        int total = 0;
        while (block) {
            total += state[std::countr_zero(block)];
            block &= block - 1;
        }
        return total;
    }

    bool spans(const Mask& available, const unsigned char* compatible = nullptr) const {
        Basis basis;
        for (std::size_t i = 0; i < rows.size(); ++i) {
            if (!available[i] || (compatible && compatible[i])) basis.insert(rows[i]);
            if (basis.rank == rank) return true;
        }
        return false;
    }
};

int kind(const std::string& word) {
    int a = int(std::count(word.begin(), word.end(), '0'));
    int u = int(std::count(word.begin(), word.end(), '2'));
    require(word.size() == 12 && word.find_first_not_of("012") == std::string::npos, "invalid label word");
    if (a == 5 && u == 0) return 0;
    if (a == 6 && u == 0) return 1;
    require(a == 5 && u == 1, "invalid topology");
    return 2;
}

bool admissible(const std::string& word, const std::vector<int>& ring_cuts) {
    unsigned a = 0, b = 0;
    for (unsigned i = 0; i < 12; ++i) {
        if (word[i] == '0') a |= 1u << i;
        if (word[i] == '1') b |= 1u << i;
    }
    for (unsigned side = 0; side <= all_cycle; ++side) {
        if (ring_cuts[side] >= 5) continue;
        int cost = 1 + ring_cuts[side] + std::popcount(a & ~side) + std::popcount(b & side);
        // The middle vertex, when present, may join the side of its cycle neighbor.
        if (cost < 6) return false;
    }
    return true;
}

std::string representative(std::string word, int type) {
    std::string best = word;
    for (int flip = 0; flip < (type == 1 ? 2 : 1); ++flip) {
        for (int reverse = 0; reverse < 2; ++reverse) {
            for (int j = 0; j < 12; ++j) {
                if (word < best) best = word;
                std::rotate(word.begin(), word.begin() + 1, word.end());
            }
            std::reverse(word.begin(), word.end());
        }
        if (type == 1) for (char& c : word) c = c == '0' ? '1' : '0';
    }
    return best;
}

std::map<std::string, int> all_orders() {
    std::vector<int> ring_cuts(1 << 12);
    for (unsigned side = 0; side <= all_cycle; ++side) {
        unsigned shifted = ((side << 1) | (side >> 11)) & all_cycle;
        ring_cuts[side] = std::popcount(side ^ shifted);
    }
    std::map<std::string, int> counts;
    for (std::string word : {"000001111111", "000000111111", "000001111112"}) {
        const int type = kind(word);
        do {
            if (admissible(word, ring_cuts)) ++counts[representative(word, type)];
        } while (std::next_permutation(word.begin(), word.end()));
    }
    return counts;
}

struct Case {
    std::array<const Space*, 2> side;
    std::array<std::vector<unsigned char>, 2> agreements;
    std::size_t exclusions = 0;
    std::size_t nodes = 0;

    Case(const std::string& word, const Space& left, const Space& right): side{&left, &right} {
        const std::size_t na = left.states.size(), nb = right.states.size();
        for (auto& table : agreements) table.resize(na * nb);
        std::array<int, 12> slots;
        int next_a = 0, next_b = 0;
        const bool middle = word.find('2') != std::string::npos;
        for (int i = 0; i < 12; ++i) {
            slots[i] = word[i] == '0' ? next_a++ : word[i] == '1' ? next_b++ : -1;
        }
        for (std::size_t a = 0; a < na; ++a) {
            for (std::size_t b = 0; b < nb; ++b) {
                for (int t = middle ? 2 : 1; t <= (middle ? 4 : 1); ++t) {
                    unsigned valid_starts = 30; // actual starting residues 1, 2, 3, 4
                    int delta = 0;
                    for (int i = 0; i < 12 && valid_starts; ++i) {
                        if (word[i] == '0') delta += left.states[a][slots[i]];
                        if (word[i] == '1') delta += t * right.states[b][slots[i]];
                        if (word[i] == '2') delta += 1 - t;
                        valid_starts &= ~(1u << mod5(-delta));
                    }
                    if (valid_starts) {
                        agreements[0][a * nb + b] = 1;
                        agreements[1][b * na + a] = 1;
                        break;
                    }
                }
            }
        }
    }

    const unsigned char* compatible(int s, std::size_t index) const {
        return agreements[s].data() + index * side[1 - s]->states.size();
    }

    void prove(std::istream& input, Available available, unsigned depth = 0) {
        require(depth < 100, "certificate recursion limit");
        ++nodes;
        std::size_t count;
        require(bool(input >> count) && count <= available[0].size() + available[1].size(), "exclusion count");
        for (std::size_t i = 0; i < count; ++i) {
            int s; std::size_t index;
            require(bool(input >> s >> index) && (s == 0 || s == 1), "exclusion record");
            require(index < available[s].size() && available[s][index], "invalid excluded state");
            require(side[1 - s]->spans(available[1 - s], compatible(s, index)), "exclusion has insufficient rank");
            available[s][index] = 0;
            ++exclusions;
        }
        char rule; int s;
        require(bool(input >> rule >> s) && (s == 0 || s == 1), "closing rule");
        if (rule == 'R') {
            require(side[s]->spans(available[s]), "terminal rank too small");
            return;
        }
        require(rule == 'C', "unknown closing rule");
        int n;
        require(bool(input >> n) && n > 0 && n <= 4, "closure block count");
        std::vector<unsigned> blocks;
        unsigned used = 0;
        for (int j = 0; j < n; ++j) {
            unsigned block;
            require(bool(input >> block) && block < (1u << side[s]->m), "invalid closure block");
            require((std::popcount(block) == 2 || std::popcount(block) == 3) && !(block & used), "overlapping or invalid blocks");
            blocks.push_back(block);
            used |= block;
        }
        require(used == (1u << side[s]->m) - 1, "closure misses terminal");
        for (std::size_t i = 0; i < available[s].size(); ++i) {
            if (!available[s][i]) continue;
            const Residues& values = side[s]->states[i];
            if (std::any_of(blocks.begin(), blocks.end(), [&](unsigned b) { return Space::sum(values, b) % 5 != 0; })) continue;
            Available child = available;
            const auto* row = compatible(s, i);
            for (std::size_t j = 0; j < child[1 - s].size(); ++j) if (row[j]) child[1 - s][j] = 0;
            prove(input, std::move(child), depth + 1);
        }
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 2, "usage: stage5_verify_bridge CERTIFICATE");
        std::ifstream input(argv[1]);
        std::string header;
        require(bool(input >> header) && header == "stage5-v1", "certificate version");
        auto orders = all_orders();
        const Space a5(6, 1), a6(7, 1), b6(7, 4), b7(8, 4);
        std::array<int, 3> checked_cases{}, checked_labels{};
        std::size_t nodes = 0, exclusions = 0;
        std::string word;
        while (input >> word) {
            auto found = orders.find(word);
            require(found != orders.end(), "duplicate or inadmissible representative");
            const int type = kind(word);
            const int orbit = found->second;
            orders.erase(found);
            char mode;
            require(bool(input >> mode) && mode == 'P', "missing case proof");
            const Space& left = type == 1 ? a6 : a5;
            const Space& right = type == 0 ? b7 : b6;
            Case check(word, left, right);
            check.prove(input, {Mask(left.rows.size(), 1), Mask(right.rows.size(), 1)});
            ++checked_cases[type]; checked_labels[type] += orbit;
            nodes += check.nodes;
            exclusions += check.exclusions;
        }
        require(input.eof() && orders.empty(), "incomplete case coverage");
        for (int type = 0; type < 3; ++type) {
            std::cout << "type=" << type << " proved_orbits=" << checked_cases[type] << " proved_labels=" << checked_labels[type] << '\n';
        }
        std::cout << "verified nodes=" << nodes << " rank_exclusions=" << exclusions << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAIL: " << e.what() << '\n';
        return 1;
    }
}
