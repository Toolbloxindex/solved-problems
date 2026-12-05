#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

using Mask = unsigned;
using Key = std::uint64_t;
using Grid = std::array<Mask, 5>;
using Totals = std::array<std::uint64_t, 4>;
using Permutations = std::vector<std::array<unsigned, 5>>;

void demand(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

unsigned parse(std::string_view word, int base) {
    unsigned result{};
    auto [end, error] = std::from_chars(word.data(), word.data() + word.size(), result, base);
    demand(error == std::errc{} && end == word.data() + word.size(), "invalid numeral");
    return result;
}

Key key(Grid flats) {
    std::sort(flats.begin(), flats.end());
    Key result = 0;
    for (Mask flat : flats) result = (result << 8) | flat;
    return result;
}

template <std::size_t N>
std::vector<std::array<unsigned, N>> all_permutations() {
    std::array<unsigned, N> current{};
    std::iota(current.begin(), current.end(), 0);
    std::vector<std::array<unsigned, N>> result;
    do { result.push_back(current); }
    while (std::next_permutation(current.begin(), current.end()));
    return result;
}

class Census {
    std::array<std::vector<std::array<Key, 56>>, 9> images;
    std::array<std::set<Key>, 9> seen;

public:
    void check(unsigned n, const std::vector<Mask>& bases) {
        std::vector<Mask> candidates;
        std::array<unsigned, 256> index{};
        for (Mask m = 0; m < (1u << n); ++m) {
            if (std::popcount(m) != 5) continue;
            index[m] = candidates.size();
            candidates.push_back(m);
        }
        auto& table = images[n];
        if (table.empty()) {
            std::vector<unsigned> p(n);
            std::iota(p.begin(), p.end(), 0);
            do {
                std::array<Key, 56> image{};
                for (Mask m : candidates) {
                    Mask renamed = 0;
                    for (unsigned i = 0; i < n; ++i)
                        if (m & (1u << i)) renamed |= 1u << p[i];
                    image[index[m]] = Key{1} << index[renamed];
                }
                table.push_back(image);
            } while (std::next_permutation(p.begin(), p.end()));
        }
        std::vector<unsigned> basis_indices;
        for (Mask b : bases) basis_indices.push_back(index[b]);
        Key canonical = UINT64_MAX;
        for (const auto& image : table) {
            Key system = 0;
            for (unsigned i : basis_indices) system |= image[i];
            canonical = std::min(canonical, system);
        }
        demand(seen[n].insert(canonical).second, "isomorphic census duplicates");
    }

    void check_counts() const {
        demand(seen[5].size() == 1 && seen[6].size() == 4 &&
               seen[7].size() == 22 && seen[8].size() == 217, "census totals");
    }
};

struct Entry {
    Grid flats;
    std::vector<unsigned> replies;
};

struct Host {
    Mask ground;
    std::vector<Mask> bases;
    std::vector<Grid> rows;
    std::array<unsigned, 256> rank{};
    std::array<Mask, 256> closure{};
    std::array<std::vector<Entry>, 4> layer;
    const Permutations& permutations;

    Host(unsigned n, std::vector<Mask> b, const Permutations& p)
        : ground((1u << n) - 1), bases(std::move(b)), permutations(p) {
        for (Mask set = 0; set <= ground; ++set) {
            for (Mask basis : bases)
                rank[set] = std::max(rank[set], unsigned(std::popcount(set & basis)));
            if (std::popcount(set) <= 2)
                demand(rank[set] == unsigned(std::popcount(set)), "simple host required");
        }
        // Maximal intersection always gives a normalized, bounded, monotone rank.
        // Submodularity together with those properties certifies a matroid rank.
        for (Mask a = 0; a <= ground; ++a)
            for (Mask b = 0; b <= ground; ++b)
                demand(rank[a] + rank[b] >= rank[a & b] + rank[a | b], "rank submodularity");
        for (Mask set = 0; set <= ground; ++set)
            for (Mask point = 1; point <= ground; point <<= 1)
                if (rank[set | point] == rank[set]) closure[set] |= point;
        for (Mask basis : bases) {
            Grid row{};
            unsigned j = 0;
            for (Mask point = 1; point <= ground; point <<= 1)
                if (basis & point) row[j++] = point;
            rows.push_back(row);
        }
    }

    void read(std::istream& in) {
        std::string line;
        while (std::getline(in, line) && line != "END") {
            std::istringstream input(line);
            std::string d, masks, label, payload, extra;
            demand(bool(input >> d >> masks >> label >> payload) && !(input >> extra), "record shape");
            const auto depth = parse(d, 10);
            demand(depth < 4 && label == "W" && masks.size() == 10 &&
                   payload.size() == rows.size() * 2, "winning certificate shape");
            Entry entry{};
            for (unsigned j = 0; j < 5; ++j) {
                Mask m = parse(std::string_view(masks).substr(2 * j, 2), 16);
                demand(m <= ground && rank[m] == depth && closure[m] == m, "wrong rank or flat");
                entry.flats[j] = m;
            }
            demand(std::is_sorted(entry.flats.begin(), entry.flats.end()), "unsorted flat key");
            for (unsigned j = 0; j < rows.size(); ++j) {
                auto p = parse(std::string_view(payload).substr(2 * j, 2), 16);
                demand(p < permutations.size(), "permutation out of range");
                entry.replies.push_back(p);
            }
            layer[depth].push_back(std::move(entry));
        }
        demand(bool(in), "unterminated host");
    }

    bool hall(Grid f) const {
        std::array<Mask, 32> intersection{};
        intersection[0] = ground;
        for (unsigned set = 1; set < 32; ++set) {
            const unsigned size = std::popcount(set);
            intersection[set] = intersection[set & (set - 1)] & f[std::countr_zero(set)];
            if (rank[intersection[set]] > 5 - size) return false;
        }
        return true;
    }

    // Decode the key without using the transition function, and test the full
    // set of terminal positions after all required fourth replies are collected.
    Grid unpack(Key id) const {
        Grid f{};
        for (auto it = f.rbegin(); it != f.rend(); ++it, id >>= 8) *it = id & 255;
        return f;
    }

    Totals replay() const {
        Totals totals{};
        std::unordered_set<Key> required{0};
        for (const auto& records : layer) {
            std::unordered_set<Key> next;
            for (const auto& entry : records) {
                demand(required.erase(key(entry.flats)) == 1, "duplicate or unreachable policy record");
                ++totals[0];
                for (unsigned b = 0; b < rows.size(); ++b) {
                    Grid updated{};
                    const auto& p = permutations[entry.replies[b]];
                    for (unsigned j = 0; j < 5; ++j) {
                        auto flat = entry.flats[j];
                        auto extended = flat | rows[b][p[j]];
                        demand(rank[extended] == rank[flat] + 1, "dependent column transition");
                        updated[j] = closure[extended];
                    }
                    next.insert(key(updated));
                    ++totals[1];
                }
            }
            demand(required.empty(), "missing required policy record");
            required.swap(next);
        }
        for (Key id : required) demand(hall(unpack(id)), "Hall obstruction at last round");
        totals[2] = required.size();
        totals[3] = totals[2] * rows.size();
        return totals;
    }

    bool finishable(const Grid& actual, const Grid& row) const {
        for (const auto& p : permutations) {
            bool is_base = true;
            for (unsigned j = 0; j < 5; ++j)
                is_base &= rank[actual[j] | row[p[j]]] == 5;
            if (is_base) return true;
        }
        return false;
    }

    unsigned labelled_spot_checks() const {
        unsigned tested = 0;
        for (unsigned trial = 0; trial < 16; ++trial) {
            Grid actual{};
            // Try every repeated basis class at the free boundary and vary the
            // next basis with the actual permanent labels in other trials.
            for (unsigned d = 0; d < 4; ++d) {
                std::array<unsigned, 5> order{0, 1, 2, 3, 4};
                std::sort(order.begin(), order.end(), [&](unsigned a, unsigned b) {
                    return std::pair{closure[actual[a]], a} < std::pair{closure[actual[b]], b};
                });
                Grid sorted{};
                for (unsigned j = 0; j < 5; ++j) sorted[j] = closure[actual[order[j]]];
                const auto& records = layer[d];
                auto entry = std::find_if(records.begin(), records.end(),
                    [&](const Entry& e) { return e.flats == sorted; });
                demand(entry != records.end(), "missing labelled spot state");
                const unsigned b = (trial + (trial % 2 ? d * actual[0] + actual[4] : 0)) % rows.size();
                const auto& p = permutations[entry->replies[b]];
                for (unsigned j = 0; j < 5; ++j) {
                    auto& column = actual[order[j]];
                    column |= rows[b][p[j]];
                    demand(rank[column] == d + 1 && unsigned(std::popcount(column)) == d + 1,
                           "bad placement on a permanent label");
                }
            }
            for (const auto& row : rows) {
                demand(finishable(actual, row), "labelled fifth basis failed");
                ++tested;
            }
        }
        return tested;
    }

    void negative_control() const {
        if (bases.size() != 56) return;
        // A legal four-row history in U_{5,8}, with the first two columns
        // equal as sets. The next row has only one eligible point for them.
        const std::array<Grid, 4> history{{{0,1,2,3,4}, {1,2,3,4,5},
                                          {2,3,4,5,6}, {3,0,5,6,7}}};
        Grid actual{};
        for (unsigned d = 0; d < 4; ++d) {
            Mask row = 0;
            for (unsigned j = 0; j < 5; ++j) {
                const auto point = 1u << history[d][j];
                row |= point;
                actual[j] |= point;
                demand(rank[actual[j]] == d + 1, "invalid negative-control column");
            }
            demand(rank[row] == 5, "invalid negative-control row");
        }
        Grid flats{};
        for (unsigned j = 0; j < 5; ++j) flats[j] = closure[actual[j]];
        demand(!hall(flats) && !finishable(actual, rows.front()), "negative control accepted");
        std::cout << "control: legal U(5,8) history, fifth basis mask 31 rejected\n";
    }
};

int main(int argc, char** argv) try {
    demand(argc == 3, "usage: redteam9 HOSTS DECOMPRESSED_STRATEGY");
    std::ifstream hosts(argv[1]), strategy(argv[2]);
    std::string host_line, cert_line;
    demand(bool(hosts) && bool(std::getline(strategy, cert_line)) &&
           cert_line == "ROTA-ONLINE-SMALL5-v1", "invalid inputs");
    Census census;
    const auto permutations = all_permutations<5>();
    Totals total{};
    unsigned id = 0, labelled_count = 0;
    while (std::getline(hosts, host_line)) {
        std::istringstream input(host_line);
        unsigned host_id, n, count;
        demand(bool(input >> host_id >> n >> count) && host_id == id &&
               n >= 5 && n <= 8 && count > 0 && count <= 56, "bad host header");
        std::vector<Mask> bases(count);
        Mask previous = 0;
        for (auto& m : bases) {
            demand(bool(input >> m) && previous < m && m < (1u << n) &&
                   std::popcount(m) == 5, "bad basis list");
            previous = m;
        }
        demand(!(input >> cert_line), "extra host field");
        demand(bool(std::getline(strategy, cert_line)) &&
               cert_line == "HOST " + std::to_string(id), "unexpected host section");
        census.check(n, bases);
        Host host(n, std::move(bases), permutations);
        host.read(strategy);
        const auto row = host.replay();
        labelled_count += host.labelled_spot_checks();
        host.negative_control();
        for (unsigned i = 0; i < total.size(); ++i) total[i] += row[i];
        std::cout << id++;
        for (auto count : row) std::cout << '\t' << count;
        std::cout << std::endl;
    }
    demand(hosts.eof() && !std::getline(strategy, cert_line) && strategy.eof(), "trailing input");
    census.check_counts();
    std::cout << "hosts=" << id << " nodes=" << total[0] << " edges=" << total[1]
              << " terminal_positions=" << total[2] << " terminal_basis_pairs=" << total[3]
              << " labelled_fifth_basis_spot_checks=" << labelled_count << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
