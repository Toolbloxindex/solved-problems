// Fixed-host online Rota. Produce a finite strategy or adversary for each root.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using State = std::array<int, 5>;
using Row = std::array<int, 5>;
using Key = std::uint64_t;
struct Decision {
    std::vector<int> replies;
    int attack = -1;
};

Key packed(const State &state) {
    Key key = 0;
    for (int flat : state) key = (key << 8) | flat;
    return key;
}

struct Host {
    int points;
    int full;
    std::vector<int> bases;
    std::vector<Row> rows;
    std::vector<Row> permutations;
    std::array<int, 120> trial_order{};
    std::array<int, 256> rank{};
    std::array<std::array<int, 8>, 256> extensions{};
    std::array<std::unordered_map<Key, Decision>, 4> decisions;
    std::unordered_map<Key, bool> terminal;
    std::array<std::unordered_set<Key>, 4> emitted;

    Host(int n, const std::vector<int> &b) : points(n), full((1 << n) - 1), bases(b) {
        for (int basis : bases) {
            Row row{};
            int j = 0;
            for (int i = 0; i < points; ++i)
                if (basis & (1 << i)) row[j++] = i;
            rows.push_back(row);
        }
        for (int subset = 0; subset <= full; ++subset)
            for (int basis : bases)
                rank[subset] = std::max(rank[subset], std::popcount(unsigned(subset & basis)));

        for (int flat = 0; flat <= full; ++flat) {
            for (int i = 0; i < points; ++i) {
                const int extended = flat | (1 << i);
                int &result = extensions[flat][i];
                result = -1;
                if (rank[extended] == rank[flat]) continue;
                result = extended;
                for (int j = 0; j < points; ++j)
                    if (rank[extended | (1 << j)] == rank[extended]) result |= 1 << j;
            }
        }

        Row p{0, 1, 2, 3, 4};
        do { permutations.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
        std::iota(trial_order.begin(), trial_order.end(), 0);
        // Prefer permutations close to a cyclic shift. The replay ignores this ordering.
        auto priority = [&](int id) {
            int best = 0;
            for (int shift = 0; shift < 5; ++shift) {
                int count = 0;
                for (int i = 0; i < 5; ++i) count += permutations[id][i] == (i + shift) % 5;
                best = std::max(best, count);
            }
            return best;
        };
        std::stable_sort(trial_order.begin(), trial_order.end(), [&](int a, int b) {
            return priority(a) > priority(b);
        });
    }

    bool advance(const State &state, int basis, int perm, State &next) const {
        for (int i = 0; i < 5; ++i) {
            next[i] = extensions[state[i]][rows[basis][permutations[perm][i]]];
            if (next[i] < 0) return false;
        }
        std::sort(next.begin(), next.end());
        return true;
    }

    int hall_failure(const State &state) const {
        std::array<int, 32> intersection{};
        intersection[0] = full;
        for (unsigned s = 1; s < 32; ++s) {
            intersection[s] = intersection[s & (s - 1)] & state[std::countr_zero(s)];
            if (rank[intersection[s]] > 5 - std::popcount(s)) return intersection[s];
        }
        return -1;
    }

    bool win(int level, const State &state) {
        const Key key = packed(state);
        if (level == 4) {
            auto [entry, fresh] = terminal.emplace(key, true);
            if (fresh) entry->second = hall_failure(state) < 0;
            return entry->second;
        }

        auto &table = decisions[level];
        if (auto it = table.find(key); it != table.end()) return it->second.attack < 0;
        Decision result;
        if (const int fail = hall_failure(state); fail >= 0) {
            for (int j = 0; j < int(rows.size()); ++j) {
                if (std::popcount(unsigned(bases[j] & fail)) == rank[fail]) {
                    result.attack = j;
                    table.emplace(key, std::move(result));
                    return false;
                }
            }
            throw std::logic_error("no basis realizes intersection rank");
        }

        for (int j = 0; j < int(rows.size()); ++j) {
            int reply = -1;
            // Keep the emitted strategy small by reusing already proved successors.
            if (level == 1 || level == 2) {
                const auto &known = decisions[level + 1];
                for (int p : trial_order) {
                    State next{};
                    if (!advance(state, j, p, next)) continue;
                    auto it = known.find(packed(next));
                    if (it != known.end() && it->second.attack < 0) {
                        reply = p;
                        break;
                    }
                }
            }
            if (reply < 0) {
                for (int p : trial_order) {
                    State next{};
                    if (advance(state, j, p, next) && win(level + 1, next)) {
                        reply = p;
                        break;
                    }
                    // Initially all columns are identical, so there is just one successor.
                    if (level == 0) break;
                }
            }
            if (reply < 0) {
                result.attack = j;
                result.replies.clear();
                break;
            }
            result.replies.push_back(reply);
        }
        const bool good = result.attack < 0;
        table.emplace(key, std::move(result));
        return good;
    }

    void emit(int level, const State &state, std::ostream &out) {
        if (level == 4) return;
        const Key key = packed(state);
        if (!emitted[level].insert(key).second) return;
        const auto &decision = decisions[level].at(key);
        out << level << ' ' << std::hex << std::setw(10) << std::setfill('0') << key << std::dec;
        if (decision.attack < 0) {
            out << " W ";
            for (int p : decision.replies)
                out << std::hex << std::setw(2) << p << std::dec;
            out << '\n';
            for (int j = 0; j < int(rows.size()); ++j) {
                State next{};
                if (!advance(state, j, decision.replies[j], next)) throw std::logic_error("illegal reply");
                emit(level + 1, next, out);
            }
        } else {
            out << " L " << decision.attack << '\n';
            for (int p = 0; p < 120; ++p) {
                State next{};
                if (advance(state, decision.attack, p, next)) emit(level + 1, next, out);
            }
        }
    }
};

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("usage: online_small5_generate HOSTS OUTPUT");
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    if (!in || !out) throw std::runtime_error("could not open files");
    out << "ROTA-ONLINE-SMALL5-v1\n";
    int id, n, m;
    while (in >> id >> n >> m) {
        if (n < 5 || n > 8 || m < 1 || m > 56) throw std::runtime_error("host header");
        std::vector<int> bases(m);
        for (int &basis : bases)
            if (!(in >> basis) || basis <= 0 || basis >= (1 << n) ||
                std::popcount(unsigned(basis)) != 5) throw std::runtime_error("invalid basis");
        Host host(n, bases);
        const bool winner = host.win(0, State{});
        out << "HOST " << id << '\n';
        host.emit(0, State{}, out);
        out << "END\n";
        std::cout << id << '\t' << n << '\t' << m << '\t' << (winner ? 'W' : 'L');
        for (const auto &level : host.emitted) std::cout << '\t' << level.size();
        std::cout << '\t' << host.terminal.size() << '\n' << std::flush;
    }
    if (!in.eof() || !out) throw std::runtime_error("stream error");
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
