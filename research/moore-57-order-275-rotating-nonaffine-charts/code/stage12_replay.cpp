// SPDX-License-Identifier: Apache-2.0
// Independent finite replay. Branches on the most constrained uncovered site
// in a bitset of still-eligible transversals, with direct difference bins.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

constexpr int field(int value, int p) { return (value % p + p) % p; }
constexpr int power(int base, int exponent) {
    int value = 1;
    for (int j = 0; j < field(exponent, 5); ++j) value = value * base % 11;
    return value;
}
constexpr bool residue(int value) {
    return value == 1 || value == 3 || value == 4 || value == 5 || value == 9;
}
constexpr unsigned diff_bin(int du, int dv) {
    return 1u << field(residue(field(du, 11)) ? dv : -dv, 5);
}

struct Trip {
    std::array<int, 5> at; // K endpoints, indexed by central endpoint
    int column, x, y;
    unsigned diagonal;
};

using Sites = std::uint64_t;
constexpr Sites full = (Sites{1} << 55) - 1;
constexpr int words = 9;
using Choices = std::array<std::uint64_t, words>;

class Partition {
    std::array<Choices, 55> hits{};
    std::array<Choices, 11> in_column{};
    std::vector<Choices> incompatible;
    std::vector<Sites> covers;
    std::array<int, 11> missing;
    std::array<std::vector<int>, 11> picked;
    const std::vector<Trip>& trips;
    int nwords;

    bool complete(Sites left, const Choices& live, unsigned used) {
        if (!left) return used == 31;
        Choices branch{};
        unsigned best = 700;
        for (auto sites = left; sites; sites &= sites - 1) {
            const Choices& at = hits[std::countr_zero(sites)];
            Choices candidates{};
            unsigned count = 0;
            for (int word = 0; word < nwords; ++word) {
                candidates[word] = at[word] & live[word];
                count += std::popcount(candidates[word]);
            }
            if (!count) return false;
            if (count < best) {
                best = count;
                branch = candidates;
                if (best == 1) break;
            }
        }
        for (int word = 0; word < nwords; ++word) {
            for (auto bits = branch[word]; bits; bits &= bits - 1) {
                int id = 64 * word + std::countr_zero(bits);
                const Trip& trip = trips[id];
                int column = trip.column;
                if (used & trip.diagonal) continue;
                unsigned bins = used | trip.diagonal;
                bool legal = true;
                for (int previous : picked[column]) {
                    const Trip& p = trips[previous];
                    unsigned adds = diff_bin(trip.x - p.x, trip.y - p.y);
                    if (adds & bins) {
                        legal = false;
                        break;
                    }
                    bins |= adds;
                }
                if (!legal) continue;
                Choices next{};
                --missing[column];
                for (int w = 0; w < nwords; ++w) {
                    const auto dead = incompatible[id][w] |
                        (!missing[column] ? in_column[column][w] : 0);
                    next[w] = live[w] & ~dead;
                }
                picked[column].push_back(id);
                const bool pass = complete(left ^ covers[id], next, bins);
                picked[column].pop_back();
                ++missing[column];
                if (pass) return true;
            }
        }
        return false;
    }

public:
    Partition(const std::array<int,11>& sizes, const std::vector<Trip>& choices)
        : incompatible(choices.size()), covers(choices.size()), missing(sizes),
          trips(choices), nwords((choices.size() + 63) / 64) {
        if (nwords > words) std::abort();
    }

    bool check(Sites initial) {
        Choices live{};
        std::array<std::array<Choices, 11>, 11> same_projection{};
        for (int id = 0; id < static_cast<int>(trips.size()); ++id) {
            int w = id / 64;
            auto bit = std::uint64_t{1} << (id % 64);
            const Trip& t = trips[id];
            live[w] |= bit;
            in_column[t.column][w] |= bit;
            same_projection[t.column][t.x][w] |= bit;
            for (int y = 0; y < 5; ++y) {
                int address = 11 * y + t.at[y];
                hits[address][w] |= bit;
                covers[id] |= Sites{1} << address;
            }
        }
        for (int id = 0; id < static_cast<int>(trips.size()); ++id) {
            auto& exclude = incompatible[id];
            const Trip& trip = trips[id];
            exclude = same_projection[trip.column][trip.x];
            for (int y = 0; y < 5; ++y) {
                const auto& overlaps = hits[11 * y + trip.at[y]];
                for (int w = 0; w < nwords; ++w) exclude[w] |= overlaps[w];
            }
        }
        return complete(full ^ initial, live, 0);
    }
};

struct RowData {
    std::array<int, 11> sizes{};
    std::array<std::array<std::vector<Trip>, 6>, 10> by_column{};
    std::vector<Trip> fixed;
    Sites occupied = 0;
    std::unordered_map<unsigned, bool> memo;
    int count = 0;

    static bool misses(const Trip& trip, Sites occupied) {
        for (int y = 0; y < 5; ++y)
            if ((occupied >> (11 * y + trip.at[y])) & 1) return false;
        return true;
    }

    RowData(int mu, int r, int edges, const std::string& v, const std::array<int, 5>& i,
            const std::array<int, 5>& k, const std::array<int, 10>& a) {
        for (int s = -2; s <= 2; ++s) {
            const int y = field(i[r] * s, 5);
            const int x = field(k[r] * (s == 2 || s == -2 ? power(mu,s) : 1), 11);
            occupied |= Sites{1} << (11 * y + x);
        }
        for (int j = 0; j < 10; ++j) {
            sizes[j] = v[10 * (r - 1) + j] - '0';
            if (!sizes[j]) continue;
            ++count;
            int slope = a[j];
            if (slope == r) std::abort();
            for (int type = 0; type < 6; ++type) {
                int e = 2 + type / 2;
                int coefficient = type % 2 ? 10 : 1;
                for (int x = 0; x < 11; ++x) {
                    for (int y = 0; y < 5; ++y) {
                        Trip trip{{}, j, x, y, 0};
                        // Enumerate the phase of the leaf of the moving base
                        // vertex, then apply the inverse change to get L_0.
                        for (int s = 0; s < 5; ++s) {
                            int leaf_x = field(power(mu,s) * k[slope] +
                                               coefficient * power(mu,e*s), 11);
                            int leaf_y = field(i[slope] * s, 5);
                            int target_x = field(power(mu,-s) * (x + leaf_x), 11);
                            int target_y = field(y + leaf_y - i[r] * s, 5);
                            trip.at[target_y] = target_x;
                        }
                        if (misses(trip, occupied)) by_column[j][type].push_back(trip);
                    }
                }
            }
        }
        if ((r - 1) / 2 >= edges) return;
        sizes[10] = 1;
        int partner = ((r - 1) ^ 1) + 1;
        int step = i[r] - i[partner];
        for (int base : {1, 10}) {
            for (int center = 0; center < 5; ++center) {
                Trip trip{{}, 10, base, center, 0};
                std::array<int, 5> first{}, second{};
                for (int s = 0; s < 5; ++s) {
                    first[s] = base * power(mu,s) % 11;
                    second[s] = field(center + step * s, 5);
                    trip.at[second[s]] = field(k[partner] + first[s], 11);
                }
                for (int s = 0; s < 5; ++s)
                    for (int t = s + 1; t < 5; ++t)
                        trip.diagonal |= diff_bin(first[s] - first[t], second[s] - second[t]);
                if (std::popcount(trip.diagonal) != 2) std::abort();
                if (misses(trip, occupied)) fixed.push_back(trip);
            }
        }
    }

    bool extend(const std::array<int, 10>& type) {
        unsigned key = 0;
        for (int j = 0; j < 10; ++j) if (sizes[j]) key = 6 * key + type[j];
        if (auto match = memo.find(key); match != memo.end()) return match->second;
        if (sizes[10] && fixed.empty()) return memo[key] = false;
        std::vector<Trip> trips = fixed;
        for (int j = 0; j < 10; ++j) {
            if (!sizes[j]) continue;
            const auto& column = by_column[j][type[j]];
            if (column.empty()) return memo[key] = false;
            trips.insert(trips.end(), column.begin(), column.end());
        }
        return memo[key] = Partition(sizes, trips).check(occupied);
    }
};

constexpr bool compatible(int p, int q) {
    if (p > q) return compatible(q, p);
    return (p % 2 == 0 && q == p + 1) || (p < 2 && q == p + 2);
}

int main(int argc, char** argv) {
    const int filter = argc > 1 ? std::stoi(argv[1]) : 0;
    const int first = argc > 2 ? std::stoi(argv[2]) : 0;
    const int last = argc > 3 ? std::stoi(argv[3]) : 10000;
    std::array<std::array<int, 2>, 10> pairs{};
    // Match the output index convention (unordered pair then reverse).
    std::array<std::array<int, 2>, 5> key_order{{{0,1},{0,2},{1,3},{2,3},{4,5}}};
    for (int p = 0; p < 5; ++p) {
        auto [a,b] = key_order[p];
        if (!compatible(a,b)) std::abort();
        pairs[2*p] = {a,b};
        pairs[2*p+1] = {b,a};
    }
    for (int p = 0; p < 6; ++p) for (int q = 0; q < 6; ++q)
        if (compatible(p,q) != (std::find(pairs.begin(), pairs.end(),
                                          std::array<int,2>{p,q}) != pairs.end()))
            std::abort();

    int mu, matching, index, line = 0;
    std::string v;
    while (std::cin >> mu >> matching >> index >> v) {
        std::array<int, 10> position{}, slope{};
        std::array<int, 5> anchor{};
        for (int j = 0; j < 10; ++j) {
            std::cin >> position[j];
            slope[position[j]] = j / 2;
        }
        for (int j = 1; j <= 4; ++j) std::cin >> anchor[j];
        if (filter && mu != filter) continue;
        if (line < first) { ++line; continue; }
        if (line >= last) break;
        for (int i2 : {2,3}) {
            const std::array<int,5> i{0,1,i2,4,5-i2};
            std::array<RowData, 4> r{RowData(mu,1,matching,v,i,anchor,slope),
                                     RowData(mu,2,matching,v,i,anchor,slope),
                                     RowData(mu,3,matching,v,i,anchor,slope),
                                     RowData(mu,4,matching,v,i,anchor,slope)};
            std::array<int, 4> order{0,1,2,3};
            std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
                return r[a].count < r[b].count;
            });
            std::array<int, 5> totals{};
            for (int choice = 0; choice < 100000; ++choice) {
                std::array<int, 10> type{};
                int digits = choice;
                for (int j = 0; j < 10; j += 2, digits /= 10) {
                    auto [a,b] = pairs[digits % 10];
                    type[position[j]] = a;
                    type[position[j+1]] = b;
                }
                ++totals[0];
                int depth = 0;
                for (int row : order) {
                    if (!r[row].extend(type)) break;
                    ++totals[++depth];
                }
                if (depth == 4) {
                    std::cout << "witness " << mu << ' ' << matching << ' ' << index << ' '
                              << line << ' ' << i2 << ' ' << choice << '\n';
                }
            }
            std::cout << mu << ' ' << matching << ' ' << index << ' ' << line << ' ' << i2;
            for (int n : totals) std::cout << ' ' << n;
            std::cout << std::endl;
        }
        ++line;
    }
}
