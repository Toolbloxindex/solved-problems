// SPDX-License-Identifier: Apache-2.0
// Exact row covers for nonzero affine anchor moment directions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask all = (Mask{1} << 55) - 1;
constexpr int mod(int x, int p) { return (x % p + p) % p; }
constexpr Mask endpoint(int u, int v) {
    return Mask{1} << (5 * mod(u, 11) + mod(v, 5));
}
constexpr bool square(int u) {
    return u == 1 || u == 3 || u == 4 || u == 5 || u == 9;
}
// Pair with its inverse by orienting the nonzero K-difference to be a square.
constexpr unsigned bin(int du, int dv) {
    return 1u << mod(square(mod(du, 11)) ? dv : -dv, 5);
}

struct Label {
    Mask cover;
    int u;
    int v;
    unsigned bins = 0;
};

constexpr std::array<std::array<int, 2>, 10> types{{
    {0, 1}, {1, 0}, {0, 2}, {2, 0}, {1, 3}, {3, 1},
    {2, 3}, {3, 2}, {4, 5}, {5, 4}
}};

struct Case {
    int mu, matching, index;
    std::string matrix;
    std::array<std::array<int, 2>, 5> columns;
    std::array<int, 5> anchors{};
    std::array<int, 5> q{1, 0, 0, 0, 0};
};

struct Candidate { int group; Label label; };

class CoverSearch {
    std::array<std::vector<Candidate>, 55> by_endpoint;
    std::array<int, 11> remaining;
    std::array<std::vector<Label>, 11> selected;

    bool available(const Candidate& c, Mask used, unsigned used_bins, unsigned& add) const {
        if (!remaining[c.group] || (c.label.cover & used)) return false;
        add = c.label.bins;
        if (add & used_bins) return false;
        for (const Label& prior : selected[c.group]) {
            if (prior.u == c.label.u) return false;
            const unsigned b = bin(c.label.u - prior.u, c.label.v - prior.v);
            if (b & (add | used_bins)) return false;
            add |= b;
        }
        return true;
    }

    bool search(Mask used, unsigned used_bins) {
        if (used == all) return used_bins == 31;
        std::array<const Candidate*, 96> best;
        std::array<const Candidate*, 96> valid;
        std::size_t best_size = best.size();
        for (Mask holes = all ^ used; holes; holes &= holes - 1) {
            const auto& options = by_endpoint[std::countr_zero(holes)];
            std::size_t size = 0;
            for (const auto& candidate : options) {
                unsigned added = 0;
                if (available(candidate, used, used_bins, added)) {
                    valid[size++] = &candidate;
                    if (size >= best_size) break;
                }
            }
            if (!size) return false;
            if (size < best_size) {
                std::copy_n(valid.begin(), size, best.begin());
                best_size = size;
                if (size == 1) break;
            }
        }
        for (std::size_t index = 0; index < best_size; ++index) {
            const Candidate& choice = *best[index];
            unsigned added = 0;
            if (!available(choice, used, used_bins, added)) std::abort();
            --remaining[choice.group];
            selected[choice.group].push_back(choice.label);
            const bool pass = search(used | choice.label.cover, used_bins | added);
            selected[choice.group].pop_back();
            ++remaining[choice.group];
            if (pass) return true;
        }
        return false;
    }

public:
    explicit CoverSearch(const std::array<int, 11>& sizes) : remaining(sizes) {}

    bool run(Mask bare, const std::array<const std::vector<Label>*, 11>& groups) {
        for (int group = 0; group < 11; ++group) {
            if (remaining[group] == 0) continue;
            if (groups[group]->empty()) return false;
            for (Label label : *groups[group])
                for (Mask bits = label.cover; bits; bits &= bits - 1)
                    by_endpoint[std::countr_zero(bits)].push_back({group, label});
        }
        return search(bare, 0);
    }
};

// A shared cache identifies row problems by their actual field data, after
// permuting the moving columns and scaling central coordinates to make i=1.
std::unordered_map<std::string, bool> shared_rows;

class Row {
    std::array<int, 10> step{};
    std::array<int, 10> anchor{};
    int base_anchor = 0;
    int partner_code = 0;
    int multiplier = 0;
    Mask bare{};
    std::array<int, 11> sizes{};
    std::array<std::array<std::vector<Label>, 6>, 10> moving;
    std::vector<Label> neighbors;
    std::unordered_map<unsigned, bool> cache;

public:
    int active = 0;
    Row(const Case& c, const std::array<int, 5>& indices, int index) {
        const int i = indices[index + 1], k = c.anchors[index + 1];
        base_anchor = k;
        multiplier = c.mu;
        const int inverse = mod(i * i * i, 5);
        bare = endpoint(k, 0) | endpoint(k, i) | endpoint(k, -i) |
               endpoint(c.q[2] * k, 2 * i) | endpoint(c.q[3] * k, -2 * i);
        for (int a = 0; a < 5; ++a) {
            for (int column : c.columns[a]) {
                sizes[column] = c.matrix[10 * index + column] - '0';
                if (!sizes[column]) continue;
                if (indices[a] == i) std::abort();
                step[column] = mod((i - indices[a]) * inverse, 5) - 1;
                anchor[column] = c.anchors[a];
                ++active;
                for (int type = 0; type < 6; ++type) {
                    const int e = 2 + type / 2, sign = type % 2 ? -1 : 1;
                    for (int u = 0; u < 11; ++u) {
                        for (int v = 0; v < 5; ++v) {
                            Mask cover = 0;
                            for (int r = 0; r < 5; ++r)
                                cover |= endpoint(c.q[r] * u + sign * c.q[mod((1 - e) * r, 5)] +
                                                    c.anchors[a], v + (i - indices[a]) * r);
                            if (!(cover & bare)) moving[column][type].push_back({cover, u, v});
                        }
                    }
                }
            }
        }
        if (index / 2 >= c.matching) return;
        sizes[10] = 1;
        const int j = indices[1 + (index ^ 1)], h = c.anchors[1 + (index ^ 1)];
        partner_code = 1 + h + 11 * (mod((i - j) * inverse, 5) - 1);
        for (int sign : {1, -1}) {
            unsigned bins = 0;
            for (int r : {1, 2}) bins |= bin(sign * (c.q[r] - 1), (i - j) * r);
            if (std::popcount(bins) != 2) std::abort();
            for (int v = 0; v < 5; ++v) {
                Mask cover = 0;
                for (int r = 0; r < 5; ++r)
                    cover |= endpoint(h + sign * c.q[r], v + (i - j) * r);
                if (!(cover & bare)) neighbors.push_back({cover, 0, v, bins});
            }
        }
    }

    bool feasible(const std::array<int, 10>& assignment) {
        unsigned key = 0;
        std::array<const std::vector<Label>*, 11> groups{};
        for (int column = 0; column < 10; ++column) {
            if (!sizes[column]) continue;
            int type = assignment[column];
            key = 6 * key + type;
            groups[column] = &moving[column][type];
        }
        if (const auto found = cache.find(key); found != cache.end()) return found->second;
        std::array<int, 10> columns{};
        for (int j = 0; j < 10; ++j) {
            if (sizes[j]) columns[j] = assignment[j] + 6 * (sizes[j] + 4 *
                                            (step[j] + 4 * anchor[j]));
        }
        std::sort(columns.begin(), columns.end());
        std::string signature{char(multiplier), char(base_anchor), char(partner_code)};
        for (int value : columns) {
            if (!value) continue;
            signature += char(value % 256);
            signature += char(value / 256);
        }
        if (const auto found = shared_rows.find(signature); found != shared_rows.end())
            return cache[key] = found->second;
        groups[10] = &neighbors;
        const bool passes = CoverSearch(sizes).run(bare, groups);
        return cache[key] = shared_rows.emplace(signature, passes).first->second;
    }
};

int main(int argc, char** argv) {
    const int filter = argc > 1 ? std::stoi(argv[1]) : 0;
    const int start = argc > 2 ? std::stoi(argv[2]) : 0;
    const int end = argc > 3 ? std::stoi(argv[3]) : 10000;
    Case c{};
    int count = 0;
    while (std::cin >> c.mu >> c.matching >> c.index >> c.matrix) {
        for (auto& pair : c.columns) std::cin >> pair[0] >> pair[1];
        for (int a = 1; a < 5; ++a) std::cin >> c.anchors[a];
        if (filter && c.mu != filter) continue;
        if (count < start) { ++count; continue; }
        if (count >= end) break;
        for (int r = 1; r < 5; ++r) c.q[r] = c.mu * c.q[r - 1] % 11;
        for (const auto& indices : {std::array<int,5>{0,1,2,4,3},
                                   std::array<int,5>{0,1,3,4,2}}) {
            std::array<Row, 4> rows{Row(c, indices, 0), Row(c, indices, 1),
                                    Row(c, indices, 2), Row(c, indices, 3)};
            std::array<int, 4> order{0,1,2,3};
            std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
                return rows[a].active < rows[b].active;
            });
            std::array<int, 10> assignment{};
            std::array<int, 5> passed{};
            for (int code = 0; code < 100000; ++code) {
                int digits = code;
                for (int a = 0; a < 5; ++a, digits /= 10) {
                    auto type = types[digits % 10];
                    assignment[c.columns[a][0]] = type[0];
                    assignment[c.columns[a][1]] = type[1];
                }
                ++passed[0];
                int n = 0;
                while (n < 4 && rows[order[n]].feasible(assignment)) ++passed[++n];
                if (n == 4) {
                    std::cout << "witness " << c.mu << ' ' << c.matching << ' ' << c.index
                              << ' ' << count << ' ' << indices[2] << ' ' << code << '\n';
                }
            }
            std::cout << c.mu << ' ' << c.matching << ' ' << c.index << ' ' << count
                      << ' ' << indices[2];
            for (int i : passed) std::cout << ' ' << i;
            std::cout << std::endl;
        }
        ++count;
    }
}
