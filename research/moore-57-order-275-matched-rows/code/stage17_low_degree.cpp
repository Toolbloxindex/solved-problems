// SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

using Row = std::array<int, 10>;
using Hist = std::array<int, 5>;
using Matrix = std::array<Row, 10>;
using Mixed = std::array<Row, 4>;
using Polynomial = std::array<int, 3>; // linear, quadratic, cubic
using Profile = std::array<Polynomial, 5>;
using Capacity = std::array<int, 3>;
using Choice = std::pair<Hist, Capacity>;

int mod(int x) { return (x % 5 + 5) % 5; }

int dot(const Row& u, const Row& v) {
    int answer = 0;
    for (int j = 0; j < 10; ++j) answer += u[j] * v[j];
    return mod(answer);
}

bool kernel(const Matrix& b, const Row& x) {
    return std::all_of(b.begin(), b.end(), [&](const Row& row) { return dot(row, x) == 0; });
}

class Image {
    std::vector<std::pair<int, Row>> pivots;
    void reduce(Row& row) const {
        for (const auto& [i, basis] : pivots) {
            const int z = row[i];
            for (int j = 0; j < 10; ++j) row[j] = mod(row[j] - z * basis[j]);
        }
    }

public:
    explicit Image(const Matrix& b) {
        for (auto row : b) {
            reduce(row);
            for (int i = 0; i < 10; ++i) {
                if (row[i] == 0) continue;
                const int unit = row[i] * row[i] * row[i];
                for (auto& x : row) x = mod(unit * x);
                pivots.emplace_back(i, row);
                break;
            }
        }
    }

    bool contains(Row row) const {
        reduce(row);
        return row == Row{};
    }
};

Hist chart_histogram(const Polynomial& p, int i) {
    Hist h{};
    for (int s = 0; s < 5; ++s) {
        ++h[mod(s * (p[0] - i + s * (p[1] + s * p[2])))];
    }
    Hist best = h;
    for (int s = 1; s < 5; ++s) {
        std::rotate(h.begin(), h.begin() + 1, h.end());
        best = std::min(best, h);
    }
    return best;
}

class Covers {
    std::map<std::pair<int, Hist>, std::vector<Choice>> domains;
    std::map<std::pair<int, std::vector<std::pair<int, Hist>>>, bool> cache;

    const std::vector<Choice>& options(int n, const Hist& h) {
        auto [it, fresh] = domains.try_emplace({n, h});
        if (!fresh) return it->second;
        std::set<Choice> distinct;
        for (int x = 0; x < 5; ++x) {
            for (int y = x; y < (n >= 2 ? 5 : x + 1); ++y) {
                for (int z = y; z < (n >= 3 ? 5 : y + 1); ++z) {
                    Hist sum{};
                    Capacity pairs{};
                    std::array<int, 3> offsets{x, y, z};
                    for (int i = 0; i < n; ++i) {
                        for (int r = 0; r < 5; ++r) sum[r] += h[mod(r - offsets[i])];
                        for (int j = 0; j < i; ++j) {
                            int diff = offsets[i] - offsets[j];
                            ++pairs[std::min(diff, 5 - diff)];
                        }
                    }
                    if (pairs[0] <= 1 && pairs[1] <= 2 && pairs[2] <= 2)
                        distinct.emplace(sum, pairs);
                }
            }
        }
        it->second.assign(distinct.begin(), distinct.end());
        return it->second;
    }

    bool fill(const std::vector<const std::vector<Choice>*>& d, unsigned i,
              Hist target, Capacity cap) {
        if (i == d.size()) return target == Hist{};
        for (const auto& [h, p] : *d[i]) {
            Hist remains{};
            Capacity unused{};
            for (int j = 0; j < 5; ++j) remains[j] = target[j] - h[j];
            for (int j = 0; j < 3; ++j) unused[j] = cap[j] - p[j];
            if (*std::min_element(remains.begin(), remains.end()) < 0 ||
                *std::min_element(unused.begin(), unused.end()) < 0) continue;
            if (fill(d, i + 1, remains, unused)) return true;
        }
        return false;
    }

public:
    bool test(int matched, const Row& v, int i, const std::array<Polynomial, 10>& charts) {
        std::vector<std::pair<int, Hist>> key;
        for (int j = 0; j < 10; ++j)
            if (v[j]) key.emplace_back(v[j], chart_histogram(charts[j], i));
        std::sort(key.begin(), key.end());
        auto [it, fresh] = cache.try_emplace({matched, key}, false);
        if (!fresh) return it->second;
        int available = 10 - matched;
        Hist target{available, available, available, available, available};
        std::vector<const std::vector<Choice>*> d;
        for (const auto& [n, h] : key) d.push_back(&options(n, h));
        std::sort(d.begin(), d.end(), [](const auto* a, const auto* b) {
            return a->size() < b->size();
        });
        return it->second = fill(d, 0, target, {1, 2, 2});
    }
};

std::array<std::set<Profile>, 6> profiles() {
    int histograms, multisets, count;
    std::cin >> histograms >> multisets >> count;
    assert(histograms == 71 && multisets == 1400 && count == 24380);
    std::array<std::set<Profile>, 6> result;
    for (int l = 0; l < count; ++l) {
        std::string affine;
        std::cin >> affine;
        assert(affine == "11111");
        bool quartic = false;
        int cubic = 0;
        Profile p{};
        for (auto& f : p) {
            std::string chart;
            std::cin >> chart;
            std::array<int, 5> a{};
            for (int s = 0; s < 5; ++s) {
                int power = 1;
                for (int e = 4; e > 0; --e) {
                    a[e] -= power * (chart[s] - '0');
                    power = mod(s * power);
                }
            }
            for (auto& x : a) x = mod(x);
            quartic |= a[4] != 0;
            cubic += a[3] != 0;
            if (a[3] != 0) {
                const int shift = mod(a[2] * (3 * a[3]) * (3 * a[3]) * (3 * a[3]));
                f = {mod(a[1] - a[2] * shift), 0, a[3]};
            } else {
                f = {0, a[2], 0};
            }
        }
        if (!quartic) {
            std::sort(p.begin(), p.end());
            result[cubic].insert(p);
        }
    }
    assert(result[0].size() == 56 && result[4].size() == 40 && result[5].size() == 4);
    return result;
}

class Search {
    const Matrix& b;
    const Mixed& v;
    Covers& covers;
    int matching;
    const Image image;
    const bool profile_zero;
    std::array<long long, 5> count{};

public:
    Search(const Matrix& b_, const Mixed& v_, Covers& covers_, int matching_, bool zero_)
        : b(b_), v(v_), covers(covers_), matching(matching_), image(b_), profile_zero(zero_) {}

    void run(const Profile& profile) {
        std::array<Polynomial, 10> f{};
        std::copy(profile.begin(), profile.end(), f.begin() + 5);
        do {
            Row cubic{}, quadratic{}, squares{};
            for (int j = 0; j < 10; ++j) {
                const auto& [l, q, a] = f[j];
                cubic[j] = a;
                quadratic[j] = q;
                squares[j] = mod(2 * a * l + q*q);
            }
            const bool has_cubic = cubic != Row{};
            if (!kernel(b, has_cubic ? cubic : quadratic)) continue;
            ++count[0];
            if (!kernel(b, squares)) continue;
            ++count[1];
            for (const std::array<int, 4>& indices :
                 {std::array{1, 2, 4, 3}, std::array{1, 3, 4, 2}}) {
                bool squares_ok = true;
                for (int r = 0; r < 4; ++r)
                    squares_ok &= mod(dot(v[r], squares) - 2*indices[r]*dot(v[r], cubic)) == 0;
                if (!squares_ok) continue;
                ++count[2];
                bool second_order = profile_zero && image.contains(squares);
                for (int r = 0; r < 4 && !second_order; ++r) {
                    const int d = indices[r];
                    // Over F5, d^2 is its own inverse.
                    Row test{};
                    for (int j = 0; j < 10; ++j)
                        test[j] = mod(squares[j] - 2*d*cubic[j] - 2*d*d*v[r][j]);
                    second_order = image.contains(test);
                }
                if (!second_order) continue;
                ++count[3];
                std::array<int, 5> slopes{0, 1, 2, 3, 4};
                do {
                    auto charts = f;
                    int slot = 0;
                    for (auto& chart : charts)
                        if (chart == Polynomial{}) chart[0] = slopes[slot++];
                    assert(slot == 5);
                    bool ok = true;
                    for (int r = 0; r < 4 && ok; ++r)
                        ok = covers.test(r < 2*matching, v[r], indices[r], charts);
                    count[4] += ok;
                } while (std::next_permutation(slopes.begin(), slopes.end()));
            }
        } while (std::next_permutation(f.begin(), f.end()));
    }

    void print() {
        for (auto n : count) std::cout << ' ' << n;
        std::cout << '\n';
    }
};

int main() {
    auto input = profiles();
    int m, line, zero;
    Covers covers;
    while (std::cin >> m >> line >> zero) {
        Matrix b{};
        Mixed v{};
        for (auto& r : b) for (int& x : r) std::cin >> x;
        for (auto& r : v) for (int& x : r) { std::cin >> x; assert(x >= 0 && x <= 3); }
        for (int family : {0, 4, 5}) {
            Search search(b, v, covers, m, zero);
            for (const auto& profile : input[family]) search.run(profile);
            std::cout << m << ' ' << line << ' ' << family;
            search.print();
        }
    }
}
