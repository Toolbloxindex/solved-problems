// SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <set>
#include <string>

constexpr int N = 10;
using Vector = std::array<int, N>;
using Matrix = std::array<Vector, N>;
using BySupport = std::array<long long, 11>;

int mod(int value) { return (value % 5 + 5) % 5; }

int dot(const Vector& a, const Vector& b) {
    int answer = 0;
    for (int j = 0; j < N; ++j) answer += a[j] * b[j];
    return mod(answer);
}

int support(const Vector& x) {
    return static_cast<int>(std::count_if(x.begin(), x.end(), [](int v) { return v != 0; }));
}

class Span {
    std::set<Vector> vectors{Vector{}};
    BySupport counts{}, after_norm{}, unrestricted{};
    const std::set<Vector>& allowed;
    const Matrix& b;
    std::array<Vector, 4> v{};
    std::array<int, N> generators{};
    Vector preimage{}, point{};
    int rank = 0;

    // Build the image by adjoining original columns and their four nonzero multiples.
    void build() {
        for (int j = 0; j < N; ++j) {
            Vector column{};
            for (int i = 0; i < N; ++i) column[i] = b[i][j];
            if (vectors.contains(column)) continue;
            const auto old = vectors;
            for (const auto& x : old) {
                for (int k = 1; k < 5; ++k) {
                    Vector lifted{};
                    for (int i = 0; i < N; ++i) lifted[i] = mod(x[i] + k * column[i]);
                    vectors.insert(lifted);
                }
            }
            generators[rank++] = j;
            if (rank == 5) return;
        }
    }

    // Retain a preimage by ranging over coefficients on the selected columns.
    void traverse(int depth) {
        if (depth == rank) {
            if (support(point) == 2 && dot(point, point) == 0) {
                std::cerr << "unexpected isotropic support-two vector\n";
                std::exit(1);
            }
            Vector key = point;
            std::sort(key.begin(), key.end());
            if (support(point) == 0 || dot(point, point) != 0) return;
            for (const auto& row : v) if (dot(row, point) != 0) return;
            const bool passes_inverse = rank == 3 || dot(preimage, point) == 0;
            if (passes_inverse) ++unrestricted[support(point)];
            if (!allowed.contains(key)) return;
            ++counts[support(point)];
            if (passes_inverse) ++after_norm[support(point)];
            return;
        }
        int j = generators[depth];
        for (int k = 0; k < 5; ++k) {
            preimage[j] = k;
            traverse(depth + 1);
            for (int i = 0; i < N; ++i) point[i] = mod(point[i] + b[i][j]);
        }
        preimage[j] = 0;
    }

public:
    Span(const std::set<Vector>& allowed_, const Matrix& b_, std::array<Vector, 4> v_)
        : allowed(allowed_), b(b_), v(v_) {}

    int run(BySupport& indexed, BySupport& after, BySupport& all) {
        build();
        if (rank == 5) return rank;
        assert(rank == 3 || rank == 4);
        traverse(0);
        for (int s : {2, 4, 5}) {
            indexed[s] += counts[s];
            after[s] += after_norm[s];
        }
        all = unrestricted;
        return rank;
    }
};

int main() {
    int histogram_count, multiset_count, number;
    std::cin >> histogram_count >> multiset_count >> number;
    assert(histogram_count == 71 && multiset_count == 1400 && number == 24380);
    std::set<Vector> allowed;
    for (int i = 0; i < number; ++i) {
        std::string affine;
        std::cin >> affine;
        assert(affine == "11111");
        Vector key{};
        for (int j = N-5; j < N; ++j) {
            std::string chart;
            std::cin >> chart;
            for (char c : chart) key[j] -= c-'0';
            key[j] = mod(key[j]);
        }
        if (support(key)) {
            std::sort(key.begin(), key.end());
            allowed.insert(key);
        }
    }
    std::array<std::array<BySupport, 2>, 3> indexed{}, after{}, all{};
    std::array<std::array<int, 6>, 3> ranks{};
    int m;
    std::string key;
    while (std::cin >> m >> key) {
        assert(key.size() == 40 && m >= 0 && m <= 2);
        Matrix b{};
        std::array<Vector, 4> v{};
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                std::cin >> b[i][j];
                b[i][j] = mod(b[i][j] - 2*(i == j));
            }
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < N; ++j) v[i][j] = key[N*i+j]-'0';
        BySupport a{}, z{}, u{};
        const int r = Span(allowed, b, v).run(a, z, u);
        ++ranks[m][r];
        if (r > 4) continue;
        for (int s : {2, 4, 5}) {
            indexed[m][r-3][s] += a[s];
            after[m][r-3][s] += z[s];
        }
        for (int s = 1; s <= 10; ++s) all[m][r-3][s] += u[s];
    }
    for (int i = 0; i < 3; ++i)
        std::cout << "ranks " << i << ' ' << ranks[i][3] << ' ' << ranks[i][4] << ' '
                  << ranks[i][5] << '\n';
    for (int i = 0; i < 3; ++i)
        for (int r = 3; r <= 4; ++r)
            for (int s : {2, 4, 5})
                std::cout << i << ' ' << r << ' ' << s << ' ' << indexed[i][r-3][s]
                          << ' ' << after[i][r-3][s] << '\n';
    for (int i = 0; i < 3; ++i)
        for (int r = 3; r <= 4; ++r) {
            std::cout << "unrestricted " << i << ' ' << r;
            for (int s = 1; s <= 10; ++s) std::cout << ' ' << all[i][r-3][s];
            std::cout << '\n';
        }
}
