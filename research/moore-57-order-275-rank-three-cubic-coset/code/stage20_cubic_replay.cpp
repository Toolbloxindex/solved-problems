// SPDX-License-Identifier: Apache-2.0
// Replay the cubic coset test using explicit column spans and direct chart values.
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>

using Row = std::array<int, 10>;
using Matrix = std::array<Row, 10>;
using Mixed = std::array<Row, 4>;
using Hist = std::array<int, 10>;

int mod(int x) { return (x % 5 + 5) % 5; }

Row add(Row a, const Row& b, int scale) {
    for (int j = 0; j < 10; ++j) a[j] = mod(a[j] + scale * b[j]);
    return a;
}

int dot(const Row& a, const Row& b) {
    int sum = 0;
    for (int j = 0; j < 10; ++j) sum += a[j] * b[j];
    return mod(sum);
}

void adjoin(std::set<Row>& space, const Row& row) {
    if (space.contains(row)) return;
    auto old = space;
    for (const Row& x : old)
        for (int c = 1; c < 5; ++c) space.insert(add(x, row, c));
}

std::array<std::array<Hist, 5>, 5> histograms() {
    std::array<std::array<Hist, 5>, 5> table{};
    for (int a = 0; a < 5; ++a) {
        for (int p = 0; p < 5; ++p) {
            for (int l = 0; l < 5; ++l) {
                if ((a && p) || (!a && (!p || l))) continue;
                auto value = [=](int s) { return mod(s * (l + s * (p + s * a))); };
                int m = 0;
                for (int s = 0; s < 5; ++s) m -= value(s) * value(s);
                auto& hist = table[a][mod(m)];
                hist.fill(0);
                for (int h = 1; h <= 2; ++h)
                    for (int s = 0; s < 5; ++s)
                        ++hist[5 * (h - 1) + mod((value(s + h) - value(s)) * (h == 1 ? 1 : 3))];
            }
        }
    }
    return table;
}

bool root_in_kernel(const Matrix& b, const Row& m, int j, const Row& residue) {
    if (j == 10) return residue == Row{};
    Row col{};
    for (int i = 0; i < 10; ++i) col[i] = b[i][j];
    for (int p = 0; p < 5; ++p)
        if (mod(p * p) == m[j] && root_in_kernel(b, m, j + 1, add(residue, col, p))) return true;
    return false;
}

void scan(int edges, int line, const Matrix& b, const Mixed& v, bool profile_125) {
    for (int k = 0; k < 2 * edges; ++k)
        for (int x : v[k])
            if (x > 2) return;

    std::set<Row> space{Row{}};
    for (int j = 0; j < 10 && space.size() <= 125; ++j) {
        Row column{};
        for (int i = 0; i < 10; ++i) column[i] = b[i][j];
        adjoin(space, column);
    }
    if (space.size() != 125) return;

    auto augmented = space;
    int outside = 0;
    for (const Row& row : v) {
        outside += !space.contains(row);
        adjoin(augmented, row);
        for (const Row& x : b) assert(dot(row, x) == 0);
        for (const Row& x : v) assert(dot(row, x) == 0);
    }
    assert((outside == 0 && augmented.size() == 125) ||
           (outside == 4 && augmented.size() == 625));

    const auto table = histograms();
    for (int order : {2, 3}) {
        const std::array<int, 4> indices{1, order, 4, 5 - order};
        std::array<Row, 5> row_by_index{};
        Row weighted{};
        for (int k = 0; k < 4; ++k) {
            row_by_index[indices[k]] = v[k];
            weighted = add(weighted, v[k], indices[k]);
        }
        std::map<std::array<int, 3>, int> counts;
        for (const Row& x : space) {
            const Row a = add(weighted, x, 1);
            for (const Row& row : b) assert(dot(row, a) == 0);
            for (const Row& row : v) assert(dot(row, a) == 0);
            for (int d = profile_125 ? 0 : 1; d < 5; ++d) {
                for (const Row& y : space) {
                    const Row m = add(add(y, a, 2 * d), row_by_index[d], 2 * d * d);
                    Hist bins{};
                    int cubics = 0;
                    int quadratics = 0;
                    bool ok = true;
                    for (int j = 0; j < 10; ++j) {
                        if (!a[j] && m[j] != 0 && m[j] != 1 && m[j] != 4) {
                            ok = false;
                            break;
                        }
                        cubics += a[j] != 0;
                        quadratics += !a[j] && m[j] != 0;
                        for (int i = 0; i < 10; ++i) bins[i] += table[a[j]][m[j]][i];
                    }
                    if (!ok || cubics + quadratics < 5) continue;
                    for (int i = 0; i < 5; ++i)
                        ok &= bins[i] == bins[i + 5] && bins[i] <= 10 && bins[i] % 5 == 0;
                    if (ok && (cubics || root_in_kernel(b, m, 0, Row{})))
                        ++counts[{d, cubics, quadratics}];
                }
            }
        }
        int total = 0;
        for (const auto& [key, count] : counts) {
            std::cout << edges << ' ' << line << ' ' << order;
            for (int k : key) std::cout << ' ' << k;
            std::cout << ' ' << count << '\n';
            total += count;
        }
        std::cout << edges << ' ' << line << ' ' << order << " total " << total << '\n';
    }
}

int main() {
    std::cout << "edges matrix row1_label delta cubics quadratics moment_pairs\n";
    for (int edges = 0; edges < 3; ++edges) {
        std::ifstream input("data/stage13/all-" + std::to_string(edges) + ".txt");
        assert(input);
        std::string mixed;
        int label;
        int line = 0;
        while (input >> label >> mixed) {
            assert(label == edges && mixed.size() == 40);
            ++line;
            Mixed v{};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 10; ++j) v[i][j] = mixed[10 * i + j] - '0';
            Matrix b{};
            bool profile_125 = true;
            for (int i = 0; i < 10; ++i) {
                for (int j = 0; j < 10; ++j) {
                    int entry;
                    input >> entry;
                    assert(input);
                    if (i == j && entry > 8) profile_125 = false;
                    b[i][j] = mod(entry - 2 * (i == j));
                }
            }
            scan(edges, line, b, v, profile_125);
        }
        assert((line == std::array{45, 50, 39}[edges]));
    }
}
