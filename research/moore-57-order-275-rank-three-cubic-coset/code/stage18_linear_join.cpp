// SPDX-License-Identifier: Apache-2.0
// Linear equality and forced-collision tests for the two-edge, degree <= 3 pilot.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

constexpr int dimension = 44; // Four nonconstant values per moving chart and four anchors.
using Form = std::array<unsigned char, dimension>;
using Pencil = std::array<std::vector<Form>, 10>;
using Chart = std::array<int, 3>;
using Charts = std::array<Chart, 10>;
using Moving = std::array<std::array<int, 10>, 10>;
using Mixed = std::array<std::array<int, 10>, 4>;

constexpr int mod(int x) { return (x % 11 + 11) % 11; }
constexpr int mod5(int x) { return (x % 5 + 5) % 5; }

void add(Form& a, const Form& b, int c) {
    for (int j = 0; j < dimension; ++j) a[j] = mod(a[j] + c * b[j]);
}

class Basis {
    std::array<Form, dimension> rows{};
    int size_ = 0;

public:
    Form reduce(Form f) const {
        for (int i = 0; i < dimension; ++i) {
            if (!f[i] || !rows[i][i]) continue;
            const int factor = f[i];
            for (int j = i; j < dimension; ++j)
                f[j] = mod(f[j] - factor * rows[i][j]);
        }
        return f;
    }

    void insert(Form f) {
        f = reduce(f);
        for (int i = 0; i < dimension; ++i) {
            if (!f[i]) continue;
            int inverse = 1;
            while (mod(f[i] * inverse) != 1) ++inverse;
            for (int j = i; j < dimension; ++j) f[j] = mod(f[j] * inverse);
            rows[i] = f;
            ++size_;
            break;
        }
    }

    int size() const { return size_; }
};

struct Matrix {
    Moving c{};
    Mixed v{};
};

Form value(int chart, int s) {
    Form f{};
    s = mod5(s);
    if (s != 0) f[4 * chart + s - 1] = 1;
    return f;
}

Form anchor(int i) {
    Form f{};
    f[40+i] = 1;
    return f;
}

std::array<int, 5> powers(int mu) {
    std::array<int, 5> out{1};
    for (int i = 1; i < 5; ++i) out[i] = mod(mu * out[i-1]);
    return out;
}

Pencil endpoints(const Charts& charts, int order, const std::array<int, 5>& pow) {
    Pencil bins;
    std::array<int, 4> index{1, order, 4, 5-order};
    for (int h = 1; h <= 2; ++h) {
        bins[5*(h-1)].push_back(Form{});
        for (int i = 0; i < 4; ++i) {
            Form f{};
            add(f, anchor(i), pow[h] - 1);
            bins[5*(h-1) + index[i]].push_back(f);
        }
        for (int j = 0; j < 10; ++j) {
            const auto [l, b, a] = charts[j];
            auto central = [=](int s) { return mod5(s * (l + s * (b + s*a))); };
            for (int s = 0; s < 5; ++s) {
                int d = mod5((central(s+h)-central(s))*(h == 1 ? 1 : 3));
                Form f{};
                add(f, value(j,s+h), pow[mod5(-s)]);
                add(f, value(j,s), -pow[mod5(-s)]);
                bins[5*(h-1) + d].push_back(f);
            }
        }
    }
    for (const auto& bin : bins) assert(bin.size() == 11);
    return bins;
}

Basis leaf_equations(const Pencil& bins) {
    Basis basis;
    for (const auto& bin : bins) {
        Form sum{};
        for (const auto& f : bin) add(sum, f, 1);
        basis.insert(sum);
    }
    return basis;
}

void orbit_equations(Basis& basis, const Matrix& data, const std::array<int, 5>& pow) {
    std::array<Form, 10> beta{};
    for (int j = 0; j < 10; ++j)
        for (int s = 1; s < 5; ++s) add(beta[j], value(j,s), 9 * pow[mod5(-s)]);
    const int rho = mod(1 + pow[2] + pow[3]);
    for (int i = 0; i < 4; ++i) {
        Form f{};
        add(f, anchor(i), 2 + rho);
        add(f, anchor(i ^ 1), 5);
        for (int j = 0; j < 10; ++j) add(f, beta[j], 5 * data.v[i][j]);
        basis.insert(f);
    }
    for (int i = 0; i < 10; ++i) {
        Form f{};
        add(f, beta[i], rho);
        for (int j = 0; j < 10; ++j) add(f, beta[j], data.c[i][j]);
        for (int j = 0; j < 4; ++j) add(f, anchor(j), data.v[j][i]);
        basis.insert(f);
    }
}

bool forced_collision(const Pencil& bins, const Basis& basis) {
    for (const auto& bin : bins) {
        std::array<Form, 11> reduced{};
        std::transform(bin.begin(), bin.end(), reduced.begin(), [&](const Form& f) {
            return basis.reduce(f);
        });
        std::sort(reduced.begin(), reduced.end());
        if (std::adjacent_find(reduced.begin(), reduced.end()) != reduced.end()) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    std::ifstream input(argv[1]);
    assert(input);
    std::vector<Matrix> matrices(1);
    int matching;
    std::string mixed;
    while (input >> matching >> mixed) {
        assert(matching == 2 && mixed.size() == 40);
        Matrix data;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 10; ++j) data.v[i][j] = mixed[10*i+j] - '0';
        for (auto& row : data.c) for (int& x : row) input >> x;
        matrices.push_back(data);
    }
    assert(matrices.size() == 40);
    std::map<std::array<int, 5>, std::uint64_t> totals;
    int line, order;
    while (std::cin >> line >> order) {
        assert(line >= 1 && line <= 39 && (order == 2 || order == 3));
        Charts charts{};
        for (auto& p : charts) for (int& a : p) std::cin >> a;
        int cubic_count = std::count_if(charts.begin(), charts.end(), [](const Chart& a) {
            return a[2] != 0;
        });
        for (int mu : {3, 4, 5, 9}) {
            const auto pow = powers(mu);
            auto bins = endpoints(charts, order, pow);
            auto basis = leaf_equations(bins);
            const int leaf = basis.size();
            const bool before = forced_collision(bins, basis);
            orbit_equations(basis, matrices[line], pow);
            const bool after = forced_collision(bins, basis);
            assert(!before || after);
            ++totals[{mu, cubic_count, leaf, basis.size(), (before ? 2 : 0) + after}];
        }
    }
    std::cout << "mu cubics leaf_rank joint_rank collision_code count\n";
    for (const auto& [key, count] : totals) {
        for (int x : key) std::cout << x << ' ';
        std::cout << count << '\n';
    }
}
