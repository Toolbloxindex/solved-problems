// SPDX-License-Identifier: Apache-2.0
// Independent span and normalized chart replay of the rank-four tests.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using Row = std::array<int, 10>;
using Matrix = std::array<Row, 10>;
using Mixed = std::array<Row, 4>;
using Space = std::map<Row, Row>;
using Histogram = std::array<int, 5>;

int mod(int x) { return (x % 5 + 5) % 5; }

Row add(Row a, const Row& b, int scale) {
    for (int i = 0; i < 10; ++i) a[i] = mod(a[i] + scale*b[i]);
    return a;
}

int dot(const Row& a, const Row& b) {
    int sum = 0;
    for (int i = 0; i < 10; ++i) sum += a[i]*b[i];
    return mod(sum);
}

Space column_span(const Matrix& b) {
    Space span{{Row{}, Row{}}};
    for (int j = 0; j < 10; ++j) {
        Row column{};
        for (int i = 0; i < 10; ++i) column[i] = b[i][j];
        if (span.contains(column)) continue;
        if (span.size() >= 625) return {};  // Rank > 4.
        const auto old = span;
        for (const auto& [x, u] : old) {
            for (int c = 1; c < 5; ++c) {
                Row lift = u;
                lift[j] = mod(lift[j]+c);
                assert(span.emplace(add(x, column, c), lift).second);
            }
        }
    }
    return span;
}

struct Input {
    int edges, line, diag;
    Matrix b;
    Mixed v;
    Space span;
};

struct Profile {
    bool allowed = false;
    std::array<Histogram, 2> hist{};
};

using Profiles = std::array<std::array<Profile, 5>, 5>;

Profiles profiles() {
    Profiles out{};
    // Build the inverse lookup from actual normalized polynomials to (a,m).
    for (int a = 0; a < 5; ++a) {
        for (int p = 0; p < (a == 0 ? 5 : 1); ++p) {
            for (int l = 0; l < (a == 0 ? 1 : 5); ++l) {
                const auto f = [=](int s) { return mod(s*(l+s*(p+s*a))); };
                int m = 0;
                for (int s = 0; s < 5; ++s) m -= f(s)*f(s);
                Profile profile;
                profile.allowed = true;
                if (a || p) {
                    for (int h = 1; h <= 2; ++h)
                        for (int s = 0; s < 5; ++s)
                            ++profile.hist[h-1][mod((f(s+h)-f(s))*(h == 1 ? 1 : 3))];
                }
                auto& slot = out[a][mod(m)];
                if (slot.allowed) assert(slot.hist == profile.hist);
                slot = profile;
            }
        }
    }
    return out;
}

bool root_in_kernel(const Row& m, const Matrix& b, Row& p, int j) {
    if (j == 10) return std::all_of(b.begin(), b.end(), [&](const Row& x) {return dot(x,p) == 0;});
    for (int r = 0; r < 5; ++r) {
        if (mod(r*r) != m[j]) continue;
        p[j] = r;
        if (root_in_kernel(m,b,p,j+1)) return true;
    }
    return false;
}

std::vector<Input> inputs() {
    std::vector<Input> retained;
    for (int edges = 0; edges <= 2; ++edges) {
        std::ifstream in("data/stage13/all-"+std::to_string(edges)+".txt");
        assert(in);
        int matching, line = 0;
        std::string mixed;
        while (in >> matching >> mixed) {
            ++line;
            assert(matching == edges && mixed.size() == 40);
            Input data{edges,line,0,{},{},{}};
            for (int j = 0; j < 10; ++j) {
                for (int k = 0; k < 10; ++k) {
                    int x;
                    in >> x;
                    assert(in);
                    data.b[j][k] = mod(x-2*(j == k));
                    if (j == k) data.diag = std::max(data.diag,x);
                }
            }
            bool cap = true;
            for (int j = 0; j < 4; ++j) {
                for (int k = 0; k < 10; ++k) {
                    int x = mixed[10*j+k]-'0';
                    if (j < 2*edges && x > 2) cap = false;
                    data.v[j][k] = x;
                }
            }
            if (!cap) continue;
            data.span = column_span(data.b);
            if (data.span.size() == 625) retained.push_back(std::move(data));
        }
        assert((line == std::array{45,50,39}[edges]));
    }
    return retained;
}

std::array<int, 5> keys(const Input& data, const Profiles& profiles, Row a, Row m,
                        std::array<int,4> labels) {
    int nc = 0, nq = 0;
    std::array<Histogram, 2> sums{};
    for (int j = 0; j < 10; ++j) {
        const auto& opt = profiles[a[j]][m[j]];
        if (!opt.allowed) return {};
        nc += (a[j] != 0);
        nq += (a[j] == 0 && m[j] != 0);
        for (int h = 0; h < 2; ++h)
            for (int d = 0; d < 5; ++d) sums[h][d] += opt.hist[h][d];
    }
    if (nc+nq < 5 || sums[0] != sums[1]) return {};
    for (int d : sums[0]) if (d != 0 && d != 5 && d != 10) return {};
    Row p{};
    if (nc == 0 && !root_in_kernel(m,data.b,p,0)) return {};
    int before = data.diag <= 8 && dot(m,data.span.at(m)) == 4;
    int later = 0;
    unsigned zero_rows = 0;
    for (int j = 0; j < 4; ++j) {
        int d = labels[j];
        Row shifted = add(add(m,a,-2*d),data.v[j],-2*d*d);
        if (dot(shifted,data.span.at(shifted)) == 0) {
            ++later;
            zero_rows |= 1U << j;
        }
    }
    if (nc == 0) {
        assert(nq == 5 && before == (data.edges == 2) && later == 2);
        const int square = *std::max_element(m.begin(), m.end());
        assert(std::all_of(m.begin(), m.end(), [&](int x) {return x == 0 || x == square;}));
        if (data.edges == 2) assert(zero_rows == 3 || zero_rows == 12);
    }
    return {labels[1],nc,nq,before,later};
}

int main() {
    const auto data = inputs();
    const auto chart = profiles();
    std::cout << "edges matrix row1_label mixed_pass all_rows_in_image\n";
    std::vector<std::pair<const Input*, std::array<int,4>>> accepted;
    for (const auto& i : data) {
        const bool all = std::all_of(i.v.begin(), i.v.end(), [&](const auto& v) {return i.span.contains(v);});
        for (int k : {2,3}) {
            std::array<int,4> labels{1,k,4,5-k};
            bool passes = true;
            for (int j = 1; j < 4; ++j)
                passes &= i.span.contains(add(i.v[0],i.v[j],-labels[j]));
            std::cout << i.edges << ' ' << i.line << ' ' << k << ' ' << passes << ' ' << all << '\n';
            if (passes) {
                assert(all);
                accepted.emplace_back(&i,labels);
            }
        }
    }
    std::cout << "edges matrix row1_label cubics quadratics profile_125 profile_85 chart_pairs\n";
    for (const auto& [input, labels] : accepted) {
        std::map<std::array<int, 5>, int> counts;
        for (const auto& [a, a_lift] : input->span) {
            for (const auto& [m, m_lift] : input->span) {
                const auto k = keys(*input, chart, a, m, labels);
                if (k[0]) ++counts[k];
            }
        }
        for (const auto& [k, n] : counts) {
            std::cout << input->edges << ' ' << input->line;
            for (int c : k) std::cout << ' ' << c;
            std::cout << ' ' << n << '\n';
        }
    }
}
