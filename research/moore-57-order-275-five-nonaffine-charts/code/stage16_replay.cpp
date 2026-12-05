// SPDX-License-Identifier: Apache-2.0
// Check all four-cubic leaf profiles using chart values and packed difference masks.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int prime = 11;
constexpr int width = 11;
constexpr unsigned field = (1u << width) - 1;
constexpr int chart_count = 14641;

using Values = std::array<int, 5>;
using Spectrum = std::array<int, 4>;
using Signature = std::array<int, 3>;
using Bits = std::uint64_t;
struct BinPair { Bits first = 0, second = 0; };
struct Chart { BinPair bins; Signature signature; Spectrum spectrum; };

int mod(int x) { return (x % prime + prime) % prime; }
int cube(int x) { return x * x * x; }

Values powers(int mu) {
    Values q{1};
    for (int i = 1; i < 5; ++i) q[i] = q[i - 1] * mu % prime;
    return q;
}

Values chart_values(int code) {
    Values values{};
    for (int i = 1; i < 5; ++i) {
        values[i] = code % prime;
        code /= prime;
    }
    return values;
}

Spectrum spectrum(const Values& chart, const Values& q) {
    Spectrum result{};
    for (int e = 1; e < 5; ++e) {
        int dot = 0;
        for (int i = 0; i < 5; ++i) dot += chart[i] * q[(25 - e * i) % 5];
        result[e - 1] = dot * 9 % prime; // 9 is the inverse of 5.
    }
    return result;
}

int inverse(int x) {
    for (int y = 1; y < prime; ++y)
        if (mod(x * y) == 1) return y;
    std::abort();
}

unsigned encode(unsigned first, unsigned second) { return first | (second << width); }

std::vector<unsigned char> allowed_masks(const Values& q) {
    // Bit 0 records a completable partial pair. Bit 1 records an exact pair.
    std::vector<unsigned char> allowed(1u << (2 * width), 0);
    for (int code = 0; code < chart_count; ++code) {
        auto b = chart_values(code);
        for (int k = 0; k < prime; ++k) {
            unsigned endpoints[2]{1u << mod((q[1] - 1) * k), 1u << mod((q[2] - 1) * k)};
            for (int h = 1; h <= 2; ++h)
                for (int r = 0; r < 5; ++r)
                    endpoints[h - 1] |= 1u << mod(q[r] * (b[(h - r + 5) % 5] - b[(5 - r) % 5]));
            if (std::popcount(endpoints[0]) != 6 || std::popcount(endpoints[1]) != 6) continue;
            allowed[encode(field ^ endpoints[0], field ^ endpoints[1])] = 2;
        }
    }
    for (unsigned key = 0; key < allowed.size(); ++key) {
        if (!(allowed[key] & 2)) continue;
        for (unsigned subset = key;; subset = (subset - 1) & key) {
            allowed[subset] |= 1;
            if (!subset) break;
        }
    }
    return allowed;
}

bool disjoint(BinPair a, BinPair b) { return !((a.first & b.first) | (a.second & b.second)); }
BinPair combine(BinPair a, BinPair b) { return {a.first | b.first, a.second | b.second}; }

bool passes(BinPair pair, const std::vector<unsigned char>& allowed, unsigned required) {
    for (int slope = 0; slope < 4; ++slope) {
        if (!(allowed[encode(pair.first & field, pair.second & field)] & required)) return false;
        pair.first >>= width;
        pair.second >>= width;
    }
    return true;
}

std::vector<Chart> domain(const Values& q, int a) {
    int inv1 = inverse(q[1] - 1);
    int inv2 = inverse(q[2] - 1);
    std::vector<Chart> result;
    for (int code = 0; code < chart_count; ++code) {
        auto b = chart_values(code);
        auto coefficients = spectrum(b, q);
        if (!coefficients[1] && !coefficients[2] && !coefficients[3]) continue;
        if (a == 1) {
            unsigned first = coefficients[1] ? 1 : coefficients[2] ? 2 : 3;
            if (coefficients[0] || coefficients[first] != 1) continue;
        }
        int sums[4]{};
        BinPair bins;
        for (int h = 1; h <= 2; ++h) {
            Bits& record = (h == 1 ? bins.first : bins.second);
            for (int r = 0; r < 5; ++r) {
                int s = (5 - r) % 5;
                int t = (s + h) % 5;
                int slope = (a * (cube(t) - cube(s)) * (h == 1 ? 1 : 3) % 5 + 5) % 5;
                assert(slope);
                int u = mod(q[r] * (b[t] - b[s]));
                record |= Bits{1} << (width * (slope - 1) + u);
                sums[slope - 1] += (h == 1 ? inv1 : -inv2) * u;
            }
        }
        if (std::popcount(bins.first) != 5 || std::popcount(bins.second) != 5) continue;
        assert(!mod(sums[0] + sums[1] + sums[2] + sums[3]));
        result.push_back({bins, {mod(sums[0]), mod(sums[1]), mod(sums[2])}, coefficients});
    }
    return result;
}

int index(Signature s) { return s[0] + prime * s[1] + prime * prime * s[2]; }

Signature negative_sum(Signature a, Signature b) {
    for (int i = 0; i < 3; ++i) a[i] = mod(-a[i] - b[i]);
    return a;
}

void replay(int mu) {
    const auto q = powers(mu);
    const auto allowed = allowed_masks(q);
    const auto d1 = domain(q, 1);
    const auto d2 = domain(q, 2);
    const auto d3 = domain(q, 3);
    const auto d4 = domain(q, 4);
    std::array<std::vector<const Chart*>, 1331> third{};
    std::uint64_t pairs = 0, triples = 0, terminal = 0, solutions = 0;
    for (const auto& c : d3) third[index(c.signature)].push_back(&c);
    // Opposite coefficients are paired first. Complete the other pair last.
    for (const auto& a : d1) for (const auto& d : d4) {
        if (!disjoint(a.bins, d.bins)) continue;
        auto pair = combine(a.bins, d.bins);
        if (!passes(pair, allowed, 1)) continue;
        auto need = negative_sum(a.signature, d.signature);
        ++pairs;
        for (const auto& b : d2) {
            if (!disjoint(pair, b.bins)) continue;
            auto triplet = combine(pair, b.bins);
            if (!passes(triplet, allowed, 1)) continue;
            ++triples;
            Signature c_signature{};
            for (int j = 0; j < 3; ++j) c_signature[j] = mod(need[j] - b.signature[j]);
            for (const Chart* c : third[index(c_signature)]) {
                if (!disjoint(triplet, c->bins)) continue;
                ++terminal;
                if (!passes(combine(triplet, c->bins), allowed, 2)) continue;
                ++solutions;
                std::cout << "solution " << mu;
                for (const Chart* x : {&a, &b, c, &d})
                    for (int coef : x->spectrum) std::cout << ' ' << coef;
                std::cout << '\n';
            }
        }
    }
    std::cout << "coverage " << mu << ' ' << d1.size() << ' ' << d2.size()
              << ' ' << pairs << ' ' << triples << ' ' << terminal << ' ' << solutions << std::endl;
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int mu = std::atoi(argv[1]);
    if (mu != 3 && mu != 4 && mu != 5 && mu != 9) return 2;
    replay(mu);
}
