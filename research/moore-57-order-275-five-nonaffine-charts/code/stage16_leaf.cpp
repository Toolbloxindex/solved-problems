// SPDX-License-Identifier: Apache-2.0
// Exact leaf-difference enumeration in Fourier coordinates, partitioned by mode support.
#include <array>
#include <cassert>
#include <cstdlib>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

namespace {
using Mask = unsigned;
using Bins = std::array<Mask, 8>;
using Spectrum = std::array<int, 4>;
using Signature = std::array<int, 4>;
using Option = std::array<int, 5>; // Anchor, then the four Fourier coefficients.
using Lookup = std::map<unsigned, std::set<Option>>;
constexpr Mask FIELD = (1u << 11) - 1;
constexpr int SIGNATURE_COUNT = 1331;

int mod(int x, int p) { return (x % p + p) % p; }

struct LeafTest {
    std::array<int, 5> q;

    explicit LeafTest(int mu) : q{1, mu} {
        for (int s = 2; s < 5; ++s) q[s] = q[s - 1] * mu % 11;
    }

    int power(int n) const { return q[mod(n, 5)]; }

    int difference(const Spectrum& coefficients, int h, int s) const {
        int value = 0;
        for (int e = 1; e <= 4; ++e)
            value += coefficients[e - 1] * (power(e * h) - 1) * power((e - 1) * s);
        return mod(value, 11);
    }

    Lookup singleton_lookup() const {
        Lookup lookup;
        for (int b = 0; b < 14641; ++b) {
            Spectrum coefficients = decode(b);
            std::array<Mask, 2> required{};
            for (int h = 1; h <= 2; ++h)
                for (int s = 0; s < 5; ++s)
                    required[h - 1] |= 1u << difference(coefficients, h, s);
            if (std::popcount(required[0]) != 5 || std::popcount(required[1]) != 5 ||
                ((required[0] | required[1]) & 1u)) continue;
            for (int k = 0; k < 11; ++k)
                lookup[key(shift(FIELD ^ 1u ^ required[0], k * (q[1] - 1)),
                           shift(FIELD ^ 1u ^ required[1], k * (q[2] - 1)))]
                    .insert({k, (coefficients[0] + k) % 11,
                             coefficients[1], coefficients[2], coefficients[3]});
        }
        return lookup;
    }

    static Spectrum decode(int n) {
        Spectrum result{};
        for (int& x : result) {
            x = n % 11;
            n /= 11;
        }
        return result;
    }

    static unsigned key(Mask a, Mask b) { return (a << 11) | b; }

    static Mask shift(Mask a, int n) {
        n = mod(n, 11);
        return ((a << n) | (a >> (11 - n))) & FIELD;
    }
};

struct Chart {
    Spectrum coefficients;
    Bins bins{};
    Signature signature{};
};

int cube(int n) { return n * n * n; }

std::vector<Chart> chart_domain(const LeafTest& test, int a, bool rich, bool normalize) {
    std::vector<Chart> domain;
    const auto inverse = [](int x) {
        for (int y = 1; y < 11; ++y)
            if (mod(x * y, 11) == 1) return y;
        std::abort();
    };
    for (int n = 0; n < 14641; ++n) {
        auto coefficients = LeafTest::decode(n);
        int higher = 0;
        for (int e = 1; e < 4; ++e) higher += coefficients[e] != 0;
        if ((rich && higher < 2) || (!rich && higher != 1)) continue;
        if (normalize) {
            int e = 1;
            while (!coefficients[e]) ++e;
            if (coefficients[0] || coefficients[e] != 1) continue;
        }
        Chart c{coefficients};
        bool valid = true;
        for (int h = 1; h <= 2; ++h) {
            int scale = (h == 1 ? 1 : -1) * inverse(test.power(h) - 1);
            for (int s = 0; s < 5; ++s) {
                int d = mod(a * (cube(s + h) - cube(s)) * (h == 1 ? 1 : 3), 5) - 1;
                if (d < 0) std::abort();
                int value = test.difference(coefficients, h, s);
                auto& bin = c.bins[4 * (h - 1) + d];
                if (bin & (1u << value)) valid = false;
                bin |= 1u << value;
                c.signature[d] = mod(c.signature[d] + scale * value, 11);
            }
        }
        if (valid) domain.push_back(c);
    }
    return domain;
}

bool join(const Bins& a, const Bins& b, Bins& out) {
    for (std::size_t j = 0; j < a.size(); ++j) {
        if (a[j] & b[j]) return false;
        out[j] = a[j] | b[j];
    }
    return true;
}

int signature_index(const Signature& s) {
    assert(mod(s[0] + s[1] + s[2] + s[3], 11) == 0);
    return s[0] + 11 * s[1] + 121 * s[2];
}

void classify(int mu, int higher_count) {
    LeafTest test(mu);
    const auto lookup = test.singleton_lookup();
    std::vector<const std::set<Option>*> mask_table(1u << 22, nullptr);
    for (const auto& [key, options] : lookup) mask_table[key] = &options;
    for (unsigned rich_mask = 0; rich_mask < 16; ++rich_mask) {
        if (std::popcount(rich_mask) != higher_count) continue;
        std::array<int, 4> order{};
        int next = 0;
        for (int a = 0; a < 4; ++a)
            if (!(rich_mask & (1u << a))) order[next++] = a;
        for (int a = 0; a < 4; ++a)
            if (rich_mask & (1u << a)) order[next++] = a;
        std::array<std::vector<Chart>, 4> domains;
        for (int j = 0; j < 4; ++j)
            domains[j] = chart_domain(test, order[j] + 1, rich_mask & (1u << order[j]), j == 0);
        std::array<std::vector<const Chart*>, SIGNATURE_COUNT> by_signature;
        for (const auto& chart : domains[3])
            by_signature[signature_index(chart.signature)].push_back(&chart);
        std::uint64_t partial = 0, signature_pass = 0, disjoint = 0, complete = 0;
        for (const auto& a : domains[0]) for (const auto& b : domains[1]) {
            Bins pair;
            if (!join(a.bins, b.bins, pair)) continue;
            for (const auto& c : domains[2]) {
                Bins triple;
                if (!join(pair, c.bins, triple)) continue;
                ++partial;
                Signature target{};
                for (int d = 0; d < 4; ++d)
                    target[d] = mod(-a.signature[d] - b.signature[d] - c.signature[d], 11);
                for (const Chart* last : by_signature[signature_index(target)]) {
                    ++signature_pass;
                    Bins bins;
                    if (!join(triple, last->bins, bins)) continue;
                    ++disjoint;
                    std::array<const std::set<Option>*, 4> matches{};
                    for (int d = 0; d < 4; ++d) {
                        auto match = mask_table[LeafTest::key(bins[d], bins[d + 4])];
                        if (!match) break;
                        matches[d] = match;
                    }
                    if (!matches[3]) continue;
                    ++complete;
                    std::array<const Chart*, 4> indexed{};
                    indexed[order[0]] = &a;
                    indexed[order[1]] = &b;
                    indexed[order[2]] = &c;
                    indexed[order[3]] = last;
                    std::cout << "solution " << mu << ' ' << rich_mask;
                    for (const auto* chart : indexed)
                        for (int coef : chart->coefficients) std::cout << ' ' << coef;
                    for (const auto* options : matches) {
                        std::cout << ' ' << options->size();
                        for (const auto& option : *options)
                            for (int coef : option) std::cout << ' ' << coef;
                    }
                    std::cout << '\n';
                }
            }
        }
        std::cout << "coverage " << mu << ' ' << rich_mask << ' ' << lookup.size()
                  << ' ' << domains[3].size() << ' ' << partial << ' ' << signature_pass
                  << ' ' << disjoint << ' ' << complete << '\n';
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int count = std::atoi(argv[1]);
    if (count < 0 || count > 4) return 2;
    for (int mu : {3, 4, 5, 9}) classify(mu, count);
}
