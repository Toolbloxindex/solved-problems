// SPDX-License-Identifier: Apache-2.0
// Exhaust the leaf-difference equations when each cubic chart has one higher Fourier term.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

namespace {
using Mask = unsigned;
constexpr Mask field_mask = (1 << 11) - 1;
using Bins = std::array<Mask, 8>;
struct Chart {
    int exponent, amplitude, linear;
    Bins bins;
};

int mod(int x, int p) { return (x % p + p) % p; }
int cube(int x) { return x * x * x; }
int pow5(int mu, int r) {
    int x = 1;
    for (r = mod(r, 5); r; --r) x = x * mu % 11;
    return x;
}
unsigned key(Mask a, Mask b) { return (a << 11) | b; }
Mask shift(Mask a, int offset) {
    offset = mod(offset, 11);
    return ((a << offset) | (a >> (11-offset))) & field_mask;
}

// A lookup entry records all anchors of the single affine chart in a bin.
std::unordered_map<unsigned, Mask> complement_masks(int mu) {
    std::unordered_map<unsigned, Mask> result;
    for (int n = 0; n < 14641; ++n) {
        std::array<int, 5> b{};
        int digits = n;
        for (int s = 1; s < 5; ++s, digits /= 11) b[s] = digits % 11;
        std::array<Mask, 2> affine{};
        for (int h = 1; h <= 2; ++h)
            for (int s = 0; s < 5; ++s)
                affine[h-1] |= 1u << mod(pow5(mu, -s) * (b[(s+h)%5] - b[s]), 11);
        if (std::popcount(affine[0]) != 5 || std::popcount(affine[1]) != 5 ||
            ((affine[0] | affine[1]) & 1u)) continue;
        for (int k = 0; k < 11; ++k) {
            Mask h1 = shift(field_mask ^ 1u ^ affine[0], k * (mu-1));
            Mask h2 = shift(field_mask ^ 1u ^ affine[1], k * (mu*mu-1));
            result[key(h1,h2)] |= 1u << k;
        }
    }
    return result;
}

std::vector<Chart> chart_domain(int mu, int a) {
    std::vector<Chart> result;
    for (int e = 2; e <= 4; ++e)
        for (int b = 1; b <= (a == 1 ? 1 : 10); ++b)
            for (int k = 0; k <= (a == 1 ? 0 : 10); ++k) {
                Chart chart{e, b, k, {}};
                for (int h = 1; h <= 2; ++h)
                    for (int s = 0; s < 5; ++s) {
                        int d = mod(a * (cube(s+h)-cube(s)) * (h==1 ? 1 : 3), 5);
                        assert(d);
                        int u = k*(pow5(mu,h)-1) + b*(pow5(mu,e*h)-1)*pow5(mu,(e-1)*s);
                        chart.bins[4*(h-1)+d-1] |= 1u << mod(u, 11);
                    }
                int size = 0;
                for (Mask word : chart.bins) size += std::popcount(word);
                assert(size == 10);
                result.push_back(chart);
            }
    return result;
}

bool join(const Bins& a, const Bins& b, Bins& out) {
    for (std::size_t j = 0; j < a.size(); ++j) {
        if (a[j] & b[j]) return false;
        out[j] = a[j] | b[j];
    }
    return true;
}

void classify(int mu) {
    auto completions = complement_masks(mu);
    std::array<std::vector<Chart>, 4> domains;
    for (int a = 1; a <= 4; ++a) domains[a-1] = chart_domain(mu,a);
    std::array<Chart,4> selected{};
    std::array<std::uint64_t,5> trials{1};
    std::uint64_t completed = 0;
    auto search = [&](auto&& recurse, int depth, const Bins& bins) -> void {
        if (depth == 4) {
            std::array<Mask, 4> anchors{};
            for (int d = 0; d < 4; ++d) {
                const auto found = completions.find(key(bins[d],bins[d+4]));
                if (found == completions.end()) return;
                anchors[d] = found->second;
            }
            ++completed;
            std::cout << "solution " << mu;
            for (const Chart& a : selected)
                std::cout << ' ' << a.exponent << ' ' << a.amplitude << ' ' << a.linear;
            for (Mask mask : anchors) std::cout << ' ' << mask;
            std::cout << '\n';
            return;
        }
        for (const Chart& a : domains[depth]) {
            Bins next{};
            if (!join(bins,a.bins,next)) continue;
            selected[depth] = a;
            ++trials[depth+1];
            recurse(recurse, depth+1, next);
        }
    };
    search(search,0,Bins{});
    std::cout << "coverage " << mu << ' ' << completions.size() << ' ' << completed;
    for (auto count : trials) std::cout << ' ' << count;
    std::cout << '\n';
}
} // namespace

int main() {
    for (int mu : {3,4,5,9}) classify(mu);
}
