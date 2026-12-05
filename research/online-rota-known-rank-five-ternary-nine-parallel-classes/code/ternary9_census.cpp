// Enumerate rank-five nine-point ternary hosts by all normalized presentations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Vector = std::array<int, 5>;
using Extra = std::array<int, 4>;
constexpr Vector units{1, 3, 9, 27, 81};
constexpr int tuples = 7160245; // C(116,4)

int encode(const Vector &v) {
    int code = 0;
    for (int i = 0; i < 5; ++i) code += units[i] * v[i];
    return code;
}

int normal(const Vector &v) {
    for (int digit : v) {
        if (digit == 1) return encode(v);
        if (digit == 2) {
            Vector scaled = v;
            for (int &x : scaled) x = 2 * x % 3;
            return encode(scaled);
        }
    }
    return 0;
}

int main() {
    std::array<Vector, 243> vectors{};
    for (int v = 0; v < 243; ++v)
        for (int i = 0; i < 5; ++i) vectors[v][i] = v / units[i] % 3;

    std::vector<int> extras;
    for (int v = 1; v < 243; ++v)
        if (normal(vectors[v]) == v && std::find(units.begin(), units.end(), v) == units.end())
            extras.push_back(v);
    if (extras.size() != 116) throw std::logic_error("wrong number of non-coordinate points");

    // Encode every monomial map (coordinate permutations and sign changes)
    // by its action on the points outside the standard basis.
    std::vector<std::array<std::uint8_t, 243>> maps;
    Vector order{0, 1, 2, 3, 4};
    do {
        for (int signs = 0; signs < 16; ++signs) {
            std::array<std::uint8_t, 243> image{};
            for (int v : extras) {
                Vector out{};
                for (int i = 0; i < 5; ++i) out[i] = vectors[v][order[i]] * (1 + (signs >> i & 1)) % 3;
                image[v] = std::lower_bound(extras.begin(), extras.end(), normal(out)) - extras.begin();
            }
            maps.push_back(image);
        }
    } while (std::next_permutation(order.begin(), order.end()));

    std::array<std::array<int, 5>, 117> choose{};
    for (int n = 0; n <= 116; ++n) {
        choose[n][0] = 1;
        for (int k = 1; k <= std::min(n, 4); ++k)
            choose[n][k] = choose[n - 1][k] + choose[n - 1][k - 1];
    }
    if (choose[116][4] != tuples) throw std::logic_error("tuple count");
    auto index = [&](const Extra &p) {
        return choose[p[0]][1] + choose[p[1]][2] + choose[p[2]][3] + choose[p[3]][4];
    };

    std::vector<bool> covered(tuples);
    int id = 0, total = 0;
    for (int a = 0; a < 116; ++a) for (int b = a + 1; b < 116; ++b)
    for (int c = b + 1; c < 116; ++c) for (int d = c + 1; d < 116; ++d) {
        if (covered[index({a, b, c, d})]) continue;
        const std::array<int, 9> host{1, 3, 9, 27, 81, extras[a], extras[b], extras[c], extras[d]};
        std::vector<int> bases;
        int orbit = 0;
        for (unsigned mask = 1; mask < 512; ++mask) {
            if (std::popcount(mask) != 5) continue;
            Vector basis{};
            Extra rest{};
            int i = 0, j = 0;
            for (int p = 0; p < 9; ++p) {
                if (mask >> p & 1) basis[i++] = host[p];
                else rest[j++] = host[p];
            }
            // Invert the evaluation map by testing all 243 coefficient vectors.
            std::array<int, 243> inverse{};
            inverse.fill(-1);
            bool independent = true;
            for (int coeff = 0; coeff < 243; ++coeff) {
                Vector sum{};
                for (int k = 0; k < 5; ++k)
                    for (int row = 0; row < 5; ++row)
                        sum[row] += vectors[coeff][k] * vectors[basis[k]][row];
                for (int &x : sum) x %= 3;
                int &entry = inverse[encode(sum)];
                if (entry >= 0) {
                    independent = false;
                    break;
                }
                entry = normal(vectors[coeff]);
            }
            if (!independent) continue;
            bases.push_back(mask);
            for (int &v : rest) v = inverse[v];
            for (const auto &image : maps) {
                Extra key{image[rest[0]], image[rest[1]], image[rest[2]], image[rest[3]]};
                std::sort(key.begin(), key.end());
                const int code = index(key);
                if (!covered[code]) {
                    covered[code] = true;
                    ++orbit;
                }
            }
        }
        total += orbit;
        std::cout << id++ << " 9 " << bases.size();
        for (int bmask : bases) std::cout << ' ' << bmask;
        for (int point : host) std::cout << ' ' << point;
        std::cout << ' ' << orbit << '\n';
    }
    if (total != tuples) throw std::logic_error("incomplete coverage");
    std::cerr << id << " hosts, " << total << " normalized presentations\n";
}
