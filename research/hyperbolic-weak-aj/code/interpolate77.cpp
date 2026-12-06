// Minimal-degree simultaneous rational interpolation over F_65537.
// A training fit is evidence only until it has an independent annihilation proof.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Field = std::uint32_t;
using Poly = std::vector<Field>;
struct BasisRow { std::vector<Poly> entries; int degree; };
#ifndef JONES_PRIME
#define JONES_PRIME 65537
#endif
constexpr Field prime = JONES_PRIME;

Field multiply(Field a, Field b) { return std::uint64_t(a) * b % prime; }
Field subtract(Field a, Field b) { return (a + prime - b) % prime; }
Field power(Field a, unsigned exponent) {
    Field result = 1;
    for (; exponent; exponent >>= 1, a = multiply(a, a)) {
        if (exponent & 1) result = multiply(result, a);
    }
    return result;
}

Field discrepancy(const BasisRow& row, Field point, const Field* colors) {
    std::uint64_t sum = 0;
    for (std::size_t j = 0; j < row.entries.size(); ++j) {
        Field value = 0;
        for (auto k = row.entries[j].rbegin(); k != row.entries[j].rend(); ++k) {
            value = (multiply(value, point) + *k) % prime;
        }
        sum += std::uint64_t(value) * colors[j];
    }
    return sum % prime;
}

std::vector<BasisRow> interpolate(int order, const Poly& points, const Poly& colors, int training) {
    int terms = order+1;
    std::vector<BasisRow> basis(terms, {std::vector<Poly>(terms, Poly(1, 0)), 0});
    for (int j = 0; j < terms; ++j) basis[j].entries[j][0] = 1;
    Poly residuals(terms);
    for (int n = 1; n <= training; ++n) {
        int pivot = -1;
        for (int i = 0; i < terms; ++i) {
            residuals[i] = discrepancy(basis[i], points[n], &colors[n]);
            // Leading position i breaks ties in increasing order.
            if (residuals[i] && (pivot == -1 || basis[i].degree < basis[pivot].degree)) pivot = i;
        }
        if (pivot == -1) continue;
        auto& lead = basis[pivot];
        Field inverse = power(residuals[pivot], prime-2);
        for (int i = 0; i < terms; ++i) {
            if (i == pivot || !residuals[i]) continue;
            Field scale = multiply(residuals[i], inverse);
            for (int j = 0; j < terms; ++j) {
                for (int k = 0; k <= lead.degree; ++k) {
                    basis[i].entries[j][k] = subtract(basis[i].entries[j][k],
                                                       multiply(scale, lead.entries[j][k]));
                }
            }
        }
        for (auto& entry : lead.entries) {
            entry.push_back(0);
            for (int k = lead.degree+1; k >= 1; --k) {
                entry[k] = subtract(entry[k-1], multiply(points[n], entry[k]));
            }
            entry[0] = subtract(0, multiply(points[n], entry[0]));
        }
        ++lead.degree;
    }
    return basis;
}

int main(int argc, char** argv) {
    try {
        if (argc != 6 && argc != 7) throw std::runtime_error("usage: interpolate77 A meridian_power order training holdout");
        int base = std::stoi(argv[1]), meridian_power = std::stoi(argv[2]), order = std::stoi(argv[3]);
        int training = std::stoi(argv[4]), holdout = std::stoi(argv[5]);
        if (base < 1 || base >= int(prime) || (meridian_power != 2 && meridian_power != 4)
                || order < 0 || order > 11 || training < 1 || holdout < 1 || training+holdout > 8000) {
            throw std::runtime_error("invalid parameters");
        }
        bool coefficients = argc == 7 && std::string(argv[6]) == "coefficients";
        if (argc == 7 && !coefficients) throw std::runtime_error("unknown output mode");
        Poly colors(training + holdout + order + 1), points(colors.size(), 1);
        Field step = power(base, prime-1-meridian_power);
        for (std::size_t n = 1; n < colors.size(); ++n) {
            if (!(std::cin >> colors[n]) || colors[n] >= prime) throw std::runtime_error("bad Jones input");
            points[n] = multiply(points[n-1], step);
        }
        auto basis = interpolate(order, points, colors, training);
        std::cout << "{\"A\":" << base << ",\"meridian_power\":" << meridian_power
                  << ",\"order\":" << order << ",\"training\":" << training
                  << ",\"holdout\":" << holdout << ",\"basis\":[";
        for (int i = 0; i <= order; ++i) {
            int errors = 0;
            for (int n = 1; n <= training+holdout; ++n) {
                if (!discrepancy(basis[i], points[n], &colors[n])) continue;
                if (n <= training) throw std::runtime_error("basis row fails its own training window");
                ++errors;
            }
            if (i) std::cout << ',';
            std::cout << "{\"degree\":" << basis[i].degree << ",\"holdout_errors\":" << errors;
            if (coefficients && !errors) {
                std::cout << ",\"entries\":[";
                Field normalization = power(basis[i].entries[i].back(), prime-2);
                for (int j = 0; j <= order; ++j) {
                    if (j) std::cout << ',';
                    std::cout << '[';
                    for (int k = 0; k <= basis[i].degree; ++k) {
                        if (k) std::cout << ',';
                        std::cout << multiply(basis[i].entries[j][k], normalization);
                    }
                    std::cout << ']';
                }
                std::cout << ']';
            }
            std::cout << '}';
        }
        std::cout << "]}\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
