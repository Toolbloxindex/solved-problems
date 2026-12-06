// A nonzero modular determinant certifies a nonzero Laurent-polynomial minor.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Field = std::uint32_t;
constexpr Field prime = 65537;

Field multiply(Field a, Field b) { return std::uint64_t(a) * b % prime; }
Field subtract(Field a, Field b) { return (a + prime - b) % prime; }

Field power(Field a, unsigned exponent) {
    Field result = 1;
    for (; exponent; exponent >>= 1, a = multiply(a, a)) {
        if (exponent & 1) result = multiply(result, a);
    }
    return result;
}

int main(int argc, char** argv) {
    try {
        if (argc != 6) throw std::runtime_error("usage: recurrence_rank77 A meridian_power order span start");
        int base = std::stoi(argv[1]), meridian_power = std::stoi(argv[2]);
        int order = std::stoi(argv[3]), span = std::stoi(argv[4]), start = std::stoi(argv[5]);
        if (base < 1 || base >= int(prime) || (meridian_power != 2 && meridian_power != 4)
                || order < 0 || order > 11 || span < 0 || span > 1000 || start < 1) {
            throw std::runtime_error("invalid parameters");
        }
        int columns = (order + 1) * (span + 1);
        std::vector<Field> jones(start + columns + order);
        for (std::size_t n = 1; n < jones.size(); ++n) {
            if (!(std::cin >> jones[n]) || jones[n] >= prime) {
                throw std::runtime_error("missing or malformed Jones input");
            }
        }
        std::vector<std::vector<Field>> matrix(columns, std::vector<Field>(columns));
        Field color_step = power(base, prime - 1 - meridian_power);
        Field color_point = power(color_step, start);
        for (int row = 0; row < columns; ++row) {
            Field monomial = 1;
            for (int e = 0; e <= span; ++e) {
                for (int shift = 0; shift <= order; ++shift) {
                    matrix[row][shift * (span+1) + e] = multiply(jones[row+start+shift], monomial);
                }
                monomial = multiply(monomial, color_point);
            }
            color_point = multiply(color_point, color_step);
        }
        Field determinant = 1;
        int rank = 0;
        for (int col = 0; col < columns; ++col) {
            int pivot = rank;
            while (pivot < columns && !matrix[pivot][col]) ++pivot;
            if (pivot == columns) continue;
            if (pivot != rank) {
                std::swap(matrix[pivot], matrix[rank]);
                determinant = subtract(0, determinant);
            }
            Field value = matrix[rank][col];
            determinant = multiply(determinant, value);
            Field reciprocal = power(value, prime-2);
            for (int i = rank+1; i < columns; ++i) {
                Field scale = multiply(matrix[i][col], reciprocal);
                if (!scale) continue;
                for (int j = col+1; j < columns; ++j) {
                    matrix[i][j] = subtract(matrix[i][j], multiply(scale, matrix[rank][j]));
                }
            }
            ++rank;
        }
        if (rank != columns) determinant = 0;
        std::cout << "{\"A\":" << base << ",\"meridian_power\":" << meridian_power
                  << ",\"order\":" << order << ",\"span\":" << span << ",\"start\":" << start
                  << ",\"columns\":" << columns << ",\"rank\":" << rank
                  << ",\"determinant\":" << determinant << "}\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
