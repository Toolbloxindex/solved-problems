// Exact finite-field evaluation of reduced colored Jones via the rational 4-plat.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Field = std::uint32_t;
using Vector = std::vector<Field>;
using Wide = std::uint64_t;
#ifndef JONES_PRIME
#define JONES_PRIME 65537
#endif
constexpr Field prime = JONES_PRIME;

Field add(Field a, Field b) { return (a + b) % prime; }
Field subtract(Field a, Field b) { return (a + prime - b) % prime; }
Field multiply(Field a, Field b) { return Wide(a) * b % prime; }
Field sign(Field a, int parity) { return parity % 2 ? subtract(0, a) : a; }

Field power(Field a, int exponent) {
    unsigned e = (exponent % (prime - 1LL) + prime - 1) % (prime - 1);
    Field result = 1;
    for (; e; e >>= 1, a = multiply(a, a)) {
        if (e & 1) result = multiply(result, a);
    }
    return result;
}

Field inverse(Field a) {
    if (!a) throw std::runtime_error("zero denominator");
    return power(a, -1);
}

struct Plat {
    std::vector<int> twists;
    int writhe() const {
        for (int right_orientation : {1, -1}) {
            int orientation[] = {1, -1, right_orientation, -right_orientation};
            int sum = 0;
            for (std::size_t block = 0; block < twists.size(); ++block) {
                int left = (block % 2 == 0) ? 1 : 0;
                int right = left + 1;
                int twists_at_crossing = twists[block];
                sum += twists_at_crossing * orientation[left] * orientation[right];
                if (twists_at_crossing % 2) std::swap(orientation[left], orientation[right]);
            }
            if (orientation[0] != orientation[1] && orientation[2] != orientation[3]) {
                return sum;
            }
        }
        throw std::runtime_error("inconsistent plat orientation");
    }
};

// The q-Racah basis is normalized to R_0(j)=R_i(0)=1. The
// unitarizing square roots cancel after weighting column j by [2j+1]/[r+1].
std::vector<Vector> fast_transform(int r, Field A, const Vector& quantum_int) {
    const Field q = power(A, 4);
    Vector q_storage(4 * r + 7);
    Field* qpow = q_storage.data() + r + 2;
    qpow[-r - 2] = power(q, -r - 2);
    for (int i = -r - 1; i <= 3*r + 4; ++i) qpow[i] = multiply(qpow[i-1], q);
    auto one_minus = [qpow](int exponent) { return subtract(1, qpow[exponent]); };
    Vector leading(r), diagonal(r), trailing(r);
    for (int i = 0; i < r; ++i) {
        Field first = one_minus(i+1);
        Field numerator = multiply(multiply(first, first),
                                   multiply(one_minus(r+i+2), one_minus(i-r)));
        Field denominator = multiply(one_minus(2*i+1), one_minus(2*i+2));
        Field b = multiply(numerator, inverse(denominator));
        Field d = 0;
        if (i) {
            Field second = one_minus(i);
            numerator = multiply(multiply(second, second),
                                 multiply(one_minus(r+i+1), one_minus(i-r-1)));
            denominator = multiply(one_minus(2*i), one_minus(2*i+1));
            d = multiply(multiply(q, numerator), inverse(denominator));
        }
        leading[i] = inverse(b);
        diagonal[i] = subtract(add(b, d), add(1, q));
        trailing[i] = d;
    }
    std::vector<Vector> matrix(r+1, Vector(r+1));
    Field dimension_inverse = inverse(quantum_int[r+1]);
    Vector eigenvalues(r+1);
    for (int j = 0; j <= r; ++j) {
        eigenvalues[j] = add(qpow[-j], qpow[j+1]);
        matrix[0][j] = multiply(quantum_int[2*j+1], dimension_inverse);
    }
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j <= r; ++j) {
            Field value = multiply(add(eigenvalues[j], diagonal[i]), matrix[i][j]);
            if (i) value = subtract(value, multiply(trailing[i], matrix[i-1][j]));
            matrix[i+1][j] = multiply(leading[i], value);
        }
    }
    return matrix;
}

// Independent route to the recoupling entries using the factorial 6j sum.
std::vector<Vector> factorial_transform(int r, const Vector& quantum_int) {
    Vector factorial(2*r+2, 1), reciprocal(2*r+2, 1), triangle(r+1);
    for (int k = 1; k <= 2*r+1; ++k) factorial[k] = multiply(factorial[k-1], quantum_int[k]);
    for (int k = 1; k <= 2*r+1; ++k) reciprocal[k] = inverse(factorial[k]);
    for (int i = 0; i <= r; ++i) {
        triangle[i] = multiply(multiply(factorial[i], factorial[i]),
                               multiply(factorial[r-i], reciprocal[r+i+1]));
    }
    std::vector<Vector> matrix(r+1, Vector(r+1));
    for (int i = 0; i <= r; ++i) {
        for (int j = 0; j <= r; ++j) {
            Field sum = 0;
            for (int z = r + std::max(i, j); z <= std::min(2*r, r+i+j); ++z) {
                Field squares = multiply(reciprocal[z-r-i], reciprocal[z-r-j]);
                squares = multiply(squares, reciprocal[r+i+j-z]);
                Field value = multiply(multiply(squares, squares),
                                       multiply(factorial[z+1], reciprocal[2*r-z]));
                sum = add(sum, sign(value, z+r+i+j));
            }
            matrix[i][j] = multiply(multiply(triangle[i], triangle[j]),
                                    multiply(quantum_int[2*j+1], sum));
        }
    }
    return matrix;
}

Vector change_basis(const std::vector<Vector>& matrix, const Vector& input) {
    Vector result(input.size());
    for (std::size_t i = 0; i < input.size(); ++i) {
        Wide value = 0;
        for (std::size_t j = 0; j < input.size(); ++j) value += Wide(matrix[i][j])*input[j];
        result[i] = value % prime;
    }
    return result;
}

Field jones(int n, Field A, const Plat& plat, bool slow) {
    int r = n-1;
    Field s = multiply(A, A);
    Field s_inv = inverse(s);
    Field denominator_inverse = inverse(subtract(s, s_inv));
    Vector quantum_int(2*r+2);
    Field positive = 1, negative = 1;
    for (int k = 1; k <= 2*r+1; ++k) {
        positive = multiply(positive, s);
        negative = multiply(negative, s_inv);
        quantum_int[k] = multiply(subtract(positive, negative), denominator_inverse);
        if (!quantum_int[k]) throw std::runtime_error("singular quantum integer");
    }
    auto matrix = slow ? factorial_transform(r, quantum_int) : fast_transform(r, A, quantum_int);
    if (slow && matrix != fast_transform(r, A, quantum_int)) {
        throw std::runtime_error("recoupling transforms differ");
    }
    Vector state(n);
    state[0] = 1;
    for (int twists : plat.twists) {
        // The plat starts in the (12)(34) fusion basis. Odd blocks act on (23).
        state = change_basis(matrix, state);
        for (int j = 0; j < n; ++j) {
            int exponent = (2*j*(j+1) - r*(r+2)) * twists;
            Field crossing = sign(power(A, exponent), (r-j)*twists);
            state[j] = multiply(state[j], crossing);
        }
    }
    state = change_basis(matrix, state);
    int writhe = plat.writhe();
    Field correction = sign(power(A, -writhe*r*(r+2)), r*writhe);
    return multiply(multiply(state[0], sign(quantum_int[n], r)), correction);
}

int main(int argc, char** argv) {
    try {
        if (argc != 5) throw std::runtime_error("usage: jones77 KNOT A COUNT fast|factorial");
        std::string knot = argv[1], mode = argv[4];
        int base = std::stoi(argv[2]), count = std::stoi(argv[3]);
        if (base < 1 || base >= int(prime) || count < 1 || count > 8191) {
            throw std::runtime_error("invalid bracket point or sample size");
        }
        if (mode != "fast" && mode != "factorial") throw std::runtime_error("unknown mode");
        Plat plat;
        if (knot == "77") plat = {{2, -1, 1, -1, 2}};
        else if (knot == "74") plat = {{3, -1, 3}};
        else if (knot == "41") plat = {{2, -1, 1}};
        else throw std::runtime_error("unknown knot");
        for (int n = 1; n <= count; ++n) {
            std::cout << jones(n, base, plat, mode == "factorial") << '\n';
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
