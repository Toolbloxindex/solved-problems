// Certify the cleared Newton remainder at a deterministic grid in F_p^2.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint32_t;
using Wide = std::uint64_t;

struct Field {
    Word p;
    Word inverse = 1;
    Word one;
    explicit Field(Word prime) : p(prime), one((Wide(1) << 32) % p) {
        for (int i = 0; i < 5; ++i) inverse *= 2 - p * inverse;
        inverse = 0 - inverse;
    }
    Word mul(Word a, Word b) const {
        Wide product = Wide(a) * b;
        Wide t = (product + Wide(Word(product) * inverse) * p) >> 32;
        return t < p ? t : t - p;
    }
    Word enter(Word a) const { return (Wide(a) << 32) % p; }
    Word add(Word a, Word b) const { Word c = a + b; return c < p ? c : c - p; }
    Word sub(Word a, Word b) const { return a >= b ? a - b : a + p - b; }
    Word power(Word a, Word n) const {
        Word result = one;
        for (; n; n >>= 1, a = mul(a, a)) if (n & 1) result = mul(result, a);
        return result;
    }
    Word invert(Word a) const { return power(a, p-2); }
};

constexpr int low = -29, high = 4, len = high-low+1, order = 6;
constexpr int q_low = -160, q_high = 850;
constexpr int orbit_low = -36;

struct Term { int q; int v; Word coefficient; };
using Operator = std::vector<std::vector<Term>>;
using Polynomials = std::vector<std::vector<Word>>;

Operator read_operator(const Field& f, int count) {
    Operator result(count);
    for (auto& row : result) {
        int size;
        if (!(std::cin >> size) || size <= 0) throw std::runtime_error("invalid row size");
        for (int i = 0; i < size; ++i) {
            int a, b;
            std::int64_t c;
            if (!(std::cin >> a >> b >> c) || a < 0 || a > q_high || b < 0 || b >= 60)
                throw std::runtime_error("invalid coefficient");
            c %= f.p;
            row.push_back({a, b, f.enter(c < 0 ? c+f.p : c)});
        }
    }
    return result;
}

Polynomials specialize(const Field& f, const Operator& op, const Word* powers) {
    Polynomials result;
    for (const auto& terms : op) {
        std::vector<Word> row(1);
        for (const auto& [a,b,c] : terms) {
            if (int(row.size()) <= b) row.resize(b+1);
            row[b] = f.add(row[b], f.mul(c, powers[a]));
        }
        result.push_back(std::move(row));
    }
    return result;
}

Word evaluate(const Field& f, const std::vector<Word>& row, Word v) {
    Word value = 0;
    for (auto i = row.rbegin(); i != row.rend(); ++i) value = f.add(f.mul(value, v), *i);
    return value;
}

using Weights = std::array<std::array<std::array<Word, len>, 9>, len>;

bool initialize(const Field& f, Word q, Word* power, Weights& weights) {
    power[0] = f.one;
    for (int k = 1; k <= q_high; ++k) power[k] = f.mul(power[k-1], q);
    for (int k = 1; k <= q_high; ++k) if (power[k] == f.one) return false;
    Word inverse = f.invert(q);
    for (int k = -1; k >= q_low; --k) power[k] = f.mul(power[k+1], inverse);
    std::array<Word, len> factorial_inverse;
    Word factorial = f.one;
    factorial_inverse[0] = f.one;
    for (int k = 1; k < len; ++k) factorial = f.mul(factorial, f.sub(f.one, power[k]));
    factorial_inverse.back() = f.invert(factorial);
    for (int k = len-1; k > 0; --k)
        factorial_inverse[k-1] = f.mul(factorial_inverse[k], f.sub(f.one, power[k]));
    for (int d = low; d <= high; ++d) for (int j = -4; j <= 4; ++j) {
        for (int u = 0; u <= j-d; ++u) {
            int exponent = -(1-u+j)*d+u*(u+1)/2-29*(1-u);
            if (exponent < q_low || exponent > q_high) throw std::runtime_error("q power outside range");
            Word coefficient = f.mul(power[exponent], f.mul(factorial_inverse[u], factorial_inverse[j-d-u]));
            weights[d-low][j+4][u] = u % 2 ? f.sub(0, coefficient) : coefficient;
        }
    }
    return true;
}

struct OrbitRow {
    Word v;
    Word inverse_v;
    std::array<Word, 9> jones;
    std::array<Word, 7> habiro;
};

std::vector<OrbitRow> orbit(const Field& f, const Polynomials& jones, const Polynomials& habiro,
                            const Word* power, Word start, int count) {
    std::vector<OrbitRow> result;
    Word v = f.mul(start, power[orbit_low]);
    Word inverse_v = f.invert(v);
    for (int k = orbit_low; k < count+4; ++k) {
        OrbitRow row{};
        row.v = v;
        row.inverse_v = inverse_v;
        for (int j = 0; j < 9; ++j) row.jones[j] = evaluate(f, jones[j], v);
        for (int i = 0; i < 7; ++i) row.habiro[i] = evaluate(f, habiro[i], v);
        result.push_back(row);
        v = f.mul(v, power[1]);
        inverse_v = f.mul(inverse_v, power[-1]);
    }
    return result;
}

bool check_point(const Field& f, const Word* q, const OrbitRow* values, const Weights& weights,
                 int factor_low, int factor_high) {
    constexpr int prefix_high = 9; // Maximum of 1-u+j+d.
    std::array<Word, 80> prefix{}, inverse_prefix{};
    if (prefix_high-factor_low+1 >= int(prefix.size()) || factor_high > prefix_high)
        throw std::runtime_error("factor limits outside workspace");
    Word v = values[0].v;
    Word squared = f.mul(v, v);
    prefix[0] = f.one;
    // The full fixed denominator uses factors through factor_high, whereas
    // higher factors only occur in numerators and may vanish at good points.
    for (int a = factor_low; a <= prefix_high; ++a) {
        int i = a-factor_low+1;
        prefix[i] = f.mul(prefix[i-1], f.sub(f.one, f.mul(squared, q[a])));
    }
    int last_denominator = factor_high-factor_low+1;
    if (!prefix[last_denominator]) return false;
    inverse_prefix[last_denominator] = f.invert(prefix[last_denominator]);
    for (int a = factor_high; a >= factor_low; --a) {
        int i = a-factor_low+1;
        inverse_prefix[i-1] = f.mul(inverse_prefix[i], f.sub(f.one, f.mul(squared, q[a])));
    }
    std::array<std::array<Word, len>, 9> base{};
    for (int j = -4; j <= 4; ++j) {
        for (int u = 0; u <= j-low; ++u) {
            Word one_minus_x = f.sub(f.one, values[1-u].v);
            Word coefficient = f.mul(values[-3-u].jones[j+4], f.mul(one_minus_x, one_minus_x));
            int index = 2-u-factor_low+1;
            base[j+4][u] = f.mul(coefficient, inverse_prefix[index]);
        }
    }
    for (int d = high; d >= low+order; --d) if (!values[d-order+1].habiro[order]) return false;
    std::array<Word, len> row{};
    std::array<Word, 80> vpowers{};
    Word* vv = vpowers.data()+39;
    vv[0] = f.one;
    for (int k = 1; k <= 38; ++k) {
        vv[k] = f.mul(vv[k-1], v);
        vv[-k] = f.mul(vv[1-k], values[0].inverse_v);
    }
    for (int d = low; d <= high; ++d) {
        Word total = 0;
        for (int j = -4; j <= 4; ++j) {
            Word partial = 0;
            for (int u = 0; u <= j-d; ++u) {
                Word value = f.mul(base[j+4][u], weights[d-low][j+4][u]);
                value = f.mul(value, prefix[1-u+j+d-factor_low+1]);
                partial = f.add(partial, value);
            }
            if (j >= d) total = f.add(total, f.mul(partial, vv[-29-j-d]));
        }
        row[d-low] = total;
    }
    for (int d = high; d >= low+order; --d) {
        const auto& coefficients = values[d-order+1].habiro;
        Word lead = row[d-low];
        // Pseudo-reduce the entire remaining row. This is the numerator
        // recurrence used for the height and degree bounds in Python.
        for (int i = low; i < d; ++i) row[i-low] = f.mul(row[i-low], coefficients[order]);
        for (int i = 0; i < order; ++i)
            row[d-order+i-low] = f.sub(row[d-order+i-low], f.mul(lead, coefficients[i]));
    }
    for (int i = 0; i < order; ++i)
        if (row[i]) throw std::runtime_error("nonzero remainder at a nonsingular grid point");
    return true;
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const Field f(std::stoul(argv[1]));
    int q_count = std::stoi(argv[2]), v_count = std::stoi(argv[3]);
    int factor_low = std::stoi(argv[4]), factor_high = std::stoi(argv[5]);
    if (factor_low != -56 || factor_high != 2)
        throw std::runtime_error("unexpected interval of denominator factor exponents");
    auto jones = read_operator(f, 9);
    auto habiro = read_operator(f, 7);
    std::array<Word, q_high-q_low+1> powers{};
    Word* q_powers = powers.data()-q_low;
    Weights weights{};
    int good_q = 0;
    for (Word q = 2; q < f.p && good_q < q_count; ++q) {
        if (!initialize(f, f.enter(q), q_powers, weights)) continue;
        auto p = specialize(f, jones, q_powers), h = specialize(f, habiro, q_powers);
        int max_points = v_count+2*(factor_high-factor_low+1)+28*14;
        // Verify distinctness of the entire orbit even if max_points > q_high.
        Word v = q_powers[1];
        bool short_orbit = false;
        for (int k = 1; k < max_points; ++k, v = f.mul(v, q_powers[1]))
            if (v == f.one) { short_orbit = true; break; }
        if (short_orbit) continue;
        auto values = orbit(f, p, h, q_powers, f.enter(7), max_points);
        int good_v = 0;
        try {
            for (int k = 0; k < max_points && good_v < v_count; ++k)
                if (check_point(f, q_powers, values.data()-orbit_low+k, weights, factor_low, factor_high)) ++good_v;
        } catch (const std::exception& failure) {
            std::cerr << "p=" << f.p << " q=" << q << ": " << failure.what() << '\n';
            return 1;
        }
        if (good_v == v_count) ++good_q;
    }
    if (good_q != q_count) return 1;
    std::cout << "p=" << f.p << ": " << good_q << " distinct q values x " << v_count
              << " distinct nonsingular V values, six zero residuals each.\n";
}
