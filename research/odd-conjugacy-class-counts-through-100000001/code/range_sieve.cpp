// Exact coverage by prime/prime Frobenius parameters. C++17.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using Integer = std::int64_t;

std::vector<int> primes_up_to(int limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<int> primes;
    for (int n = 2; n <= limit; ++n) {
        if (composite[n]) continue;
        primes.push_back(n);
        for (Integer multiple = Integer(n) * n; multiple <= limit; multiple += n)
            composite[multiple] = true;
    }
    return primes;
}

Integer mod_power(Integer base, int exponent, int modulus) {
    Integer result = 1;
    while (exponent > 0) {
        if (exponent % 2) result = result * base % modulus;
        base = base * base % modulus;
        exponent /= 2;
    }
    return result;
}

struct Strike {
    int prime;
    int residue;
    Integer minimum_index;
};

struct Progression {
    int complement;
    std::vector<Strike> strikes;
};

int main(int argc, char **argv) {
    if (argc != 4) throw std::invalid_argument("usage: range_sieve upper complement_cap all|primes");
    const std::string_view mode = argv[3];
    if (mode != "all" && mode != "primes") throw std::invalid_argument("invalid target mode");
    const bool primes_only = mode == "primes";
    const Integer upper = std::stoll(argv[1]);
    const int cap = std::stoi(argv[2]);
    if (upper < 5 || upper > 1'000'000'000 || cap < 3 || cap > 4096)
        throw std::invalid_argument("upper must be 5..1e9 and cap 3..4096");

    const Integer largest_q = upper * cap + 1;
    int root = std::sqrt(largest_q);
    while (Integer(root + 1) * (root + 1) <= largest_q) ++root;
    while (Integer(root) * root > largest_q) --root;
    const auto primes = primes_up_to(std::max(root, cap));
    std::vector<Progression> progressions;
    for (int p : primes) {
        if (p > cap || p > upper - 2) break;
        if (p == 2) continue;
        Progression progression{p, {}};
        for (int r : primes) {
            const Integer square = Integer(r) * r;
            if (square > p * (upper - p) + 1) break;
            if (r == 2 || r == p) continue;
            // q(i) = 2*p*i + p*(5-p) + 1 for target t = 5+2*i.
            const Integer offset = (Integer(p) * (p - 5) - 1) % r;
            const int residue = (offset + r) * mod_power(2 * p % r, r - 2, r) % r;
            const Integer minimum = (square + Integer(p) * (p - 5) - 1 + 2*p - 1) / (2*p);
            progression.strikes.push_back({r, residue, minimum});
        }
        progressions.push_back(std::move(progression));
    }

    constexpr int block_size = 131'072;
    std::vector<std::uint8_t> composite(block_size);
    std::vector<std::uint16_t> witnesses(block_size);
    std::vector<Integer> histogram(cap + 1);
    const Integer count = (upper - 5) / 2 + 1;
    Integer missing = 0;
    Integer targets = 0;
    std::vector<std::uint8_t> include(block_size);
    for (Integer low = 0; low < count; low += block_size) {
        const Integer high = std::min(low + block_size, count);
        const int length = high - low;
        std::fill_n(witnesses.begin(), length, 0);
        std::fill_n(include.begin(), length, 1);
        if (primes_only) {
            for (int r : primes) {
                if (r == 2) continue;
                if (Integer(r) * r > 5 + 2*(high - 1)) break;
                const Integer initial = std::max(Integer(r) * r, ((5 + 2*low + r - 1) / r) * r);
                const Integer first_odd = initial % 2 ? initial : initial + r;
                for (Integer i = (first_odd - 5) / 2; i < high; i += r) include[i - low] = 0;
            }
        }
        int unresolved = std::count(include.begin(), include.begin() + length, 1);
        targets += unresolved;
        for (const auto &progression : progressions) {
            if (unresolved == 0) break;
            const int p = progression.complement;
            const Integer first_valid = std::max(low, (Integer(p) - 3) / 2);
            if (first_valid >= high) break;
            std::fill_n(composite.begin(), length, 0);
            for (const auto &strike : progression.strikes) {
                if (strike.minimum_index >= high) break;
                const Integer start = std::max(first_valid, strike.minimum_index);
                Integer i = start + (strike.residue - start % strike.prime + strike.prime) % strike.prime;
                for (; i < high; i += strike.prime) composite[i - low] = 1;
            }
            for (Integer i = first_valid; i < high; ++i) {
                if (include[i - low] && !witnesses[i - low] && !composite[i - low]) {
                    witnesses[i - low] = p;
                    ++histogram[p];
                    --unresolved;
                }
            }
        }
        for (int i = 0; i < length; ++i) {
            if (!include[i]) continue;
            const int p = witnesses[i];
            if (!p) {
                ++missing;
                if (missing <= 100) std::cerr << "uncovered " << 5 + 2*(low + i) << '\n';
            }
            std::cout.put(static_cast<char>(p & 255));
            std::cout.put(static_cast<char>(p >> 8));
        }
    }

    std::cerr << "count " << targets << " missing " << missing << '\n';
    for (int p = 3; p <= cap; ++p)
        if (histogram[p]) std::cerr << p << ' ' << histogram[p] << '\n';
    if (!std::cout) return 2;
    return missing ? 1 : 0;
}
