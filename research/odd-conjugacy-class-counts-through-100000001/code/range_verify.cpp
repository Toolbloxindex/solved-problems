// Independent witness search using strong probable-prime tests, C++17.
// For n < 3,474,749,660,383 the first six prime bases suffice (Jaeschke, 1993).
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
using Word = std::uint64_t;
using Wide = __uint128_t;

Word multiply_mod(Word a, Word b, Word n) {
    if (n <= UINT32_MAX) return (a * b) % n;
    return Wide(a) * b % n;
}

Word power_mod(Word a, Word exponent, Word n) {
    Word result = 1;
    for (; exponent != 0; exponent >>= 1) {
        if (exponent & 1) result = multiply_mod(result, a, n);
        a = multiply_mod(a, a, n);
    }
    return result;
}

bool prime(Word n) {
    if (n < 2) return false;
    for (Word p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}) {
        if (n % p == 0) return n == p;
    }
    Word odd = n - 1;
    int twos = 0;
    while ((odd & 1) == 0) {
        odd >>= 1;
        ++twos;
    }
    for (Word a : {2, 3, 5, 7, 11, 13}) {
        Word x = power_mod(a, odd, n);
        if (x == 1 || x == n - 1) continue;
        int j = 1;
        while (j < twos && x != n - 1) {
            x = multiply_mod(x, x, n);
            ++j;
        }
        if (x != n - 1) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4) throw std::invalid_argument("usage: range_verify upper complement_cap all|primes");
    const std::string_view mode = argv[3];
    if (mode != "all" && mode != "primes") throw std::invalid_argument("invalid target mode");
    const bool primes_only = mode == "primes";
    const Word upper = std::stoull(argv[1]);
    const int cap = std::stoi(argv[2]);
    if (upper < 5 || upper > 1'000'000'000 || cap < 3 || cap > 4096)
        throw std::invalid_argument("upper must be 5..1e9 and cap 3..4096");
    constexpr Word six_base_limit = 3'474'749'660'383;
    if (upper * cap + 1 >= six_base_limit)
        throw std::invalid_argument("candidate range exceeds the six-base primality theorem");
    std::vector<int> complements;
    for (int p = 3; p <= cap; p += 2)
        if (prime(p)) complements.push_back(p);

    Word missing = 0;
    Word targets = 0;
    int largest = 0;
    for (Word t = 5; t <= upper; t += 2) {
        if (primes_only && !prime(t)) continue;
        ++targets;
        int witness = 0;
        for (Word p : complements) {
            if (p >= t) break;
            if (prime(p * (t - p) + 1)) {
                witness = p;
                break;
            }
        }
        if (!witness) {
            ++missing;
            if (missing <= 100) std::cerr << "uncovered " << t << '\n';
        }
        if (witness > largest) {
            largest = witness;
            std::cerr << "record " << t << ' ' << witness
                      << ' ' << witness * (t - witness) + 1 << '\n';
        }
        std::cout.put(static_cast<char>(witness & 255));
        std::cout.put(static_cast<char>(witness >> 8));
    }
    std::cerr << "count " << targets << " missing " << missing
              << " max_complement " << largest << '\n';
    if (!std::cout) return 2;
    return missing ? 1 : 0;
}
