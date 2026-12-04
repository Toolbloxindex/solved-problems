// Exact dense dynamic program for integer complexity, using Selfridge's bound.
// Written for P3S1 with Codex assistance. See REPORT.md for the recurrence.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
using Wide = unsigned __int128;

Integer cube_root(Wide value) {
    Integer low = 0;
    Integer high = Integer{1} << 43;
    while (high - low > 1) {
        const Integer mid = (low + high) / 2;
        if (Wide{mid} * mid <= value / mid)
            low = mid;
        else
            high = mid;
    }
    return low;
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) {
        std::cerr << "usage: complexity_table MAX_N OUTPUT [--unpruned]\n";
        return 2;
    }
    const auto limit = std::stoull(argv[1]);
    const bool unpruned = argc == 4 && std::string(argv[3]) == "--unpruned";
    if (limit == 0 || limit > 100'000'000 || (argc == 4 && !unpruned))
        throw std::invalid_argument("unsupported limit or option");

    // Product bounds for two summands in an expression that improves the incumbent.
    std::vector<Integer> max_product;
    for (Wide power = 1; max_product.size() <= 80; power *= 3)
        max_product.push_back(cube_root(power));

    std::vector<std::uint8_t> complexity(limit + 1, 0);
    std::vector<std::uint8_t> products(limit + 1, 255);
    complexity[1] = 1;
    Integer splits = 0;
    for (Integer n = 2; n <= limit; ++n) {
        unsigned best = std::min<unsigned>(complexity[n - 1] + 1, products[n]);
        if (n % 2 == 0 && n >= 4)
            best = std::min<unsigned>(best, complexity[n / 2] + 2);

        // Because x <= n/2, x*(n-x) is increasing. Stop at the first exclusion.
        for (Integer x = 2; x <= n / 2; ++x) {
            if (!unpruned && x * (n - x) > max_product.at(best - 1))
                break;
            ++splits;
            best = std::min<unsigned>(best, complexity[x] + complexity[n - x]);
        }
        complexity[n] = static_cast<std::uint8_t>(best);

        // When the larger factor n is finalized, dispatch every proper product n*d.
        const Integer max_d = std::min<Integer>(n, limit / n);
        for (Integer d = 2; d <= max_d; ++d) {
            products[n * d] = static_cast<std::uint8_t>(
                std::min<unsigned>(products[n * d], best + complexity[d]));
        }
    }

    std::ofstream out(argv[2], std::ios::binary);
    out.write(reinterpret_cast<const char *>(complexity.data() + 1), limit);
    if (!out)
        throw std::runtime_error("could not write table");
    std::cout << "max_n=" << limit << " additive_splits=" << splits
              << " max_complexity=" << unsigned(*std::max_element(complexity.begin(), complexity.end()))
              << " unpruned=" << unpruned << '\n';
}
