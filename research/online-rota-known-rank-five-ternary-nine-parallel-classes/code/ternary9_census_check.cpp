// Independent replay: row-reduce each of the 126 five-column submatrices,
// enumerate coordinate relabellings, and account for every normalized host.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>

using Vector = std::array<int, 5>;
using Matrix = std::array<std::array<int, 9>, 5>;

void check(bool valid, const char *why) {
    if (!valid) throw std::runtime_error(why);
}

Vector decode(int x) {
    Vector out{};
    for (int &digit : out) {
        digit = x % 3;
        x /= 3;
    }
    return out;
}

int projective(Vector x) {
    int code = 0;
    int factor = 1;
    int place = 81;
    // Last nonzero coordinate is the independent checker's convention.
    for (int i = 4; i >= 0; --i) {
        if (code == 0 && x[i] == 2) factor = 2;
        code += place * (factor * x[i] % 3);
        place /= 3;
    }
    return code;
}

bool reduce(Matrix &m, unsigned basis) {
    int pivot = 0;
    for (int col = 0; col < 9; ++col) {
        if (!(basis & (1u << col))) continue;
        int other = pivot;
        while (other < 5 && m[other][col] == 0) ++other;
        if (other == 5) return false;
        std::swap(m[pivot], m[other]);
        const int coefficient = m[pivot][col];
        for (int &x : m[pivot]) x = coefficient * x % 3;
        for (int row = 0; row < 5; ++row) {
            if (row == pivot) continue;
            const int multiplier = 3 - m[row][col];
            for (int j = 0; j < 9; ++j)
                m[row][j] = (m[row][j] + multiplier * m[pivot][j]) % 3;
        }
        ++pivot;
    }
    return true;
}

int main(int argc, char **argv) try {
    check(argc == 2, "usage: ternary9_census_check CENSUS");
    const Vector identity{0, 1, 2, 3, 4};
    const Vector units{1, 3, 9, 27, 81};
    std::array<int, 243> point_index{};
    point_index.fill(-1);
    int points = 0;
    for (int p = 1; p < 243; ++p) {
        if (projective(decode(p)) == p &&
            std::find(units.begin(), units.end(), p) == units.end()) point_index[p] = points++;
    }
    check(points == 116, "projective point count");

    std::vector<std::array<int, 243>> relabel;
    Vector order = identity;
    do {
        for (int sign = 0; sign < 32; sign += 2) {
            std::array<int, 243> action{};
            action.fill(-1);
            for (int p = 1; p < 243; ++p) {
                if (point_index[p] < 0) continue;
                const auto old = decode(p);
                Vector image{};
                for (int i = 0; i < 5; ++i) image[i] = old[order[i]] * (1 + (sign >> i & 1)) % 3;
                action[p] = point_index[projective(image)];
                check(action[p] >= 0, "monomial action left the noncoordinate points");
            }
            relabel.push_back(action);
        }
    } while (std::next_permutation(order.begin(), order.end()));

    std::vector<bool> all(1u << 28), current(1u << 28);
    std::ifstream in(argv[1]);
    check(bool(in), "cannot open census");
    std::string line;
    int hosts = 0, covered = 0;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        int id, n, k;
        check(bool(row >> id >> n >> k) && id == hosts && n == 9 && 0 < k && k <= 126, "row header");
        std::vector<int> given(k);
        for (int &basis : given) check(bool(row >> basis), "missing basis");
        Matrix host{};
        std::array<bool, 243> seen{};
        for (int col = 0; col < 9; ++col) {
            int p;
            check(bool(row >> p) && p > 0 && p < 243, "invalid vector");
            if (col < 5) check(p == units[col], "missing normalized frame");
            const auto digits = decode(p);
            const int point = projective(digits);
            check(!seen[point], "duplicate projective point");
            seen[point] = true;
            for (int r = 0; r < 5; ++r) host[r][col] = digits[r];
        }
        int orbit_size;
        std::string extra;
        check(bool(row >> orbit_size) && !(row >> extra), "row trailer");

        std::fill(current.begin(), current.end(), false);
        std::vector<int> actual;
        int orbit = 0;
        for (unsigned basis = 0; basis < 512; ++basis) {
            if (std::popcount(basis) != 5) continue;
            Matrix m = host;
            if (!reduce(m, basis)) continue;
            actual.push_back(basis);
            std::array<int, 4> remainder{};
            int j = 0;
            for (int col = 0; col < 9; ++col) {
                if (basis & (1u << col)) continue;
                Vector point{};
                for (int r = 0; r < 5; ++r) point[r] = m[r][col];
                remainder[j++] = projective(point);
            }
            for (const auto &action : relabel) {
                std::array<int, 4> key{};
                for (int i = 0; i < 4; ++i) {
                    key[i] = action[remainder[i]];
                    check(key[i] >= 0, "nonbasis point projectively equals basis point");
                }
                std::sort(key.begin(), key.end());
                const auto slot = (key[0] << 21) | (key[1] << 14) | (key[2] << 7) | key[3];
                if (current[slot]) continue;
                check(!all[slot], "projective representative repeated");
                current[slot] = all[slot] = true;
                ++orbit;
            }
        }
        check(actual == given, "basis list disagrees with Gaussian elimination");
        check(orbit == orbit_size, "orbit size disagrees");
        covered += orbit;
        ++hosts;
    }
    const int universe = points * (points - 1) * (points - 2) * (points - 3) / 24;
    check(covered == universe, "uncovered normalized presentations");
    std::cout << hosts << " hosts, " << covered << " normalized presentations; basis lists agree\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
