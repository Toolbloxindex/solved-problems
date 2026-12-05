#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Partition = std::vector<Mask>;
using Bits = std::vector<std::uint64_t>;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<class Visit>
void prefix_words(unsigned n, Visit visit) {
    std::vector<unsigned> p(n);
    p[1] = 1;
    auto build = [&](auto&& recurse, unsigned i) -> void {
        if (i == n) {
            if (p.back() != 0) visit(p);
            return;
        }
        for (unsigned c = 0; c < 5; ++c) {
            if (c == p[i - 1]) continue;
            p[i] = c;
            recurse(recurse, i + 1);
        }
    };
    build(build, 2);
}

unsigned support(const std::vector<unsigned>& p) {
    unsigned used = 0;
    for (unsigned c : p) used |= 1U << c;
    return used;
}

unsigned encode(const std::vector<unsigned>& p, unsigned start, unsigned step) {
    const unsigned n = p.size();
    const unsigned offset = p[start];
    const unsigned delta = (p[(start + step) % n] + 5 - offset) % 5;
    constexpr unsigned inverse[] = {0, 1, 3, 2, 4};
    unsigned word = 0;
    for (unsigned i = 0; i < n; ++i) {
        word = 5 * word + ((p[(start + i * step) % n] + 5 - offset) * inverse[delta]) % 5;
    }
    return word;
}

struct Boundary {
    std::vector<unsigned> values;
    unsigned type;
};

std::vector<Boundary> boundaries(unsigned n, bool good_only) {
    std::vector<Boundary> found;
    prefix_words(n, [&](const std::vector<unsigned>& p) {
        const bool good = support(p) != 31;
        if (good_only && !good) return;
        const unsigned identity = encode(p, 0, 1);
        for (unsigned i = 0; i < n; ++i) {
            if (encode(p, i, 1) < identity || encode(p, i, n - 1) < identity) return;
        }
        std::vector<unsigned> values(n);
        for (unsigned i = 0; i < n; ++i) values[i] = (5 + p[(i + 1) % n] - p[i]) % 5;
        unsigned type = 0;
        if (!good) {
            std::array<unsigned, 5> occurrences{};
            for (unsigned c : p) ++occurrences[c];
            type = std::ranges::find(occurrences, 1) == occurrences.end() ? 1 : 2;
        }
        found.push_back({values, type});
    });
    return found;
}

std::vector<Bits> zero_sums(unsigned n, const std::vector<Boundary>& rows) {
    std::vector<Bits> zero(1U << n, Bits((rows.size() + 63) / 64));
    std::vector<unsigned> sums(1U << n);
    for (unsigned r = 0; r < rows.size(); ++r) {
        for (Mask m = 1; m < zero.size(); ++m) {
            unsigned i = std::countr_zero(m);
            sums[m] = (sums[m & (m - 1)] + rows[r].values[i]) % 5;
            if (sums[m] == 0) zero[m][r / 64] |= std::uint64_t{1} << (r % 64);
        }
    }
    return zero;
}

std::set<Partition> orbit(const Partition& parts, unsigned n) {
    std::set<Partition> result;
    for (unsigned step : {1U, n - 1}) {
        for (unsigned shift = 0; shift < n; ++shift) {
            Partition image;
            for (Mask block : parts) {
                Mask transformed = 0;
                for (Mask m = block; m; m &= m - 1) {
                    const unsigned i = std::countr_zero(m);
                    transformed |= 1U << ((shift + step * i) % n);
                }
                image.push_back(transformed);
            }
            std::ranges::sort(image);
            result.insert(image);
        }
    }
    return result;
}

Partition read_partition(std::string key, unsigned n) {
    require(!key.empty() && key.size() <= n, "partition key length");
    std::vector<Mask> blocks(n);
    std::ranges::reverse(key);
    key.resize(n, '0');
    for (unsigned i = 0; i < n; ++i) {
        unsigned label = std::stoul(key.substr(i, 1), nullptr, 16);
        require(label <= i && key[label] == key[i], "partition key label");
        blocks[label] |= 1U << i;
    }
    std::erase(blocks, 0);
    for (Mask block : blocks) require(std::popcount(block) >= 2, "singleton block");
    std::ranges::sort(blocks);
    return blocks;
}

std::uint64_t matching_rows(const std::vector<Bits>& zero, const Partition& parts,
                            unsigned word) {
    std::uint64_t active = zero[parts.front()][word];
    for (unsigned i = 1; i < parts.size() && active; ++i) active &= zero[parts[i]][word];
    return active;
}

// The stream keeps one occurrence of the input weight index per matching partition.
void incidence12(const char* out_path) {
    const auto rows = boundaries(12, false);
    const auto zero = zero_sums(12, rows);
    std::vector<std::vector<unsigned>> incidences(rows.size());
    std::set<Partition> representatives;
    std::string key, weight;
    unsigned index = 0;
    while (std::cin >> key) {
        require(bool(std::cin >> weight), "missing weight");
        const auto parts = orbit(read_partition(key, 12), 12);
        require(representatives.insert(*parts.begin()).second, "duplicate partition orbit");
        for (const auto& partition : parts) {
            for (unsigned word = 0; word < zero[1].size(); ++word) {
                for (auto bits = matching_rows(zero, partition, word); bits; bits &= bits - 1) {
                    incidences[64 * word + std::countr_zero(bits)].push_back(index);
                }
            }
        }
        ++index;
    }
    std::ofstream out(out_path, std::ios::binary);
    require(bool(out), "open output");
    std::array<unsigned, 3> types{};
    std::uint64_t entries = 0;
    for (unsigned r = 0; r < rows.size(); ++r) {
        const auto& row = incidences[r];
        out << rows[r].type << ' ' << row.size() << '\n';
        for (unsigned i : row) {
            require(i < 65536, "weight index overflow");
            out.put(static_cast<char>(i & 255));
            out.put(static_cast<char>(i >> 8));
        }
        ++types[rows[r].type];
        entries += row.size();
    }
    require(bool(out), "write output");
    std::cout << "C12 incidence orbit counts " << types[0] << ' ' << types[1] << ' '
              << types[2] << ", weights " << index << ", entries " << entries << '\n';
}

void rank11() {
    constexpr unsigned n = 11;
    const auto rows = boundaries(n, true);
    const auto zero = zero_sums(n, rows);
    std::vector<Bits> pivots(rows.size());
    unsigned rank = 0, columns = 0;
    Partition parts;
    auto enumerate = [&](auto&& recurse, unsigned i) -> void {
        if (i != n) {
            for (unsigned b = 0; b < parts.size(); ++b) {
                parts[b] |= 1U << i;
                recurse(recurse, i + 1);
                parts[b] ^= 1U << i;
            }
            parts.push_back(1U << i);
            recurse(recurse, i + 1);
            parts.pop_back();
            return;
        }
        for (Mask block : parts) if (std::popcount(block) == 1) return;
        Partition sorted = parts;
        std::ranges::sort(sorted);
        const auto images = orbit(parts, n);
        if (sorted != *images.begin()) return;
        ++columns;
        Bits column(zero[1].size());
        for (const auto& partition : images) {
            for (unsigned w = 0; w < column.size(); ++w) {
                column[w] ^= matching_rows(zero, partition, w);
            }
        }
        for (unsigned w = 0; w < column.size(); ++w) {
            while (column[w]) {
                const auto pivot = 64 * w + std::countr_zero(column[w]);
                if (pivots[pivot].empty()) {
                    pivots[pivot] = std::move(column);
                    ++rank;
                    return;
                }
                for (unsigned j = w; j < column.size(); ++j) column[j] ^= pivots[pivot][j];
            }
        }
    };
    enumerate(enumerate, 0);
    require(rows.size() == 1972 && columns == 4752 && rank == 1699, "C11 rank control");
    std::cout << "C11 good rows " << rows.size() << ", columns " << columns
              << ", rank mod 2 " << rank << '\n';
}

void deletion() {
    for (unsigned n = 5; n <= 13; ++n) {
        unsigned bad_count = 0, without_merge = 0, singleton_at_zero = 0;
        prefix_words(n, [&](const std::vector<unsigned>& p) {
            if (support(p) != 31) return;
            ++bad_count;
            std::array<unsigned, 5> counts{};
            for (unsigned c : p) ++counts[c];
            singleton_at_zero += counts[p[0]] == 1;
            for (unsigned i = 0; i < n; ++i) {
                if (counts[p[i]] > 1 && p[(i + n - 1) % n] != p[(i + 1) % n]) return;
            }
            ++without_merge;
        });
        require((n == 5 && without_merge == bad_count) || (n > 5 && without_merge == 0),
                "bad deletion boundary");
        require(singleton_at_zero != 0, "missing contraction example");
        std::cout << "C" << n << " normalized bad " << bad_count << ", without bad merge "
                  << without_merge << ", singleton at index 0 " << singleton_at_zero << '\n';
    }
}

int main(int argc, char** argv) {
    try {
        require(argc == 1 || argc == 2, "usage: redteam3_incidence [C12 incidence output]");
        if (argc == 2) incidence12(argv[1]);
        else {
            rank11();
            deletion();
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
