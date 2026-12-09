#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <utility>

constexpr int limit = 32;
using Bytes = std::array<std::uint8_t, limit>;

struct Tableau {
    Bytes entries{};  // Rows stored consecutively, in top-to-bottom order.
    Bytes lengths{};

    // Append the letter whose rank in the new prefix is size - above.
    // Return the zero-based row of the cell added by insertion.
    int append(int size, int above) {
        assert(size >= 0 && size < limit);
        int value = size - above;
        for (int i = 0; i < size; ++i) {
            entries[i] += entries[i] >= value;
        }

        int begin = 0;
        for (int row = 0; row < limit; ++row) {
            const int end = begin + lengths[row];
            assert(begin >= 0 && end <= size);
            int pos = begin;
            while (pos < end && entries[pos] < value) {
                ++pos;
            }
            if (pos == end) {
                for (int i = size; i > end; --i) {
                    entries[i] = entries[i - 1];
                }
                entries[end] = value;
                ++lengths[row];
                return row;
            }
            int bumped = entries[pos];
            entries[pos] = value;
            value = bumped;
            begin = end;
        }
        std::abort();
    }

    std::string shape() const {
        std::string result;
        for (int length : lengths) {
            if (length == 0) {
                break;
            }
            if (!result.empty()) {
                result += '.';
            }
            result += std::to_string(length);
        }
        return result;
    }
};

struct Census {
    int max_size;
    int min_width;
    std::array<std::uint64_t, limit + 1> attempts{};
    std::array<std::uint64_t, limit + 1> kept{};
    std::array<std::map<std::pair<std::string, int>, std::uint64_t>, limit + 1> counts;

    Census(int max_size, int min_width) : max_size(max_size), min_width(min_width) {}

    void visit(const Tableau& prefix, int size, int excess) {
        if (size == max_size) {
            return;
        }

        for (int above = 0; above <= size; ++above) {
            ++attempts[size + 1];
            Tableau child = prefix;
            int row = child.append(size, above);
            int next_excess = excess + above - row;
            assert(row <= above);
            int width = child.lengths[0];
            int final_width = std::max(width, min_width);

            // A qualifying descendant has at least this rectangle.
            if (next_excess + 1 > max_size / final_width) {
                continue;
            }
            int missing = 0;
            for (int r = 0; r <= next_excess; ++r) {
                missing += final_width - child.lengths[r];
            }
            if (size + 1 + missing > max_size) {
                continue;
            }

            ++kept[size + 1];
            if (width >= min_width && child.lengths[next_excess] == width) {
                ++counts[size + 1][{child.shape(), next_excess}];
            }
            visit(child, size + 1, next_excess);
        }
    }

    void print() const {
        std::cout << "n,rows,delta,count\n";
        std::cerr << "n,attempts,kept\n";
        for (int size = 1; size <= max_size; ++size) {
            std::cerr << size << ',' << attempts[size] << ',' << kept[size] << '\n';
            for (const auto& [key, count] : counts[size]) {
                std::cout << size << ',' << key.first << ',' << key.second << ','
                          << count << '\n';
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: census MAX_SIZE MIN_WIDTH\n";
        return 2;
    }
    const int max_size = std::stoi(argv[1]);
    const int min_width = std::stoi(argv[2]);
    if (min_width < 2 || max_size < min_width || max_size > limit) {
        std::cerr << "require 2 <= MIN_WIDTH <= MAX_SIZE <= " << limit << '\n';
        return 2;
    }
    Census census(max_size, min_width);
    census.visit(Tableau{}, 0, 0);
    census.print();
}
