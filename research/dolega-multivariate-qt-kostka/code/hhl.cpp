// Haglund–Haiman–Loehr, Definition 2.1 / Theorem 2.2 (math/0409538).
// Emit shape, weight, inv, maj and multiplicity for one total size.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Partition = std::vector<int>;

void partitions(int remaining, int bound, Partition& prefix,
                std::vector<Partition>& output) {
    if (remaining == 0) {
        output.push_back(prefix);
        return;
    }
    for (int part = std::min(bound, remaining); part > 0; --part) {
        prefix.push_back(part);
        partitions(remaining - part, part, prefix, output);
        prefix.pop_back();
    }
}

struct Cell {
    int row, column, arm, leg, above = -1;
    std::vector<int> earlier_attackers;
};

struct Enumeration {
    std::vector<Cell> cells;
    std::vector<int> entries;
    int side;
    std::vector<std::uint64_t> counts;

    Enumeration(const Partition& shape, int size)
        : entries(size), side(1 + size * (size - 1) / 2), counts(side * side) {
        // French diagram, reading from the top left. Row 0 is the bottom.
        for (int row = static_cast<int>(shape.size()) - 1; row >= 0; --row) {
            for (int column = 0; column < shape[row]; ++column) {
                int leg = 0;
                for (int upper = row + 1; upper < static_cast<int>(shape.size()); ++upper)
                    leg += shape[upper] > column;
                Cell cell{row, column, shape[row] - column - 1, leg, -1, {}};
                for (int i = 0; i < static_cast<int>(cells.size()); ++i) {
                    const Cell& other = cells[i];
                    if (other.row == row || (other.row == row + 1 && other.column > column))
                        cell.earlier_attackers.push_back(i);
                    if (other.row == row + 1 && other.column == column)
                        cell.above = i;
                }
                cells.push_back(cell);
            }
        }
    }

    void fill(int index, Partition& available, int inv, int maj) {
        if (index == static_cast<int>(cells.size())) {
            assert(0 <= inv && inv < side && 0 <= maj && maj < side);
            ++counts[inv * side + maj];
            return;
        }
        const Cell& cell = cells[index];
        for (int letter = 0; letter < static_cast<int>(available.size()); ++letter) {
            if (available[letter] == 0)
                continue;
            int next_inv = inv;
            int next_maj = maj;
            for (int attacker : cell.earlier_attackers)
                next_inv += entries[attacker] > letter;
            if (cell.above >= 0 && entries[cell.above] > letter) {
                next_inv -= cells[cell.above].arm;
                next_maj += cells[cell.above].leg + 1;
            }
            entries[index] = letter;
            --available[letter];
            fill(index + 1, available, next_inv, next_maj);
            ++available[letter];
        }
    }
};

void print(const Partition& partition) {
    for (std::size_t i = 0; i < partition.size(); ++i)
        std::cout << (i ? "," : "") << partition[i];
}

int main(int argc, char** argv) {
    if (argc != 2)
        throw std::invalid_argument("give a total size between 1 and 12");
    const int size = std::stoi(argv[1]);
    if (size < 1 || size > 12)
        throw std::invalid_argument("give a total size between 1 and 12");
    Partition prefix;
    std::vector<Partition> types;
    partitions(size, size, prefix, types);
    for (const Partition& shape : types) {
        Enumeration enumeration(shape, size);
        for (Partition weight : types) {
            std::fill(enumeration.counts.begin(), enumeration.counts.end(), 0);
            enumeration.fill(0, weight, 0, 0);
            for (int inv = 0; inv < enumeration.side; ++inv) {
                for (int maj = 0; maj < enumeration.side; ++maj) {
                    const auto count = enumeration.counts[inv * enumeration.side + maj];
                    if (count) {
                        print(shape);
                        std::cout << '\t';
                        print(weight);
                        std::cout << '\t' << inv << '\t' << maj << '\t' << count << '\n';
                    }
                }
            }
        }
    }
}
