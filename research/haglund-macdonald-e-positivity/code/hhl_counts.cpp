// Haglund–Haiman–Loehr fillings of a French partition, counted by (inv, maj).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct Descent {
    int upper, lower, arm, height;
};

void emit_monomials(const vector<uint32_t>& counts, int left, int cap,
                    int used, int cuts, int n, int inv_max, int maj_max,
                    vector<int>& parts) {
    if (left == 0) {
        for (int j = 0; j < static_cast<int>(parts.size()); ++j) {
            if (j) cout << ',';
            cout << parts[j];
        }
        const int stride = (inv_max + 1) * (maj_max + 1);
        for (int inv = 0; inv <= inv_max; ++inv) {
            for (int maj = 0; maj <= maj_max; ++maj) {
                auto count = counts[cuts * stride + inv * (maj_max + 1) + maj];
                if (count) cout << ' ' << inv << ',' << maj << ',' << count;
            }
        }
        cout << '\n';
        return;
    }
    for (int part = min(left, cap); part >= 1; --part) {
        int new_used = used + part;
        int new_cuts = new_used == n ? cuts : cuts | (1 << (new_used - 1));
        parts.push_back(part);
        emit_monomials(counts, left - part, part, new_used, new_cuts, n,
                       inv_max, maj_max, parts);
        parts.pop_back();
    }
}

int main(int argc, char** argv) {
    vector<int> shape;
    for (int i = 1; i < argc; ++i) shape.push_back(stoi(argv[i]));
    const int n = accumulate(shape.begin(), shape.end(), 0);
    if (n < 1 || n > 12 || shape.back() <= 0 ||
        !is_sorted(shape.begin(), shape.end(), greater<int>())) {
        throw invalid_argument("supply a partition of size 1 through 12");
    }
    vector<int> offset(shape.size(), 0);
    int next = 0;
    int inv_max = 0;
    int maj_max = 0;
    for (int row = static_cast<int>(shape.size()) - 1; row >= 0; --row) {
        offset[row] = next;
        next += shape[row];
        inv_max += shape[row] * (shape[row] - 1) / 2;
        maj_max += row * shape[row];
    }
    vector<pair<int, int>> attacks;
    vector<Descent> descents;
    for (int row = 0; row < static_cast<int>(shape.size()); ++row) {
        for (int col = 0; col < shape[row]; ++col) {
            int cell = offset[row] + col;
            for (int right = col + 1; right < shape[row]; ++right) {
                attacks.emplace_back(cell, offset[row] + right);
            }
            if (row == 0) continue;
            for (int left = 0; left < col; ++left) {
                attacks.emplace_back(cell, offset[row - 1] + left);
            }
            int height = 1;
            while (row + height < static_cast<int>(shape.size()) &&
                   shape[row + height] > col) ++height;
            descents.push_back({cell, offset[row - 1] + col, shape[row] - col - 1, height});
        }
    }
    const int stride = (inv_max + 1) * (maj_max + 1);
    const int masks = 1 << (n - 1);
    vector<uint32_t> counts(masks * stride);
    vector<int> cell_of_label(n), label_of_cell(n);
    iota(cell_of_label.begin(), cell_of_label.end(), 0);
    do {
        for (int label = 0; label < n; ++label) label_of_cell[cell_of_label[label]] = label;
        int descents_of_reading_word = 0;
        for (int label = 0; label + 1 < n; ++label) {
            if (cell_of_label[label] > cell_of_label[label + 1]) {
                descents_of_reading_word |= 1 << label;
            }
        }
        int inv = 0, maj = 0;
        for (auto [first, second] : attacks) inv += label_of_cell[first] > label_of_cell[second];
        for (auto [upper, lower, arm, height] : descents) {
            if (label_of_cell[upper] > label_of_cell[lower]) {
                inv -= arm;
                maj += height;
            }
        }
        assert(0 <= inv && inv <= inv_max && 0 <= maj && maj <= maj_max);
        ++counts[descents_of_reading_word * stride + inv * (maj_max + 1) + maj];
    } while (next_permutation(cell_of_label.begin(), cell_of_label.end()));

    // A standard filling unstandardizes to this weight iff its inverse
    // descent set is contained in the set of cuts between equal-letter blocks.
    for (int bit = 1; bit < masks; bit <<= 1) {
        for (int mask = 0; mask < masks; ++mask) {
            if (!(mask & bit)) continue;
            for (int i = 0; i < stride; ++i) {
                counts[mask * stride + i] += counts[(mask ^ bit) * stride + i];
            }
        }
    }
    vector<int> parts;
    emit_monomials(counts, n, n, 0, 0, n, inv_max, maj_max, parts);
}
