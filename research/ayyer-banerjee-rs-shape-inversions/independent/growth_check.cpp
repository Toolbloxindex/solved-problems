// Independent exhaustive check using Fomin, Schensted Algorithms for Dual
// Graded Graphs, Algorithm 4.2.3 (doi:10.1023/A:1022404807578).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

constexpr int max_size = 10;
using Rows = std::array<int, max_size + 2>;
using Count = std::uint64_t;

// Propagate the row numbers labelling horizontal and vertical edges of the
// permutation matrix. A zero label means that the shape did not grow.
Rows growth_rows(const std::vector<int>& word) {
    Rows vertical{};
    Rows added{};
    const int n = static_cast<int>(word.size());
    for (int i = 0; i < n; ++i) {
        int horizontal = 0;
        for (int value = 1; value <= n; ++value) {
            if (value == word[i] ||
                (horizontal != 0 && horizontal == vertical[value])) {
                ++horizontal;
                ++vertical[value];
            }
        }
        assert(horizontal > 0);
        added[i] = horizontal;
    }
    return added;
}

int component_root(Rows& parent, int v) {
    while (parent[v] != v) {
        v = parent[v];
    }
    return v;
}

int factorial(int n) {
    int product = 1;
    for (int i = 2; i <= n; ++i) {
        product *= i;
    }
    return product;
}

int column_orderings(const Rows& rows) {
    int denominator = 1;
    for (int row = 1; rows[row] != 0; ++row) {
        denominator *= factorial(rows[row] - rows[row + 1]);
    }
    return factorial(rows[1]) / denominator;
}

int main() {
    std::cout << "n,permutations,degree_one_shapes,admissible_pairs,"
                 "width_ge_three_pairs,width_ge_three_words,bound_equalities\n";
    std::vector<int> witness{3, 6, 4, 1, 7, 2, 5};
    assert((growth_rows(witness) == Rows{1, 1, 2, 3, 1, 2, 2}));
    for (int n = 1; n <= max_size; ++n) {
        std::vector<int> word(n);
        std::iota(word.begin(), word.end(), 1);
        std::map<Rows, Rows> histogram;
        Count permutations = 0;
        Count equalities = 0;
        do {
            const Rows added = growth_rows(word);
            Rows shape{};
            Rows parent{};
            std::iota(parent.begin(), parent.end(), 0);
            int inversions = 0;
            int components = 0;
            int minimum = 0;
            int previous_slack = 0;
            for (int j = 0; j < n; ++j) {
                ++components;
                for (int i = 0; i < j; ++i) {
                    if (word[i] > word[j]) {
                        ++inversions;
                        const int a = component_root(parent, i);
                        const int b = component_root(parent, j);
                        if (a != b) {
                            parent[b] = a;
                            --components;
                        }
                    }
                }
                ++shape[added[j]];
                minimum += added[j] - 1;
                // The inversion graph has exactly the direct-sum components.
                const int slack = inversions - minimum - shape[1] + components;
                assert(slack >= previous_slack);
                previous_slack = slack;
            }
            equalities += previous_slack == 0;
            ++permutations;
            const int d = inversions - minimum;
            int shortest = 1;
            while (shape[shortest + 1] == shape[1]) {
                ++shortest;
            }
            if (d < shortest) {
                ++histogram[shape][d];
            }
            if (n == 3 && shape == Rows{0, 2, 1} && d == 1) {
                // The strict cutoff fails at equality in this smallest example.
                ++histogram[shape][d];
            }
        } while (std::next_permutation(word.begin(), word.end()));
        assert(permutations == static_cast<Count>(factorial(n)));

        int degree_one_shapes = 0;
        int admissible_pairs = 0;
        int wider_pairs = 0;
        Count wider_words = 0;
        for (const auto& [shape, counts] : histogram) {
            int shortest = 1;
            while (shape[shortest + 1] == shape[1]) {
                ++shortest;
            }
            const int colors = 2 * (shape[1] - 1);
            Rows predicted{1};
            for (int size = 1; size < shortest; ++size) {
                for (int color = 0; color < colors; ++color) {
                    for (int d = size; d < shortest; ++d) {
                        predicted[d] += predicted[d - size];
                    }
                }
            }
            const int orders = column_orderings(shape);
            for (int d = 0; d < shortest; ++d) {
                assert(counts[d] == orders * predicted[d]);
                if (shape[1] >= 3) {
                    ++wider_pairs;
                    wider_words += counts[d];
                }
            }
            if (n == 3 && shape == Rows{0, 2, 1}) {
                assert(counts[1] == 2 && colors * orders == 4);
            }
            admissible_pairs += shortest;
            degree_one_shapes += shortest >= 2;
        }
        std::cout << n << ',' << permutations << ',' << degree_one_shapes
                  << ',' << admissible_pairs << ',' << wider_pairs << ','
                  << wider_words << ',' << equalities << '\n';
    }
}
