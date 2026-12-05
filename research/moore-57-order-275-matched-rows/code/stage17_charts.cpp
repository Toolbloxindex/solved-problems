// SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Word = std::array<int, 5>;
using Histogram = std::array<int, 10>;

int mod(int value) { return (value % 5 + 5) % 5; }

Word canonical(const Word& chart) {
    Word result = chart;
    for (int r = 1; r < 5; ++r) {
        Word shifted{};
        for (int s = 0; s < 5; ++s) shifted[s] = mod(chart[(s+r)%5] - chart[r]);
        if (shifted < result) result = shifted;
    }
    return result;
}

class Search {
    std::vector<Histogram> histograms;
    std::vector<std::set<Word>> charts;
    std::array<int, 5> choices{};
    std::set<std::pair<Word, std::array<Word, 5>>> profiles;
    unsigned count = 0;

    void expand(const Word& affine, std::array<Word, 5>& words, int n) {
        if (n == 5) {
            auto sorted = words;
            std::sort(sorted.begin(), sorted.end());
            profiles.emplace(affine, sorted);
            return;
        }
        for (const auto& chart : charts[choices[n]]) {
            words[n] = chart;
            expand(affine, words, n+1);
        }
    }

    void visit(Histogram sum, int n, int low) {
        if (n == 5) {
            Word affine{};
            for (int d = 0; d < 5; ++d) {
                if (sum[d] % 5 || sum[d] != sum[d+5]) return;
                affine[d] = 2 - sum[d]/5;
            }
            ++count;
            std::array<Word, 5> words{};
            expand(affine, words, 0);
            return;
        }
        for (int i = low; i < static_cast<int>(histograms.size()); ++i) {
            auto next = sum;
            bool fits = true;
            for (int d = 0; d < 10; ++d) {
                next[d] += histograms[i][d];
                if (next[d] > 10) { fits = false; break; }
            }
            if (!fits) continue;
            choices[n] = i;
            visit(next, n+1, i);
        }
    }

public:
    void run() {
        std::map<Histogram, std::set<Word>> groups;
        for (int index = 0; index < 625; ++index) {
            Word chart{};
            int digits = index;
            for (int s = 1; s < 5; ++s) { chart[s] = digits % 5; digits /= 5; }
            bool linear = true;
            for (int s = 2; s < 5; ++s) linear &= chart[s] == mod(chart[1]*s);
            if (linear) continue;
            Histogram h{};
            for (int s = 0; s < 5; ++s) {
                ++h[mod(chart[(s+1)%5] - chart[s])];
                ++h[5 + mod(3*(chart[(s+2)%5] - chart[s]))];
            }
            groups[h].insert(canonical(chart));
        }
        for (const auto& [h, words] : groups) {
            histograms.push_back(h);
            charts.push_back(words);
        }
        visit({}, 0, 0);
        std::cout << groups.size() << ' ' << count << ' ' << profiles.size() << '\n';
        for (const auto& [affine, words] : profiles) {
            for (int value : affine) std::cout << value;
            for (const auto& word : words) {
                std::cout << ' ';
                for (int value : word) std::cout << value;
            }
            std::cout << '\n';
        }
    }
};

int main() { Search{}.run(); }
