// SPDX-License-Identifier: Apache-2.0
// Exactly five nonaffine charts, nonzero quartic support, two matched edges.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Word = std::array<int, 5>;
using Row = std::array<int, 10>;
using Mixed = std::array<Row, 4>;
using Limits = std::array<int, 3>;
using Option = std::pair<Word, Limits>;
using Key = std::array<int, 10>;
using Chart = std::pair<int, Word>;
using Profile = std::array<Chart, 5>;
constexpr Limits caps{1, 1, 1};

int mod5(int x) { return (x % 5 + 5) % 5; }

int encode(const Word& hist) {
    int code = 0;
    for (int count : hist) code = 6 * code + count;
    return code;
}

Word decode(int code) {
    Word hist{};
    for (int s = 4; s >= 0; --s) {
        hist[s] = code % 6;
        code /= 6;
    }
    return hist;
}

std::array<int, 5> signatures(const Word& chart) {
    std::array<int, 5> result{};
    for (int i = 1; i < 5; ++i) {
        Word hist{};
        for (int s = 0; s < 5; ++s) ++hist[mod5(chart[s] - i*s)];
        int best = encode(hist);
        for (int shift = 1; shift < 5; ++shift) {
            std::rotate(hist.begin(), hist.begin() + 1, hist.end());
            best = std::min(best, encode(hist));
        }
        result[i] = best;
    }
    return result;
}

class RowCover {
    std::map<int, std::vector<Option>> local;
    std::map<Key, bool> cache;

    const std::vector<Option>& options(int entry) {
        auto [it, fresh] = local.try_emplace(entry);
        if (!fresh) return it->second;
        int n = entry % 4;
        auto hist = decode(entry / 4);
        std::set<Option> answer;
        int combinations = n == 1 ? 5 : n == 2 ? 25 : 125;
        for (int code = 0; code < combinations; ++code) {
            auto digits = code;
            std::array<int, 3> offsets{};
            Word contribution{};
            Limits uses{};
            for (int k = 0; k < n; ++k) {
                offsets[k] = digits % 5;
                digits /= 5;
                for (int c = 0; c < 5; ++c)
                    contribution[c] += hist[mod5(c - offsets[k])];
                for (int j = 0; j < k; ++j) {
                    int d = mod5(offsets[k] - offsets[j]);
                    ++uses[std::min(d, 5-d)];
                }
            }
            if (*std::max_element(uses.begin(), uses.end()) <= 1)
                answer.emplace(contribution, uses);
        }
        it->second.assign(answer.begin(), answer.end());
        return it->second;
    }

    static bool fill(const std::vector<const std::vector<Option>*>& domains,
                     unsigned at, const Word& target, const Limits& limits) {
        if (at == domains.size()) return target == Word{} && limits == Limits{};
        for (const auto& [values, uses] : *domains[at]) {
            Word rest{};
            Limits left{};
            for (int c = 0; c < 5; ++c) rest[c] = target[c] - values[c];
            for (int c = 0; c < 3; ++c) left[c] = limits[c] - uses[c];
            if (*std::min_element(rest.begin(), rest.end()) >= 0 &&
                *std::min_element(left.begin(), left.end()) >= 0 &&
                fill(domains, at + 1, rest, left)) return true;
        }
        return false;
    }

public:
    bool test(const Row& row, const std::array<std::array<int, 5>, 10>& charts, int i) {
        Key key{};
        for (int j = 0; j < 10; ++j)
            if (row[j]) key[j] = 4 * charts[j][i] + row[j];
        std::sort(key.begin(), key.end());
        auto [it, fresh] = cache.try_emplace(key, false);
        if (!fresh) return it->second;
        std::vector<const std::vector<Option>*> domains;
        for (int number : key) if (number) domains.push_back(&options(number));
        std::sort(domains.begin(), domains.end(), [](const auto* a, const auto* b) {
            return a->size() < b->size();
        });
        return it->second = fill(domains, 0, {9, 9, 9, 9, 9}, caps);
    }
};

int main() {
    int histograms, multisets, count;
    std::cin >> histograms >> multisets >> count;
    assert(histograms == 71 && multisets == 1400 && count == 24380);
    std::map<Word, std::vector<Profile>> profiles;
    std::map<Word, std::array<int, 5>> signatures_by_word;
    for (int line = 0; line < count; ++line) {
        std::string affine;
        std::cin >> affine;
        assert(affine == "11111");
        Profile profile{};
        for (auto& [q, word] : profile) {
            std::string value;
            std::cin >> value;
            assert(value.size() == 5);
            for (int s = 0; s < 5; ++s) word[s] = value[s] - '0';
            for (int x : word) q -= x;
            q = mod5(q);
        }
        if (std::count_if(profile.begin(), profile.end(), [](const Chart& a) {
            return a.first != 0;
        }) != 4) continue;
        std::sort(profile.begin(), profile.end());
        Word q{};
        for (int j = 0; j < 5; ++j) {
            q[j] = profile[j].first;
            auto& word = profile[j].second;
            signatures_by_word.try_emplace(word, signatures(word));
        }
        profiles[q].push_back(profile);
    }
    std::array<std::array<int, 5>, 5> affine{};
    for (int d = 0; d < 5; ++d) {
        Word word{};
        for (int s = 0; s < 5; ++s) word[s] = mod5(d*s);
        affine[d] = signatures(word);
    }

    RowCover cover;
    int line;
    while (std::cin >> line) {
        Mixed v{};
        Row q{};
        for (auto& row : v) for (int& x : row) {
            std::cin >> x;
            assert(x >= 0 && x <= 3);
        }
        for (int& x : q) std::cin >> x;
        std::vector<int> zero, nonzero;
        Word key{};
        for (int j = 0; j < 10; ++j) (q[j] ? nonzero : zero).push_back(j);
        assert(nonzero.size() == 4 && zero.size() == 6);
        std::sort(nonzero.begin(), nonzero.end(), [&](int a, int b) { return q[a] < q[b]; });
        for (int j = 0; j < 4; ++j) key[j+1] = q[nonzero[j]];
        std::array<std::uint64_t, 5> counts{};
        for (auto profile : profiles.at(key)) {
            const auto free_chart = signatures_by_word.at(profile[0].second);
            do {
                bool fits = true;
                for (int j = 1; j < 5; ++j) fits &= profile[j].first == key[j];
                if (!fits) continue;
                std::array<std::array<int, 5>, 10> charts{};
                for (int j = 0; j < 4; ++j)
                    charts[nonzero[j]] = signatures_by_word.at(profile[j+1].second);
                for (int location : zero) {
                    charts[location] = free_chart;
                    std::array<int, 5> order{0, 1, 2, 3, 4};
                    do {
                        int d = 0;
                        for (int j : zero) if (j != location) charts[j] = affine[order[d++]];
                        for (const Word indices : {Word{1, 2, 4, 3}, Word{1, 3, 4, 2}}) {
                            ++counts[0];
                            for (int r = 0; r < 4; ++r) {
                                if (!cover.test(v[r], charts, indices[r])) break;
                                ++counts[r+1];
                            }
                        }
                    } while (std::next_permutation(order.begin(), order.end()));
                }
            } while (std::next_permutation(profile.begin() + 1, profile.end()));
        }
        std::cout << line;
        for (int x : q) std::cout << ' ' << x;
        for (auto n : counts) std::cout << ' ' << n;
        std::cout << '\n';
    }
}
