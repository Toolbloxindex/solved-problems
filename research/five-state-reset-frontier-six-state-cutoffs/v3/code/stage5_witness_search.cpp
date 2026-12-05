// Deterministic heuristic lower-witness search; never supplies an upper bound.
// Arguments: threshold, runs, iterations per run, seed, output alphabet path.
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int full = 63;
using Mask = uint64_t;
using Labels = std::array<int, 64>;
struct Letter {
    int id;
    std::array<uint8_t, 64> to;
};
std::vector<Letter> letters;
std::array<std::array<std::vector<int>, 64>, 64> edge;
std::vector<int> movable;
Mask bit(int s) { return Mask(1) << s; }
int pop(Mask& m) {
    int s = std::countr_zero(m);
    m &= m - 1;
    return s;
}
void prepare() {
    for (int s = 1; s < full; ++s)
        if (!std::has_single_bit(unsigned(s))) movable.push_back(s);
    for (int id = 0; id < 46656; ++id) {
        int digit[6]{}, remainder = id;
        bool identity = true;
        for (int i = 0; i < 6; ++i, remainder /= 6) {
            digit[i] = remainder % 6;
            identity &= digit[i] == i;
        }
        if (identity) continue;
        Letter f{id, {}};
        for (int s = 1; s <= full; ++s)
            f.to[s] = f.to[s & (s - 1)] | (1 << digit[std::countr_zero(unsigned(s))]);
        int index = letters.size();
        letters.push_back(f);
        for (int s = 1; s <= full; ++s)
            if (s != f.to[s]) edge[s][f.to[s]].push_back(index);
    }
}
struct Profile {
    Labels d{};
    std::vector<uint8_t> violations;
    int score = 0;

    explicit Profile(int target) : violations(letters.size()) {
        for (int s = 1; s <= full; ++s) d[s] = std::min(target, std::popcount(unsigned(s)) - 1);
        d[full] = target;
        for (size_t i = 0; i < letters.size(); ++i) {
            for (int s = 1; s <= full; ++s) violations[i] += d[s] > d[letters[i].to[s]] + 1;
            score += violations[i] == 0;
        }
    }
    bool allowed(int s, int change, int target) const {
        int v = d[s] + change;
        if (v < 1 || v > target) return false;
        for (int b = 1; b <= full; b <<= 1)
            if (change < 0 ? ((s & b) && d[s & ~b] > v) : (!(s & b) && d[s | b] < v)) return false;
        return true;
    }
    void adjust(const std::vector<int>& support, int delta) {
        for (int i : support) {
            const int old = violations[i];
            violations[i] = old + delta;
            score += int(violations[i] == 0) - int(old == 0);
        }
    }
    void step(int s, int change) {
        int old = d[s], value = old + change;
        for (int t = 1; t <= full; ++t) {
            if (t == s) continue;
            if ((old > d[t] + 1) != (value > d[t] + 1)) adjust(edge[s][t], change);
            if ((d[t] > old + 1) != (d[t] > value + 1)) adjust(edge[t][s], -change);
        }
        d[s] = value;
    }
    int exact_length(int limit) const {
        Mask seen = bit(full), current = seen;
        for (int j = 1; j <= limit && current; ++j) {
            Mask next = 0;
            for (Mask from = current; from;) {
                int s = pop(from);
                for (int t = 1; t <= full; ++t) {
                    if ((seen | next) & bit(t)) continue;
                    for (int i : edge[s][t]) if (!violations[i]) {
                        if (std::has_single_bit(unsigned(t))) return j;
                        next |= bit(t);
                        break;
                    }
                }
            }
            seen |= next;
            current = next;
        }
        return -1;
    }
    void save(const char* path) const {
        std::ofstream out(path);
        for (size_t i = 0; i < letters.size(); ++i)
            if (!violations[i]) out << letters[i].id << '\n';
        if (!(out << std::flush)) std::abort();
    }
};
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const int threshold = std::atoi(argv[1]);
    const int runs = std::atoi(argv[2]);
    const int iterations = std::atoi(argv[3]);
    if (threshold < 3 || threshold > 13 || runs < 1 || iterations < 1) return 2;
    std::mt19937_64 random(std::strtoull(argv[4], nullptr, 10));
    std::uniform_real_distribution<double> uniform(0, 1);
    prepare();
    int incumbent = 0, relaxed = 0;
    for (int run = 0; run < runs; ++run) {
        Profile candidate(threshold);
        for (int j = 0; j <= iterations; ++j) {
            if (candidate.score > incumbent && candidate.exact_length(threshold) == threshold) {
                incumbent = candidate.score;
                candidate.save(argv[5]);
                std::cout << "exact=" << incumbent << " run=" << run << " step=" << j << std::endl;
            }
            relaxed = std::max(relaxed, candidate.score);
            int s = movable[random() % movable.size()];
            int change = random() % 2 ? 1 : -1;
            if (!candidate.allowed(s, change, threshold)) continue;
            double temperature = 220.0 * std::pow(0.004, double(j) / iterations);
            int old_score = candidate.score;
            candidate.step(s, change);
            const int delta = candidate.score - old_score;
            if (delta < 0 && uniform(random) > std::exp(delta / temperature)) candidate.step(s, -change);
        }
        std::cout << "run=" << run << " relaxed=" << relaxed << " exact=" << incumbent << std::endl;
    }
}
