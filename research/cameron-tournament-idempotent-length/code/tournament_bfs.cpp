// Exact forward BFS of the Cayley graph, starting at the identity.
// The bit of each pair (i,j), i<j in lexicographic order, is 1 for i->j.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
constexpr int capacity = 8;
using Permutation = std::array<int, capacity>;

struct Order {
    int n;
    int states = 1;
    int identity = 0;
    int alpha = 0;
    Mask pi = 0, kappa = 0;
    std::array<int, capacity> radix{};
    std::array<std::array<Mask, capacity>, capacity> bit{};
    std::array<int, 1 << capacity> place_sum{};
    std::vector<std::pair<int, int>> pairs;
    std::vector<std::array<std::uint8_t, capacity>> fibres;
    std::vector<std::uint8_t> rank;

    explicit Order(int size) : n(size) {
        for (int i = 0; i < n; ++i) {
            radix[i] = states;
            identity += i * states;
            alpha += (i == 0 || i == n - 1 ? n - 1 : n - i - 1) * states;
            states *= n;
            for (int j = i + 1; j < n; ++j) {
                const Mask b = Mask(1) << pairs.size();
                bit[i][j] = bit[j][i] = b;
                pairs.emplace_back(i, j);
                if (j == i + 1) pi |= b;
                if (j - i <= n / 2) kappa |= b;
            }
        }
        for (unsigned subset = 1; subset < (1u << n); ++subset)
            place_sum[subset] = place_sum[subset & (subset - 1)] +
                                radix[std::countr_zero(subset)];
        fibres.resize(states);
        rank.resize(states);
        for (int state = 0; state < states; ++state) {
            int digits = state, image = 0;
            for (int i = 0; i < n; ++i) {
                const int value = digits % n;
                digits /= n;
                fibres[state][value] |= 1u << i;
                image |= 1u << value;
            }
            rank[state] = std::popcount(static_cast<unsigned>(image));
        }
    }

    bool edge(Mask orientation, int i, int j) const {
        return i != j && (bool(orientation & bit[i][j]) == (i < j));
    }

    std::vector<std::pair<int, int>> arcs(Mask orientation) const {
        std::vector<std::pair<int, int>> result;
        for (auto [i, j] : pairs)
            result.emplace_back(edge(orientation, i, j) ? std::pair{i, j} : std::pair{j, i});
        return result;
    }

    bool strong(Mask orientation) const {
        for (bool reverse : {false, true}) {
            unsigned reached = 1, todo = 1;
            while (todo != 0) {
                const int i = std::countr_zero(todo);
                todo &= todo - 1;
                for (int j = 0; j < n; ++j) {
                    const unsigned vertex = 1u << j;
                    if (!(reached & vertex) && (reverse ? edge(orientation, j, i)
                                                       : edge(orientation, i, j))) {
                        reached |= vertex;
                        todo |= vertex;
                    }
                }
            }
            if (reached != (1u << n) - 1) return false;
        }
        return true;
    }

    Mask relabel(Mask orientation, const Permutation &p) const {
        Mask result = 0;
        for (auto [i, j] : pairs)
            if (edge(orientation, p[i], p[j])) result |= bit[i][j];
        return result;
    }

    void evaluate(Mask orientation, Mask representative, const char *label) const {
        const auto edges = arcs(orientation);
        std::vector<std::int16_t> distance(states, -1);
        std::vector<int> queue;
        queue.reserve(states);
        std::array<int, capacity> maxima{};
        std::array<int, capacity> witnesses{};
        distance[identity] = 0;
        queue.push_back(identity);
        for (std::size_t front = 0; front < queue.size(); ++front) {
            const int state = queue[front];
            const int next_distance = distance[state] + 1;
            if (next_distance > INT16_MAX) throw std::runtime_error("distance overflow");
            for (auto [i, j] : edges) {
                const int child = state + (j - i) * place_sum[fibres[state][i]];
                if (distance[child] >= 0) continue;
                distance[child] = next_distance;
                queue.push_back(child);
                const int r = rank[child];
                if (next_distance > maxima[r]) {
                    maxima[r] = next_distance;
                    witnesses[r] = child;
                }
            }
        }
        int factorial = 1;
        for (int i = 2; i <= n; ++i) factorial *= i;
        if (queue.size() != static_cast<std::size_t>(states - factorial + 1))
            throw std::runtime_error("unexpected reachable count");

        std::cout << n << ',' << label << ',' << representative << ',' << orientation << ','
                  << queue.size() << ',' << distance[alpha];
        for (int r = 1; r < n; ++r) std::cout << ',' << maxima[r];
        for (int r = 1; r < n; ++r) std::cout << ',' << witnesses[r];
        std::cout << std::endl;
    }
};

int main(int argc, char **argv) {
    if (argc != 3) throw std::runtime_error("usage: tournament_bfs N all|named");
    const int n = std::stoi(argv[1]);
    const std::string mode = argv[2];
    if (n < 3 || n > capacity || (mode != "all" && mode != "named") ||
        (n > 7 && mode == "all"))
        throw std::runtime_error("all accepts 3..7; named accepts 3..8");

    const Order order(n);
    std::cout << "n,label,representative,mask,reached,alpha";
    for (int r = 1; r < n; ++r) std::cout << ",r" << r;
    for (int r = 1; r < n; ++r) std::cout << ",w" << r;
    std::cout << '\n';
    if (mode == "named") {
        order.evaluate(order.pi, order.pi, "pi");
        if (n % 2 == 1) order.evaluate(order.kappa, order.kappa, "kappa");
        return 0;
    }

    const Mask orientations = Mask(1) << order.pairs.size();
    std::vector<bool> seen(orientations);
    for (Mask orientation = 0; orientation < orientations; ++orientation) {
        if (seen[orientation]) continue;
        const bool strong = order.strong(orientation);
        bool has_pi = false, has_kappa = false;
        Permutation p{};
        std::iota(p.begin(), p.end(), 0);
        do {
            const Mask image = order.relabel(orientation, p);
            seen[image] = true;
            has_pi |= image == order.pi;
            has_kappa |= n % 2 == 1 && image == order.kappa;
        } while (std::next_permutation(p.begin(), p.begin() + n));
        if (!strong) continue;
        if (has_pi) order.evaluate(order.pi, orientation, "pi");
        else if (has_kappa) order.evaluate(order.kappa, orientation, "kappa");
        else order.evaluate(orientation, orientation, "other");
    }
}
