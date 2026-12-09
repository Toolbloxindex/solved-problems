// Independent finite check: enumerate states by remaining quotas and use union-find.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>

using Key = std::array<int, 5>;
using State = std::uint64_t;
std::array<State, 16> power;

void enumerate(std::unordered_map<State, int>& nodes, Key& quota, int v, State code) {
    if (v == 16) {
        const int id = nodes.size();
        bool inserted = nodes.emplace(code, id).second;
        assert(inserted);
        return;
    }
    for (int c = 0; c <= 4; ++c) {
        if (!quota[c] || (c && !(v & (1 << (c - 1))))) continue;
        --quota[c];
        enumerate(nodes, quota, v + 1, code + c * power[v]);
        ++quota[c];
    }
}

int root(std::vector<int>& parents, int a) {
    while (a != parents[a]) {
        parents[a] = parents[parents[a]];
        a = parents[a];
    }
    return a;
}

unsigned check(Key quota) {
    std::unordered_map<State, int> nodes;
    enumerate(nodes, quota, 1, 0);
    std::vector<int> parents(nodes.size());
    std::iota(parents.begin(), parents.end(), 0);
    for (auto [state, id] : nodes) {
        for (int u = 1; u < 16; ++u) {
            if ((state / power[u]) % 5) continue;
            for (int b = 1; b < 16; b *= 2) {
                int v = u ^ b;
                if (!v) continue;
                unsigned color = (state / power[v]) % 5;
                if (color && (u & (1 << (color - 1)))) {
                    State neighbor = state - color * power[v] + color * power[u];
                    parents[root(parents, id)] = root(parents, nodes.at(neighbor));
                }
            }
        }
    }
    assert(!nodes.empty());
    for (int i = 0; i < (int)nodes.size(); ++i) assert(root(parents, i) == root(parents, 0));
    return nodes.size();
}

int main() {
    power[1] = 1;
    for (int v = 2; v <= 15; ++v) power[v] = 5 * power[v - 1];
    std::map<Key, int> instances;
    for (int a = 2; a <= 31; ++a)
    for (int b = a; a + b <= 31; ++b)
    for (int c = b; a + b + c <= 31; ++c)
    for (int d = c; a + b + c + d <= 31; ++d) {
        int e = 31 - a - b - c - d;
        if (e < d || a + b < 4 || a + b + c < 8 || a + b + c + d < 16) continue;
        std::array<int, 4> orig{a, b, c, d};
        // Cap all entries at t, then decrement leftmost entries equal to t.
        int t = 1;
        auto at_cap = [&](int cap) {
            int sum = 0;
            for (int x : orig) sum += std::min(x, cap);
            return sum;
        };
        while (at_cap(t) < 15) ++t;
        int surplus = at_cap(t) - 15;
        Key quota{e - 1, 0, 0, 0, 0};
        for (int i = 0; i < 4; ++i) {
            int value = std::min(orig[i], t);
            if (value == t && surplus > 0) {
                --value;
                --surplus;
            }
            quota[i + 1] = orig[i] - value;
        }
        assert(surplus == 0);
        std::sort(quota.begin() + 1, quota.end());
        ++instances[quota];
    }
    int inputs = 0;
    unsigned total = 0;
    std::cout << "vacancies r1 r2 r3 r4 ordered_signatures states\n";
    for (const auto& [key, count] : instances) {
        auto states = check(key);
        for (int v : key) std::cout << v << ' ';
        std::cout << count << ' ' << states << '\n';
        inputs += count;
        total += states;
    }
    std::cout << "total " << inputs << ' ' << instances.size() << ' ' << total << '\n';
}
