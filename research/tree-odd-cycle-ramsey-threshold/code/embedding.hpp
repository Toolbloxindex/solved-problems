#pragma once

#include <algorithm>
#include <bit>
#include <chrono>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = unsigned;
using Matrix = std::vector<std::vector<int>>;
using Graph = std::vector<Mask>;
using Clock = std::chrono::steady_clock;

struct Tree {
    std::vector<int> order, parent;
    Graph adj;

    explicit Tree(Graph pattern) : adj(std::move(pattern)) {
        const int n = adj.size();
        parent.assign(n, -1);
        int root = std::max_element(adj.begin(), adj.end(),
                       [](Mask a, Mask b) { return std::popcount(a) < std::popcount(b); })
                   - adj.begin();
        order.push_back(root);
        Mask unseen = ((1u << n) - 1) ^ (1u << root);
        for (size_t i = 0; i < order.size(); ++i) {
            for (Mask next = adj[order[i]] & unseen; next; next &= next - 1) {
                int v = std::countr_zero(next);
                parent[v] = order[i];
                order.push_back(v);
                unseen ^= 1u << v;
            }
        }
        if (unseen) throw std::runtime_error("Disconnected tree input");
    }

    bool embed(const Graph& red, std::vector<int>& image, size_t i, Mask unused) const {
        if (i == order.size()) return true;
        int v = order[i];
        Mask choices = unused;
        if (i) choices &= red[image[parent[v]]];
        for (; choices; choices &= choices - 1) {
            int u = std::countr_zero(choices);
            if (std::popcount(red[u]) < std::popcount(adj[v])) continue;
            image[v] = u;
            if (embed(red, image, i + 1, unused ^ (1u << u))) return true;
        }
        return false;
    }
};

inline bool cycle(const Graph& blue, std::vector<int>& tour, int depth, Mask unused) {
    if (depth == int(tour.size())) return (blue[tour.back()] >> tour[0]) & 1;
    if (std::popcount(unused) < int(tour.size()) - depth) return false;
    for (Mask choices = blue[tour[depth - 1]] & unused; choices; choices &= choices - 1) {
        int v = std::countr_zero(choices);
        tour[depth] = v;
        if (cycle(blue, tour, depth + 1, unused ^ (1u << v))) return true;
    }
    return false;
}
