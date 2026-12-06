// Unpruned label extensions with exact, independent isomorphism deduplication.
#include "embedding.hpp"

#include <fstream>
#include <iostream>
#include <map>
#include <string>

using Signature = std::vector<std::vector<int>>;

Signature signature(const Graph& graph) {
    Signature result;
    for (Mask neighbors : graph) {
        std::vector<int> row = {std::popcount(neighbors)};
        for (; neighbors; neighbors &= neighbors - 1)
            row.push_back(std::popcount(graph[std::countr_zero(neighbors)]));
        std::sort(row.begin() + 1, row.end());
        result.push_back(std::move(row));
    }
    return result;
}

bool isomorphic(const Graph& a, const Graph& b, const Signature& sa, const Signature& sb,
                const std::vector<int>& order, std::vector<int>& image, int depth, Mask unused) {
    if (depth == int(order.size())) return true;
    int u = order[depth];
    for (Mask vertices = unused; vertices; vertices &= vertices - 1) {
        int v = std::countr_zero(vertices);
        if (sa[u] != sb[v]) continue;
        bool agrees = true;
        for (int i = 0; i < depth; ++i) {
            int w = order[i];
            if (((a[u] >> w) ^ (b[v] >> image[w])) & 1) {
                agrees = false;
                break;
            }
        }
        if (!agrees) continue;
        image[u] = v;
        if (isomorphic(a, b, sa, sb, order, image, depth + 1, unused ^ (1u << v)))
            return true;
    }
    return false;
}

bool novel(const Graph& graph, std::map<Signature, std::vector<Graph>>& table) {
    Signature local = signature(graph), key = local;
    std::sort(key.begin(), key.end());
    auto& bucket = table[key];
    std::vector<int> order, image(graph.size());
    for (int v = 0; v < int(graph.size()); ++v) order.push_back(v);
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        if (local[a] == local[b]) return a < b;
        auto occurrences = [&](int v) { return std::count(key.begin(), key.end(), local[v]); };
        return std::pair{occurrences(a), local[a]} < std::pair{occurrences(b), local[b]};
    });
    for (const Graph& old : bucket)
        if (isomorphic(graph, old, local, signature(old), order, image, 0,
                       (1u << graph.size()) - 1))
            return false;
    bucket.push_back(graph);
    return true;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: extensions N m n tree_edges.txt\n";
        return 2;
    }
    const int N = std::stoi(argv[1]), m = std::stoi(argv[2]), n = std::stoi(argv[3]);
    if (N < n || N > 16 || n < 2 || m < 3) return 2;
    std::ifstream input(argv[4]);
    Graph pattern(n);
    for (int i = 1; i < n; ++i) {
        int a, b;
        if (!(input >> a >> b) || a < 0 || a >= n || b < 0 || b >= n ||
            a == b || ((pattern[a] >> b) & 1)) return 2;
        pattern[a] |= 1u << b;
        pattern[b] |= 1u << a;
    }
    Tree tree(pattern);
    std::vector<int> image(n), tour(m);
    std::vector<Graph> layer = {{}};
    for (int size = 1; size <= N; ++size) {
        const auto start = Clock::now();
        Mask new_bit = 1u << (size - 1), all = (new_bit << 1) - 1;
        unsigned long long examined = 0;
        std::map<Signature, std::vector<Graph>> dedup;
        std::vector<Graph> next;
        for (const Graph& base : layer) {
            Graph red(size), blue(size);
            for (Mask neighbors = 0; neighbors < new_bit; ++neighbors) {
                ++examined;
                for (int a = 0; a < size - 1; ++a)
                    red[a] = base[a] | (((neighbors >> a) & 1) ? new_bit : 0);
                red.back() = neighbors;
                if (size >= n && tree.embed(red, image, 0, all)) continue;
                if (size >= m && size - 1 - std::popcount(neighbors) >= 2) {
                    for (int a = 0; a < size; ++a) blue[a] = all ^ (red[a] | (1u << a));
                    tour[0] = size - 1;
                    if (cycle(blue, tour, 1, new_bit - 1)) continue;
                }
                if (novel(red, dedup)) next.push_back(red);
            }
        }
        layer = std::move(next);
        std::cout << "order=" << size << " examined=" << examined << " kept=" << layer.size()
                  << " wall_seconds=" << std::chrono::duration<double>(Clock::now() - start).count()
                  << std::endl;
    }
}
