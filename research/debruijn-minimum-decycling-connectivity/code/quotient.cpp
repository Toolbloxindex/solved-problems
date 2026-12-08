#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Bits = std::array<uint64_t, 4>;
using Weights = std::array<int, 256>;

struct Hash {
    size_t operator()(const Bits& words) const {
        uint64_t hash = 0;
        for (auto word : words) {
            word ^= word >> 30;
            word *= 0xbf58476d1ce4e5b9ULL;
            word ^= word >> 27;
            word *= 0x94d049bb133111ebULL;
            hash = hash * 0x9e3779b97f4a7c15ULL + (word ^ (word >> 31));
        }
        return hash;
    }
};

struct Graph {
    int n, m;
    int tail(int e) const { return e >> 1; }
    int head(int e) const { return e & (n - 1); }
    int incoming(int v, int a) const { return v + a * n; }
    int outgoing(int v, int a) const { return 2 * v + a; }

    Weights decode(const Bits& b) const {
        Weights x{};
        for (int e = 0; e < m; ++e)
            x[e] = int((b[e / 64] >> (e % 64)) & 1);
        return x;
    }

    Bits canonical(const Weights& x) const {
        // A queue-based shortest path algorithm. Inputs can have negative edges
        // but every directed cycle has strictly positive total weight.
        std::array<int, 128> d;
        d.fill(9999);
        d[0] = 0;
        std::array<bool, 128> queued{};
        std::array<int, 128> queue{};
        uint64_t read = 0, write = 1;
        queued[0] = true;
        while (read < write) {
            int u = queue[read++ % n];
            queued[u] = false;
            for (int a = 0; a < 2; ++a) {
                int e = outgoing(u, a), v = head(e);
                if (d[v] <= d[u] + x[e]) continue;
                d[v] = d[u] + x[e];
                if (!queued[v]) {
                    queued[v] = true;
                    queue[write++ % n] = v;
                }
            }
        }
        Bits result{};
        for (int e = 0; e < m; ++e) {
            int value = x[e] + d[tail(e)] - d[head(e)];
            assert(value == 0 || value == 1);
            result[e / 64] |= uint64_t(value) << (e % 64);
        }
        return result;
    }

    std::vector<int> available(const Weights& x) const {
        std::array<int, 128> indegree{}, order{};
        std::array<uint64_t, 128> after{}, before{};
        std::array<uint64_t, 256> selected{};
        int count = 0;
        uint64_t bit = 1;
        for (int e = 0; e < m; ++e) {
            if (x[e]) {
                assert(bit != 0);
                selected[e] = bit;
                after[head(e)] |= bit;
                before[tail(e)] |= bit;
                bit <<= 1;
            } else {
                ++indegree[head(e)];
            }
        }
        for (int u = 0; u < n; ++u)
            if (indegree[u] == 0) order[count++] = u;
        for (int i = 0; i < count; ++i) {
            int u = order[i];
            for (int a = 0; a < 2; ++a) {
                int e = outgoing(u, a), v = head(e);
                if (x[e]) continue;
                after[v] |= after[u];
                if (--indegree[v] == 0) order[count++] = v;
            }
        }
        assert(count == n);
        for (int i = count - 1; i >= 0; --i) {
            int u = order[i];
            for (int a = 0; a < 2; ++a) {
                int e = outgoing(u, a);
                if (!x[e]) before[u] |= before[head(e)];
            }
        }
        std::vector<int> moves;
        for (int f = 1; f < n - 1; ++f) {
            for (int a = 0; a < 2; ++a) {
                int e = incoming(f, a), g = outgoing(f, 1 - a);
                // Bit of the unique selected word on a constrained cycle.
                uint64_t lhs = x[e] ? selected[e] : after[tail(e)];
                uint64_t rhs = x[g] ? selected[g] : before[head(g)];
                if (!(lhs & rhs)) moves.push_back(2 * f + a);
            }
        }
        return moves;
    }

    Bits step(Weights x, int move) const {
        int f = move / 2, a = move % 2;
        --x[incoming(f, a)];
        ++x[outgoing(f, a)];
        return canonical(x);
    }
};

struct Node {
    Bits bits;
    int parent;
    int move;
    int depth;
    int hamming;
    int earliest_lower = -1;
};

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: quotient k seed.txt output.tsv\n";
        return 2;
    }
    int k = std::stoi(argv[1]);
    if (k < 2 || k > 8) return 2;
    Graph graph{1 << (k - 1), 1 << k};
    std::ifstream input(argv[2]);
    assert(input.is_open());
    Weights seed{};
    int word;
    while (input >> word) {
        assert(word >= 0 && word < graph.m && seed[word] == 0);
        seed[word] = 1;
    }
    assert(input.eof());
    Bits root = graph.canonical(seed);
    auto hamming = [&](const Bits& bits) {
        int value = 0;
        for (int i = 0; i < 4; ++i)
            value += __builtin_popcountll(bits[i] ^ root[i]);
        return value;
    };
    (void) graph.available(seed);
    std::vector<Node> nodes{{root, -1, -1, 0, 0}};
    std::unordered_map<Bits, int, Hash> index{{root, 0}};
    uint64_t arcs = 0;
    int max_depth = 0, no_hamming_descent = 0;
    for (size_t i = 0; i < nodes.size(); ++i) {
        Node node = nodes[i];
        Weights x = graph.decode(node.bits);
        auto moves = graph.available(x);
        arcs += moves.size();
        max_depth = std::max(max_depth, node.depth);
        for (int move : moves) {
            Bits bits = graph.step(x, move);
            int next = int(nodes.size());
            if (index.emplace(bits, next).second)
                nodes.push_back({bits, int(i), move, node.depth + 1, hamming(bits)});
            if (hamming(bits) < node.hamming)
                nodes[i].earliest_lower = move;
        }
        if (i && nodes[i].earliest_lower == -1) ++no_hamming_descent;
    }
    std::ofstream out(argv[3]);
    assert(out.is_open());
    for (const Node& node : nodes) {
        for (uint64_t word : node.bits)
            out << std::hex << std::setfill('0') << std::setw(16) << word;
        out << std::dec << '\t' << node.parent << '\t' << node.move
            << '\t' << node.depth << '\t' << node.hamming
            << '\t' << node.earliest_lower << '\n';
    }
    out.close();
    assert(out.good());
    std::cout << "k=" << k << " reachable=" << nodes.size()
              << " directed_labeled_arcs=" << arcs << " max_depth=" << max_depth
              << " nonroot_without_hamming_descent=" << no_hamming_descent << '\n';
}
