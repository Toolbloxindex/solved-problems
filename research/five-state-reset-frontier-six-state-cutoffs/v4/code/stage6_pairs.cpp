// Six-state pair-distance cutoff. Direct enumeration of pair distance labels,
// with state relabeling on the one-letter collapse graph and the anchored pair.
// IDs encode f(0) as the least significant digit. See STAGE-6.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int states = 6, pairs = 15, merged = pairs;
constexpr unsigned all_pairs = (1U << pairs) - 1;
using Mask = uint32_t;
using Word = uint64_t;
using Pool = std::vector<Word>;
struct Letter { int id; std::array<uint8_t, pairs> image; Mask collapsed; };
struct Edge {
    std::vector<std::pair<int, Word>> chunks;
    void add(int i) {
        if (chunks.empty() || chunks.back().first != i / 64) chunks.emplace_back(i / 64, 0);
        chunks.back().second |= Word(1) << (i % 64);
    }
    bool met(const Pool& pool) const {
        for (auto [i, bits] : chunks) if (pool[i] & bits) return true;
        return false;
    }
    void erase(Pool& pool, int& size) const {
        for (auto [i, bits] : chunks) {
            size -= std::popcount(pool[i] & bits);
            pool[i] &= ~bits;
        }
    }
};
struct Box { std::array<int, pairs> lower, upper; };
std::vector<Letter> letters;
std::vector<std::array<int, pairs>> symmetries;
std::array<std::array<int, states>, states> pair_index{};
std::array<std::pair<int,int>, pairs> endpoints{};
int threshold, cutoff;
bool synchronizing_only = false;
uint64_t nodes = 0, roots = 0, eligible_roots = 0;

Mask bit(int i) { return Mask(1) << i; }
int take(Mask& m) { int i = std::countr_zero(m); m &= m - 1; return i; }

void prepare() {
    int pair = 0;
    for (int i = 0; i < states; ++i) {
        pair_index[i][i] = merged;
        for (int j = i + 1; j < states; ++j) {
            pair_index[i][j] = pair_index[j][i] = pair;
            endpoints[pair++] = {i,j};
        }
    }
    for (int id = 0; id < 46656; ++id) {
        int f[states], digits = id;
        bool identity = true;
        for (int i = 0; i < states; ++i, digits /= states) {
            f[i] = digits % states;
            identity &= i == f[i];
        }
        if (identity) continue;
        Letter letter{id, {}, 0};
        for (int i = 0; i < pairs; ++i) {
            const auto [x,y] = endpoints[i];
            letter.image[i] = pair_index[f[x]][f[y]];
            if (letter.image[i] == merged) letter.collapsed |= bit(i);
        }
        letters.push_back(letter);
    }
    std::array<int, states> p;
    std::iota(p.begin(), p.end(), 0);
    do {
        auto& table = symmetries.emplace_back();
        for (int i = 0; i < pairs; ++i) {
            const auto [x,y] = endpoints[i];
            table[i] = pair_index[p[x]][p[y]];
        }
    } while (std::next_permutation(p.begin(), p.end()));
}
Mask rename(Mask graph, const std::array<int,pairs>& permutation) {
    Mask renamed = 0;
    while (graph) renamed |= bit(permutation[take(graph)]);
    return renamed;
}

struct Search {
    std::array<std::array<Edge,pairs>,pairs> edges;
    std::array<Edge,pairs> merges;
    std::array<Mask,pairs> outgoing{}, incoming{};
    std::vector<const Letter*> eligible;
    const Mask graph;
    const int anchor;

    Search(Mask graph, int anchor) : graph(graph), anchor(anchor) {}

    bool visit(const Box& box, const Pool& pool, int size) {
        if (size < cutoff) return false;
        for (Mask a = graph; a;) if (!merges[take(a)].met(pool)) return false;
        ++nodes;
        // Bounded reverse shortest paths seeded by the current upper intervals.
        // A conflict has an ambiguous intermediate vertex: any direct edge
        // violating the intervals was already deleted in the parent branch.
        auto distances = box.upper;
        std::array<Mask,32> queue{};
        std::array<int,pairs> successor;
        successor.fill(-1);
        for (int x = 0; x < pairs; ++x) queue[distances[x]] |= bit(x);
        int pivot = -1, split = 0;
        for (int d = 1; d < threshold && pivot < 0; ++d) {
            while (queue[d] && pivot < 0) {
                int y = take(queue[d]);
                if (distances[y] != d) continue;
                if (d < box.lower[y]) {
                    for (int x = successor[y], v = d - 1; x >= 0; x = successor[x], --v) {
                        if (box.lower[x] <= v && box.upper[x] > v) { pivot = x; split = v; }
                    }
                    assert(pivot >= 0);
                    break;
                }
                if (d + 1 >= threshold) continue;
                for (Mask a = incoming[y]; a;) {
                    int x = take(a);
                    if (distances[x] > d + 1 && edges[x][y].met(pool)) {
                        distances[x] = d + 1;
                        successor[x] = y;
                        queue[d + 1] |= bit(x);
                    }
                }
            }
        }
        if (pivot < 0) {
            if (synchronizing_only) {
                // A missing path in the full pool cannot appear in a subalphabet.
                Mask reached = graph, frontier = graph;
                while (frontier) {
                    const int y = take(frontier);
                    for (Mask a = incoming[y] & ~reached; a;) {
                        const int x = take(a);
                        if (edges[x][y].met(pool)) { reached |= bit(x); frontier |= bit(x); }
                    }
                }
                if (reached != all_pairs) return false;
            }
            std::cout << "WITNESS threshold=" << threshold << " size=" << size << " anchor=" << anchor
                      << " graph=" << graph << " nodes=" << nodes << " ids";
            for (size_t i = 0; i < eligible.size(); ++i)
                if (pool[i/64] & (Word(1) << (i%64))) std::cout << ' ' << eligible[i]->id;
            std::cout << '\n';
            return true;
        }
        Box child = box;
        child.upper[pivot] = split;
        Pool smaller = pool;
        int count = size;
        for (Mask a = incoming[pivot]; a && count >= cutoff;) {
            int x = take(a);
            if (box.lower[x] > split + 1) edges[x][pivot].erase(smaller, count);
        }
        if (visit(child, smaller, count)) return true;
        child = box;
        child.lower[pivot] = split + 1;
        smaller = pool;
        count = size;
        for (Mask a = outgoing[pivot]; a && count >= cutoff;) {
            int y = take(a);
            if (box.upper[y] < split) edges[pivot][y].erase(smaller, count);
        }
        return visit(child, smaller, count);
    }

    bool run() {
        if (graph & bit(anchor)) return false;
        Box box;
        for (int x = 0; x < pairs; ++x) {
            box.lower[x] = graph & bit(x) ? 1 : 2;
            box.upper[x] = graph & bit(x) ? 1 : threshold;
        }
        box.lower[anchor] = threshold;
        for (const Letter& f : letters) {
            if (f.collapsed & ~graph) continue;
            int x = anchor;
            bool keep = true;
            for (int j = 1; j <= threshold - 2; ++j) {
                x = f.image[x];
                if (x == merged || (graph & bit(x))) { keep = false; break; }
            }
            if (keep) eligible.push_back(&f);
        }
        const int size = int(eligible.size());
        if (size < cutoff) return false;
        ++eligible_roots;
        for (int i = 0; i < size; ++i) {
            for (int x = 0; x < pairs; ++x) {
                const int y = eligible[i]->image[x];
                if (y == merged) { merges[x].add(i); continue; }
                if (y == x) continue;
                assert(box.lower[x] <= box.upper[y] + 1);
                outgoing[x] |= bit(y);
                incoming[y] |= bit(x);
                edges[x][y].add(i);
            }
        }
        Pool pool((size + 63) / 64, ~Word(0));
        if (size % 64) pool.back() = (Word(1) << (size % 64)) - 1;
        return visit(box, pool, size);
    }
};
}

int main(int argc, char** argv) {
    if (argc != 3 && (argc != 4 || std::string(argv[3]) != "sync")) return 2;
    synchronizing_only = argc == 4;
    threshold = std::stoi(argv[1]);
    cutoff = std::stoi(argv[2]);
    if (threshold < 3 || threshold > 16 || cutoff < 1) return 2;
    prepare();
    std::array<bool, 1 << pairs> seen{};
    int graphs = 0;
    for (Mask graph = 0; graph <= all_pairs; ++graph) {
        if (seen[graph]) continue;
        ++graphs;
        Mask unseen_anchors = all_pairs & ~graph;
        std::vector<const std::array<int,pairs>*> stabilizer;
        for (const auto& p : symmetries) {
            const Mask image = rename(graph,p);
            seen[image] = true;
            if (image == graph) stabilizer.push_back(&p);
        }
        while (unseen_anchors) {
            const int anchor = take(unseen_anchors);
            for (const auto* p : stabilizer) unseen_anchors &= ~bit((*p)[anchor]);
            ++roots;
            if (Search(graph,anchor).run()) return 1;
        }
    }
    assert(std::all_of(seen.begin(), seen.end(), [](bool x) { return x; }));
    std::cout << "EXHAUSTED threshold=" << threshold << " cutoff=" << cutoff << " labeled=" << seen.size()
              << " sync=" << synchronizing_only << " graphs=" << graphs << " roots=" << roots << " eligible=" << eligible_roots
              << " nodes=" << nodes << '\n';
}
