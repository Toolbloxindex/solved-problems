// Independent six-state pair extremum checks. No Stage 6 code or inputs.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int pairs = 15;
constexpr int all = (1 << pairs) - 1;
using PairMap = std::array<int, pairs>;
struct Letter { PairMap image; int kernel; };
std::array<std::array<int, 2>, pairs> ends;
std::array<std::array<int, 6>, 6> pair_id;
std::vector<PairMap> relabelings;
std::vector<Letter> letters;

int rename(int graph, const PairMap& perm) {
    int image = 0;
    for (unsigned left = graph; left; left &= left - 1)
        image |= 1 << perm[std::countr_zero(left)];
    return image;
}

std::vector<int> graph_reps() {
    std::vector<bool> marked(all + 1);
    std::vector<int> reps;
    for (int graph = 0; graph <= all; ++graph) {
        if (marked[graph]) continue;
        reps.push_back(graph);
        for (const auto& perm : relabelings) marked[rename(graph, perm)] = true;
    }
    assert(std::count(marked.begin(), marked.end(), true) == all + 1);
    return reps;
}

void generate() {
    int next = 0;
    for (int i = 0; i < 6; ++i) {
        pair_id[i][i] = pairs;
        for (int j = i + 1; j < 6; ++j) {
            ends[next] = {i, j};
            pair_id[i][j] = pair_id[j][i] = next++;
        }
    }
    auto induced = [](const std::array<int, 6>& map) {
        PairMap action;
        for (int p = 0; p < pairs; ++p) {
            auto [i, j] = ends[p];
            action[p] = pair_id[map[i]][map[j]];
        }
        return action;
    };
    std::array<int, 6> perm{0, 1, 2, 3, 4, 5};
    do { relabelings.push_back(induced(perm)); }
    while (std::next_permutation(perm.begin(), perm.end()));
    for (int code = 0; code < 46656; ++code) {
        std::array<int, 6> f;
        int digits = code;
        for (auto& entry : f) { entry = digits % 6; digits /= 6; }
        if (f == perm) continue;
        Letter letter{induced(f), 0};
        for (int p = 0; p < pairs; ++p)
            if (letter.image[p] == pairs) letter.kernel |= 1 << p;
        letters.push_back(letter);
    }
    assert(letters.size() == 46655 && relabelings.size() == 720);
}

// A nonsynchronizer preserves the graph of its unmergeable pairs.
void invariant_graphs(const std::vector<int>& graphs) {
    int max_size = 0, count = 0;
    for (int graph : graphs) {
        if (!graph) continue;
        int size = 0;
        for (const auto& f : letters) {
            unsigned remaining = graph;
            while (remaining && ((1 << f.image[std::countr_zero(remaining)]) & graph))
                remaining &= remaining - 1;
            size += remaining == 0;
        }
        if (size > max_size) { max_size = size; count = 0; }
        count += size == max_size;
    }
    std::cout << "nonempty graphs=" << graphs.size() - 1 << " maximum=" << max_size
              << " attaining_orbits=" << count << '\n';
    assert(max_size == 3129);
}

bool synchronizes(const std::vector<const Letter*>& pool) {
    int reducible = 1 << pairs;
    while (true) {
        int enlarged = reducible;
        for (const auto* f : pool) {
            for (unsigned p = all & ~enlarged; p; p &= p - 1) {
                int i = std::countr_zero(p);
                if (reducible & (1 << f->image[i])) enlarged |= 1 << i;
            }
        }
        if ((enlarged & all) == all) return true;
        if (enlarged == reducible) return false;
        reducible = enlarged;
    }
}

std::uint64_t nodes = 0, terminal = 0;
// A root fixes D and P. Decide membership in the first-image set on demand.
// A partial choice only removes maps. A nonsynchronizing pool cannot recover.
bool search(const std::vector<const Letter*>& pool, int undecided, int anchor, int forbidden, int size) {
    ++nodes;
    if (int(pool.size()) < size || !synchronizes(pool)) return false;
    if (!undecided) { ++terminal; return true; }
    int chosen = std::countr_zero(unsigned(undecided));
    undecided ^= 1 << chosen;
    std::vector<const Letter*> out, in;
    for (auto* f : pool) {
        if (f->image[anchor] != chosen) out.push_back(f);
        if (!(forbidden & (1 << f->image[chosen]))) in.push_back(f);
    }
    bool first = out.size() >= in.size();
    return first ? (search(out, undecided, anchor, forbidden, size) || search(in, undecided, anchor, forbidden, size))
                 : (search(in, undecided, anchor, forbidden, size) || search(out, undecided, anchor, forbidden, size));
}

bool synchronizing_boundary(const std::vector<int>& graphs, int size) {
    int anchors = 0;
    for (int d : graphs) {
        std::vector<const Letter*> kernel_pool;
        for (const auto& f : letters) if (!(f.kernel & ~d)) kernel_pool.push_back(&f);
        int marked = d;
        for (int p = 0; p < pairs; ++p) {
            if (marked & (1 << p)) continue;
            ++anchors;
            for (const auto& perm : relabelings)
                if (rename(d, perm) == d) marked |= 1 << perm[p];
            if (int(kernel_pool.size()) < size) continue;
            std::vector<const Letter*> pool;
            int forbidden = d | (1 << pairs);
            for (auto* f : kernel_pool)
                if (!(forbidden & (1 << f->image[p]))) pool.push_back(f);
            if (search(pool, all ^ d, p, forbidden, size)) return true;
        }
    }
    std::cout << "synchronizing exclusion size=" << size << " graph_pair_orbits=" << anchors
              << " nodes=" << nodes << '\n';
    assert(anchors == 572);
    return false;
}
}

int main() {
    generate();
    auto graphs = graph_reps();
    assert(graphs.size() == 156);
    invariant_graphs(graphs);
    if (synchronizing_boundary(graphs, 2520)) {
        std::cerr << "Unexpected 2520-letter survivor\n";
        return 1;
    }
    if (!synchronizing_boundary(graphs, 2519)) {
        std::cerr << "2519-letter positive control failed\n";
        return 1;
    }
    std::cout << "synchronizing size=2519 positive control survived, leaves=" << terminal << '\n';
}
