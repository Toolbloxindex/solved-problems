// Red-team adapter. The search implementation is included from the reviewed build.
#include <sstream>
#define main census_main
#ifdef STAR_PARTITIONS
#include "partition-orbits.cpp"
#else
#include "search-orbits.cpp"
#endif
#undef main

int main() {
    int order, maximum;
    while (std::cin >> order >> maximum) {
        std::vector<int> parent(order);
        for (int vertex = 1; vertex < order; ++vertex) std::cin >> parent[vertex];
        const int degree = std::count(parent.begin() + 1, parent.end(), 0);
#ifdef STAR_PARTITIONS
        const std::vector<std::vector<int>> placeholder;
        Tree tree(placeholder, 1);
        tree.n = order;
        State state;
#else
        Search job(Config{order, 3, degree, maximum, 0, 0, 1, true,
                          false, false, false, true});
        Partial state;
        job.degree_floor = degree;
#endif
        std::vector<int> depth(order);
        for (int vertex = 1; vertex < order; ++vertex) depth[vertex] = depth[parent[vertex]] + 1;
        for (int vertex = 1; vertex < order; ++vertex) {
            const bool leaf = std::find(parent.begin() + 1, parent.end(), vertex) == parent.end();
#ifdef STAR_PARTITIONS
            tree.parent[vertex] = parent[vertex];
            tree.depth[vertex] = depth[vertex];
            if (leaf) tree.leaves |= bit(vertex);
#else
            job.parents[vertex] = parent[vertex];
            if (leaf) job.tree_leaves |= bit(vertex);
#endif
            for (int peer = 1; peer < order; ++peer) {
                if (depth[vertex] != depth[peer] || parent[vertex] == parent[peer]) continue;
#ifdef STAR_PARTITIONS
                tree.other_parents[vertex] |= bit(peer);
#else
                job.outside_siblings[vertex] |= bit(peer);
#endif
            }
        }
        for (int vertex = 1; vertex < order; ++vertex) {
            for (int peer = 0; peer < vertex; ++peer) {
                int value;
                std::cin >> value;
                if (value == 0) continue;
                state.allow(vertex, peer);
                if (value != 2) continue;
#ifdef STAR_PARTITIONS
                state.decide(vertex, peer, true);
#else
                state.add(vertex, peer);
#endif
            }
        }
        std::ostringstream witness;
        auto* stdout_buffer = std::cout.rdbuf(witness.rdbuf());
#ifdef STAR_PARTITIONS
        Census job{};
        job.n = order;
        job.diameter = 3;
        job.maximum = maximum;
        job.completions(state, tree, degree);
#else
        job.visit(state);
#endif
        std::cout.rdbuf(stdout_buffer);
        std::cout << (job.matches > 0) << '\n';
    }
}
