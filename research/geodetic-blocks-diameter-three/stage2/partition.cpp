// Independent height-2/3 census via star partitions and path-relation filtering.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = std::uint64_t;
constexpr int capacity = 40;
using Rows = std::array<Mask, capacity>;

Mask bit(int vertex) { return Mask{1} << vertex; }
int pop(Mask& vertices) {
    int v = std::countr_zero(vertices);
    vertices ^= bit(v);
    return v;
}

struct State {
    Rows lower{}, upper{};

    void allow(int u, int v) {
        upper[u] |= bit(v);
        upper[v] |= bit(u);
    }

    void decide(int u, int v, bool present) {
        if (present) {
            lower[u] |= bit(v);
            lower[v] |= bit(u);
        } else {
            upper[u] &= ~bit(v);
            upper[v] &= ~bit(u);
        }
    }
};

struct Tree {
    const std::vector<std::vector<int>>& stars;
    int n;
    std::array<int, capacity> parent{}, depth{};
    Rows other_parents{};
    Mask leaves = 0;
    State graph;

    explicit Tree(const std::vector<std::vector<int>>& branches, int order)
        : stars(branches), n(order) {
        // Label by level, then by parent. Stars are encoded by their order.
        int next = 1;
        auto place = [&](int p) {
            int v = next++;
            parent[v] = p;
            depth[v] = depth[p] + 1;
            leaves = (leaves & ~bit(p)) | bit(v);
            graph.allow(p, v);
            graph.decide(p, v, true);
        };
        for (std::size_t k = 0; k < stars.size(); ++k) place(0);
        int first_star = next;
        for (std::size_t k = 0; k < stars.size(); ++k) {
            for ([[maybe_unused]] int size : stars[k]) place(int(k) + 1);
        }
        int center = first_star;
        for (const auto& branch : stars) {
            for (int size : branch) {
                for (int i = 1; i < size; ++i) place(center);
                ++center;
            }
        }
        if (next != n) throw std::logic_error("bad partition weight");
        for (int u = 1; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (depth[u] != depth[v]) continue;
                graph.allow(u, v);
                if (parent[u] != parent[v]) {
                    other_parents[u] |= bit(v);
                    other_parents[v] |= bit(u);
                }
            }
        }
    }

    void print_tree(int root) const {
        std::cout << depth[root];
        for (int v = 1; v < n; ++v) if (parent[v] == root) print_tree(v);
    }
};

struct Census {
    int n, diameter, minimum, maximum, fixed_degree, shard, shards;
    bool audit, brute;
    std::vector<std::vector<int>> branches;
    std::vector<int> weights;
    std::uint64_t trees = 0, searched = 0, nodes = 0, terminals = 0, matches = 0;

    // Keep only completions satisfying the exact shortest-path relation
    // detectable from the lower and upper graphs of this pair.
    bool pair_filter(State& state, int u, int v, Mask& far, bool& changed) const {
        if (state.lower[u] & bit(v)) return true;
        bool possible_edge = state.upper[u] & bit(v);
        Mask common = state.upper[u] & state.upper[v];
        Mask fixed_common = state.lower[u] & state.lower[v];
        auto decide = [&](int a, int b, bool value) {
            state.decide(a, b, value);
            changed = true;
        };
        if (std::popcount(fixed_common) >= 2) {
            if (!possible_edge) return false;
            decide(u, v, true);
            return true;
        }
        if (fixed_common) {
            if (!possible_edge) {
                Mask conflicts = common & (state.lower[u] | state.lower[v]) & ~fixed_common;
                while (conflicts) {
                    int w = pop(conflicts);
                    decide(state.lower[u] & bit(w) ? v : u, w, false);
                }
            }
            return true;
        }
        // If a nonadjacent pair has no shorter path, it is a candidate
        // for eccentricity 3. At diameter 2 there is no such option.
        far |= bit(u) | bit(v);
        if (diameter == 2 || possible_edge || common) {
            // Detect when two present length-three paths require a shorter
            // route. If there is exactly one supported shorter route, force it.
            if (diameter == 3 && possible_edge && common) return true;
            if (diameter == 3 && std::popcount(common) > 1) return true;
            bool short_required = diameter == 2;
            if (!short_required) {
                int known = 0;
                for (Mask from = state.lower[u] & ~bit(v); from && known < 2;) {
                    int x = pop(from);
                    known += std::popcount(state.lower[x] & state.lower[v] & ~bit(u));
                }
                short_required = known >= 2;
            }
            if (!short_required || (possible_edge && common)) return true;
            if (!common) {
                if (!possible_edge) return false;
                decide(u, v, true);
            } else if (std::has_single_bit(common)) {
                int w = std::countr_zero(common);
                if (!(state.lower[u] & bit(w))) decide(u, w, true);
                if (!(state.lower[v] & bit(w))) decide(v, w, true);
            }
            return true;
        }

        // Neither the edge nor a two-step path is allowed. At this point
        // the admissible triples are disjoint alternatives, exactly one true.
        int supported = 0, present = 0;
        int first = -1, second = -1;
        for (Mask from = state.upper[u]; from;) {
            int x = pop(from);
            Mask to = state.upper[x] & state.upper[v];
            if (to && supported == 0) {
                first = x;
                second = std::countr_zero(to);
            }
            supported += std::popcount(to);
            if (state.lower[u] & bit(x)) {
                present += std::popcount(to & state.lower[x] & state.lower[v]);
                if (present > 1) return false;
            }
        }
        if (!supported) return false;
        if (supported == 1) {
            if (!(state.lower[u] & bit(first))) decide(u, first, true);
            if (!(state.lower[first] & bit(second))) decide(first, second, true);
            if (!(state.lower[second] & bit(v))) decide(second, v, true);
        } else if (present) {
            for (Mask from = state.upper[u]; from;) {
                int x = pop(from);
                for (Mask to = state.upper[x] & state.upper[v]; to;) {
                    int y = pop(to);
                    bool a = state.lower[u] & bit(x);
                    bool b = state.lower[x] & bit(y);
                    bool c = state.lower[y] & bit(v);
                    if (int(a) + int(b) + int(c) != 2) continue;
                    if (!a) decide(u, x, false);
                    else if (!b) decide(x, y, false);
                    else decide(y, v, false);
                }
            }
        }
        return true;
    }

    bool narrow(State& state, const Tree& tree, int degree) const {
        bool changed;
        do {
            changed = false;
            for (int u = 0; u < n; ++u) {
                int low = std::popcount(state.lower[u]);
                int high = std::popcount(state.upper[u]);
                if (low > maximum || high < degree) return false;
                for (Mask free = state.upper[u] ^ state.lower[u];
                     free && (low == maximum || high == degree);) {
                    state.decide(u, pop(free), high == degree);
                    changed = true;
                }
                if (tree.leaves & bit(u)) {
                    Mask exterior = tree.other_parents[u];
                    Mask support = exterior & state.upper[u];
                    if (!support) return false;
                    if (!(exterior & state.lower[u]) && std::has_single_bit(support)) {
                        state.decide(u, std::countr_zero(support), true);
                        changed = true;
                    }
                }
            }
            if (changed) continue;
            Mask far = 0;
            // Process higher labels first, unlike the preorder search.
            for (int v = n - 1; v > 0; --v) {
                for (int u = v - 1; u >= 0; --u) {
                    if (!pair_filter(state, u, v, far, changed)) return false;
                }
            }
            if (diameter == 3 && far != bit(n) - 1) return false;
        } while (changed);
        return true;
    }

    bool check(const Rows& adjacency) const {
        // Floyd–Warshall gives distances independently of the search.
        std::array<std::array<int, capacity>, capacity> distance;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                distance[u][v] = u == v ? 0 : (adjacency[u] & bit(v) ? 1 : n);
            }
        }
        for (int k = 0; k < n; ++k) {
            for (int u = 0; u < n; ++u) {
                for (int v = 0; v < n; ++v) {
                    distance[u][v] = std::min(distance[u][v], distance[u][k] + distance[k][v]);
                }
            }
        }
        for (int u = 0; u < n; ++u) {
            // An exact eccentricity at every vertex also excludes a cut vertex.
            if (*std::max_element(distance[u].begin(), distance[u].begin() + n) != diameter) return false;
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                int predecessors = 0;
                for (Mask neighbors = adjacency[v]; neighbors;) {
                    predecessors += distance[u][pop(neighbors)] + 1 == distance[u][v];
                }
                if (predecessors != 1) return false;
            }
        }
        return true;
    }

    void emit(const Rows& adjacency) {
        ++matches;
        std::cout << "graph\t" << diameter << '\t' << char(n + 63);
        unsigned width = 0, value = 0;
        for (int v = 1; v < n; ++v) {
            for (int u = 0; u < v; ++u) {
                value = value * 2 + bool(adjacency[u] & bit(v));
                if (++width == 6) {
                    std::cout << char(value + 63);
                    value = width = 0;
                }
            }
        }
        if (width) std::cout << char((value << (6 - width)) + 63);
        std::cout << '\n';
    }

    void completions(State state, const Tree& tree, int degree) {
        ++nodes;
        if (!narrow(state, tree, degree)) return;
        // Prioritize an edge incident with the vertex of least positive
        // remaining freedom, breaking ties towards deeper vertices.
        int vertex = -1, fewest = capacity;
        for (int u = n - 1; u > 0; --u) {
            int free = std::popcount(state.upper[u] ^ state.lower[u]);
            if (free && free < fewest) {
                fewest = free;
                vertex = u;
            }
        }
        if (vertex < 0) {
            ++terminals;
            if (check(state.lower)) emit(state.lower);
            return;
        }
        int peer = std::bit_width(state.upper[vertex] ^ state.lower[vertex]) - 1;
        State present = state;
        present.decide(vertex, peer, true);
        completions(present, tree, degree);
        state.decide(vertex, peer, false);
        completions(state, tree, degree);
    }

    void examine() {
        if (diameter == 3 && std::ranges::none_of(branches, [](const auto& branch) {
            return !branch.empty() && branch.back() > 1;
        })) return;
        if (diameter == 2 && std::ranges::all_of(branches, [](const auto& branch) {
            return branch.empty();
        })) return;
        std::uint64_t id = trees++;
        if (id % shards != std::uint64_t(shard)) return;
        ++searched;
        Tree tree(branches, n);
        auto before_nodes = nodes, before_terminals = terminals, before_matches = matches;
        completions(tree.graph, tree, int(branches.size()));
        if (audit) {
            std::cout << "tree\t" << id << '\t';
            tree.print_tree(0);
            std::cout << '\t' << nodes - before_nodes << '\t' << terminals - before_terminals
                      << '\t' << matches - before_matches << '\n';
        }
    }

    std::vector<std::vector<std::vector<int>>> partitions;

    void star_partitions(int total, int smallest, std::vector<int>& parts, int weight) {
        if (!total) {
            partitions[weight].push_back(parts);
            return;
        }
        if (int(parts.size()) == maximum - 1) return;
        int largest = diameter == 2 ? 1 : maximum;
        for (int part = smallest; part <= std::min(largest, total); ++part) {
            parts.push_back(part);
            star_partitions(total - part, part, parts, weight);
            parts.pop_back();
        }
    }

    void choose_partitions(std::size_t index, std::size_t smallest) {
        if (index == weights.size()) {
            examine();
            return;
        }
        for (std::size_t j = smallest; j < partitions[weights[index]].size(); ++j) {
            branches.push_back(partitions[weights[index]][j]);
            bool same_next = index + 1 < weights.size() && weights[index] == weights[index + 1];
            choose_partitions(index + 1, same_next ? j : 0);
            branches.pop_back();
        }
    }

    void choose_weights(int total, int entries, int smallest) {
        if (!entries) {
            if (!total) choose_partitions(0, 0);
            return;
        }
        for (int weight = smallest; weight <= total / entries; ++weight) {
            weights.push_back(weight);
            choose_weights(total - weight, entries - 1, weight);
            weights.pop_back();
        }
    }

    void run() {
        int greatest_degree = std::min(maximum, diameter == 3 ? (n - 2) / 2 : n - 2);
        partitions.resize(n);
        for (int weight = 1; weight <= n - minimum; ++weight) {
            std::vector<int> parts;
            star_partitions(weight - 1, 1, parts, weight);
        }
        for (int degree = minimum; degree <= greatest_degree; ++degree) {
            if (!fixed_degree || fixed_degree == degree) choose_weights(n - 1, degree, 1);
        }
    }

    void labeled() {
        // A separate reference generator enumerates every labeled graph.
        std::vector<std::pair<int, int>> edges;
        for (int v = 1; v < n; ++v) for (int u = 0; u < v; ++u) edges.emplace_back(u, v);
        for (Mask mask = 0; mask < bit(int(edges.size())); ++mask) {
            if (2 * std::popcount(mask) < n * minimum) continue;
            Rows adjacency{};
            for (Mask scan = mask; scan;) {
                auto [u, v] = edges[pop(scan)];
                adjacency[u] |= bit(v);
                adjacency[v] |= bit(u);
            }
            if (std::any_of(adjacency.begin(), adjacency.begin() + n, [&](Mask row) {
                return std::popcount(row) < minimum || std::popcount(row) > maximum;
            })) continue;
            if (check(adjacency)) emit(adjacency);
        }
    }
};
}

int main(int argc, char** argv) {
    try {
        if (argc != 9) throw std::invalid_argument("usage: partition N D MIN MAX ROOT SHARD SHARDS MODE");
        Census job{};
        job.n = std::stoi(argv[1]);
        job.diameter = std::stoi(argv[2]);
        job.minimum = std::stoi(argv[3]);
        job.maximum = std::stoi(argv[4]);
        job.fixed_degree = std::stoi(argv[5]);
        job.shard = std::stoi(argv[6]);
        job.shards = std::stoi(argv[7]);
        std::string mode = argv[8];
        job.audit = mode == "audit";
        job.brute = mode == "brute";
        if ((!job.audit && !job.brute && mode != "list") || job.n < 4 || job.n > capacity ||
            (job.diameter != 2 && job.diameter != 3) || job.minimum < 2 ||
            job.maximum < job.minimum || job.maximum >= job.n || job.fixed_degree < 0 ||
            job.shard < 0 || job.shard >= job.shards ||
            (job.brute && (job.n > 7 || job.shards != 1 || job.fixed_degree))) {
            throw std::invalid_argument("invalid census bounds");
        }
        auto start = std::chrono::steady_clock::now();
        if (job.brute) job.labeled();
        else job.run();
        std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
        std::cout << "done\t" << job.n << '\t' << job.diameter << '\t' << job.minimum << '\t'
                  << job.maximum << '\t' << job.fixed_degree << '\t' << job.shard << '\t'
                  << job.shards << '\t' << job.trees << '\t' << job.searched << '\t' << job.nodes
                  << '\t' << job.terminals << '\t' << job.matches << "\t0\t" << elapsed.count() << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
