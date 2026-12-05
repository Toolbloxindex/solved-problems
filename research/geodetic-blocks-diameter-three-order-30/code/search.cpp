// AI-assisted implementation of the shortest-path-tree search idea of Stober and Weiß.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Bits = std::uint64_t;
constexpr int limit = 32;

Bits bit(int vertex) { return Bits{1} << vertex; }

int take(Bits& vertices) {
    int first = std::countr_zero(vertices);
    vertices &= vertices - 1;
    return first;
}

struct Shape {
    int size;
    int height;
    std::vector<int> children;
};

struct Partial {
    std::array<Bits, limit> edges{};
    std::array<Bits, limit> possible{};

    void add(int u, int v) {
        edges[u] |= bit(v);
        edges[v] |= bit(u);
    }

    void allow(int u, int v) {
        possible[u] |= bit(v);
        possible[v] |= bit(u);
    }

    void ban(int u, int v) {
        possible[u] &= ~bit(v);
        possible[v] &= ~bit(u);
    }
};

struct Config {
    int order;
    int diameter;
    int min_degree;
    int max_degree;
    int root_degree;
    int shard;
    int shards;
    bool self_centered;
    bool list;
    bool trees_only;
    bool audit;
    bool fast;
};

struct Search {
    Config config;
    Bits vertices;
    std::vector<Shape> shapes{{1, 0, {}}};
    std::vector<int> children;
    std::vector<Partial> representatives;
    std::array<int, limit> histogram{};
    std::array<int, limit> parents{};
    std::array<Bits, limit> outside_siblings{};
    Bits tree_leaves = 0;
    int degree_floor = 0;
    std::uint64_t trees = 0;
    std::uint64_t searched = 0;
    std::uint64_t nodes = 0;
    std::uint64_t leaves = 0;
    std::uint64_t matches = 0;

    explicit Search(Config options) : config(options), vertices(bit(options.order) - 1) {}

    // Generate each unordered multiset of child shapes in nondecreasing ID order.
    // Complete shapes of the current size are never considered as their own children.
    void multisets(int remaining, int first, int end, int height, int cap, bool root) {
        if (remaining == 0) {
            if (root) {
                try_tree(height);
            } else {
                int size = 1;
                for (int child : children) size += shapes[child].size;
                shapes.push_back({size, height, children});
            }
            return;
        }
        if (int(children.size()) == cap) return;
        for (int i = first; i < end && shapes[i].size <= remaining; ++i) {
            int next_height = shapes[i].height + 1;
            if (config.diameter && next_height > config.diameter - int(!root)) continue;
            children.push_back(i);
            multisets(remaining - shapes[i].size, i, end, std::max(height, next_height), cap, root);
            children.pop_back();
        }
    }

    void run() {
        for (int size = 2; size < config.order; ++size) {
            int end = int(shapes.size());
            multisets(size - 1, 0, end, 0, config.max_degree - 1, false);
        }
        multisets(config.order - 1, 0, int(shapes.size()), 0, config.max_degree, true);
    }

    void place(int id, int parent, int level, int& next, Partial& graph,
               std::array<Bits, limit>& layers) {
        int position = next++;
        layers[level] |= bit(position);
        parents[position] = parent;
        if (shapes[id].children.empty()) tree_leaves |= bit(position);
        graph.add(position, parent);
        graph.allow(position, parent);
        for (int child : shapes[id].children) place(child, position, level + 1, next, graph, layers);
    }

    void try_tree(int height) {
        degree_floor = int(children.size());
        if (degree_floor < config.min_degree ||
            (config.root_degree && degree_floor != config.root_degree) ||
            (config.self_centered && height != config.diameter) ||
            (config.self_centered && config.diameter >= 3 && 2 + 2 * degree_floor > config.order)) {
            return;
        }
        const auto tree_id = trees++;
        if (tree_id % config.shards != std::uint64_t(config.shard)) return;
        ++searched;
        if (config.trees_only) return;
        Partial graph;
        std::array<Bits, limit> layers{};
        tree_leaves = 0;
        outside_siblings.fill(0);
        int next = 1;
        for (int child : children) place(child, 0, 1, next, graph, layers);
        for (int level = 1; level <= height; ++level) {
            for (Bits scan = layers[level]; scan;) {
                int u = take(scan);
                graph.possible[u] |= layers[level] & ~bit(u);
                if (config.fast && (tree_leaves & bit(u))) {
                    for (Bits peers = layers[level]; peers;) {
                        int v = take(peers);
                        if (parents[u] != parents[v]) outside_siblings[u] |= bit(v);
                    }
                }
            }
        }
        const auto start_nodes = nodes;
        const auto start_leaves = leaves;
        const auto start_matches = matches;
        visit(graph);
        if (config.audit) {
            std::array<int, limit> levels{};
            for (int level = 1; level <= height; ++level) {
                for (Bits scan = layers[level]; scan;) levels[take(scan)] = level;
            }
            std::cout << "tree\t" << tree_id << '\t';
            for (int v = 0; v < config.order; ++v) std::cout << char('0' + levels[v]);
            std::cout << '\t' << (nodes - start_nodes) << '\t' << (leaves - start_leaves)
                      << '\t' << (matches - start_matches) << '\n';
        }
    }

    bool require(Partial& graph, int u, int v, bool& changed) const {
        if (!(graph.possible[u] & bit(v))) return false;
        changed |= !(graph.edges[u] & bit(v));
        graph.add(u, v);
        return true;
    }

    bool forbid(Partial& graph, int u, int v, bool& changed) const {
        if (graph.edges[u] & bit(v)) return false;
        changed |= bool(graph.possible[u] & bit(v));
        graph.ban(u, v);
        return true;
    }

    // Exact constraints for a pair that has no possible shorter path in a
    // diameter-at-most-three run. The two orientations of an internal edge
    // represent different paths if both are possible.
    bool length_three(Partial& graph, int u, int v, bool& changed) const {
        int count = 0;
        int forced = 0;
        int first = -1;
        int second = -1;
        for (Bits starts = graph.possible[u]; starts;) {
            int x = take(starts);
            Bits ends = graph.possible[x] & graph.possible[v];
            if (ends && count == 0) {
                first = x;
                second = std::countr_zero(ends);
            }
            count += std::popcount(ends);
            if (graph.edges[u] & bit(x)) {
                forced += std::popcount(ends & graph.edges[x] & graph.edges[v]);
                if (forced > 1) return false;
            }
        }
        if (count == 0) return false;
        if (count == 1) {
            return require(graph, u, first, changed) && require(graph, first, second, changed)
                && require(graph, second, v, changed);
        }
        if (!forced) return true;
        for (Bits starts = graph.possible[u]; starts;) {
            int x = take(starts);
            bool start = graph.edges[u] & bit(x);
            for (Bits ends = graph.possible[x] & graph.possible[v]; ends;) {
                int y = take(ends);
                bool middle = graph.edges[x] & bit(y);
                bool end = graph.edges[y] & bit(v);
                if (start && middle && !end && !forbid(graph, y, v, changed)) return false;
                if (start && !middle && end && !forbid(graph, x, y, changed)) return false;
                if (!start && middle && end && !forbid(graph, u, x, changed)) return false;
            }
        }
        return true;
    }

    bool diameter_pair(Partial& graph, int u, int v, bool& changed) const {
        Bits common = graph.possible[u] & graph.possible[v];
        bool direct = graph.possible[u] & bit(v);
        if (!direct && !common) return length_three(graph, u, v, changed);

        int paths = 0;
        for (Bits starts = graph.edges[u] & ~bit(v); starts;) {
            int x = take(starts);
            paths += std::popcount(graph.edges[x] & graph.edges[v] & ~bit(u));
            if (paths >= 2) {
                if (!common) return require(graph, u, v, changed);
                if (direct || !std::has_single_bit(common)) return true;
                int middle = std::countr_zero(common);
                return require(graph, u, middle, changed) && require(graph, middle, v, changed);
            }
        }
        return true;
    }

    bool propagate(Partial& graph) const {
        bool changed;
        do {
            changed = false;
            for (int u = 0; u < config.order; ++u) {
                int low = std::popcount(graph.edges[u]);
                int high = std::popcount(graph.possible[u]);
                if (low > config.max_degree || high < degree_floor) return false;
                for (Bits undecided = graph.possible[u] & ~graph.edges[u]; undecided;) {
                    int v = take(undecided);
                    if (low == config.max_degree && !forbid(graph, u, v, changed)) return false;
                    if (high == degree_floor && !require(graph, u, v, changed)) return false;
                }
            }
            if (config.fast) {
                for (Bits scan = tree_leaves; scan;) {
                    int u = take(scan);
                    if (outside_siblings[u] & graph.edges[u]) continue;
                    Bits options = outside_siblings[u] & graph.possible[u];
                    if (!options) return false;
                    if (std::has_single_bit(options) &&
                        !require(graph, u, std::countr_zero(options), changed)) return false;
                }
            }
            Bits potentially_far = 0;
            for (int u = 0; u < config.order; ++u) {
                for (int v = u + 1; v < config.order; ++v) {
                    if (graph.edges[u] & bit(v)) continue;
                    Bits common = graph.edges[u] & graph.edges[v];
                    if (common && !std::has_single_bit(common)) {
                        if (!require(graph, u, v, changed)) return false;
                    } else if (common && !(graph.possible[u] & bit(v))) {
                        for (Bits conflicts = ((graph.edges[u] & graph.possible[v]) |
                                               (graph.edges[v] & graph.possible[u])) & ~common;
                             conflicts;) {
                            int w = take(conflicts);
                            if (graph.edges[u] & bit(w)) {
                                if (!forbid(graph, v, w, changed)) return false;
                            } else if (!forbid(graph, u, w, changed)) {
                                return false;
                            }
                        }
                    } else if (!common) {
                        potentially_far |= bit(u) | bit(v);
                        if (config.diameter == 3 && !diameter_pair(graph, u, v, changed)) return false;
                    }
                }
            }
            if (config.self_centered && config.diameter == 3 && potentially_far != vertices) {
                return false;
            }
        } while (changed);
        return true;
    }

    int diameter(const Partial& graph) const {
        int result = 0;
        for (int root = 0; root < config.order; ++root) {
            Bits seen = bit(root);
            Bits layer = seen;
            int depth = 0;
            while (layer) {
                Bits next = 0;
                for (Bits scan = layer; scan;) {
                    Bits children = graph.edges[take(scan)] & ~seen;
                    if (next & children) return -1;
                    next |= children;
                }
                layer = next;
                seen |= layer;
                depth += bool(layer);
            }
            if (seen != vertices || (config.diameter && depth > config.diameter) ||
                (config.self_centered && depth != config.diameter)) return -1;
            result = std::max(result, depth);
        }
        return result;
    }

    bool biconnected(const Partial& graph) const {
        for (int excluded = 0; excluded < config.order; ++excluded) {
            Bits reach = vertices & ~bit(excluded);
            Bits todo = bit(std::countr_zero(reach));
            while (todo) {
                int u = take(todo);
                reach &= ~bit(u);
                todo |= graph.edges[u] & reach;
            }
            if (reach) return false;
        }
        return true;
    }

    bool isomorphic(const Partial& left, const Partial& right, int index, Bits unused,
                    const std::array<int, limit>& order, std::array<int, limit>& map) const {
        if (!unused) return true;
        int u = order[index];
        for (Bits scan = unused; scan;) {
            int v = take(scan);
            if (std::popcount(left.edges[u]) != std::popcount(right.edges[v])) continue;
            bool compatible = true;
            for (int j = 0; j < index; ++j) {
                if (bool(left.edges[u] & bit(order[j])) != bool(right.edges[v] & bit(map[j]))) {
                    compatible = false;
                    break;
                }
            }
            if (!compatible) continue;
            map[index] = v;
            if (isomorphic(left, right, index + 1, unused & ~bit(v), order, map)) return true;
        }
        return false;
    }

    void record(const Partial& graph) {
        ++leaves;
        int d = diameter(graph);
        if (d < 0 || !biconnected(graph)) return;
        ++matches;
        if (config.list) deduplicate_and_write(graph, d);
        else if (matches == 1) write_graph(graph, d);
    }

    void deduplicate_and_write(const Partial& graph, int d) {
        std::array<int, limit> order{}, map{};
        for (int i = 0; i < config.order; ++i) order[i] = i;
        std::stable_sort(order.begin(), order.begin() + config.order, [&](int u, int v) {
            return std::popcount(graph.edges[u]) > std::popcount(graph.edges[v]);
        });
        for (const Partial& existing : representatives) {
            if (isomorphic(graph, existing, 0, vertices, order, map)) return;
        }
        representatives.push_back(graph);
        ++histogram[d];
        write_graph(graph, d);
    }

    void write_graph(const Partial& graph, int d) const {
        // graph6: column order in the upper triangle, most significant bit first.
        std::cout << "graph\t" << d << '\t' << char(63 + config.order);
        int value = 0;
        int width = 0;
        for (int v = 1; v < config.order; ++v) {
            for (int u = 0; u < v; ++u) {
                value = (value << 1) | bool(graph.edges[u] & bit(v));
                if (++width == 6) {
                    std::cout << char(63 + value);
                    value = width = 0;
                }
            }
        }
        if (width) std::cout << char(63 + (value << (6 - width)));
        std::cout << '\n';
    }

    void visit(Partial graph) {
        ++nodes;
        if (!propagate(graph)) return;
        int chosen = -1;
        int best = std::numeric_limits<int>::max();
        for (int u = 0; u < config.order; ++u) {
            int remaining = std::popcount(graph.possible[u] & ~graph.edges[u]);
            if (!remaining) continue;
            int need = std::max(0, degree_floor - std::popcount(graph.edges[u]));
            int score = 2 * remaining - need;
            if (score < best) {
                best = score;
                chosen = u;
            }
        }
        if (chosen < 0) {
            record(graph);
            return;
        }
        Bits candidates = graph.possible[chosen] & ~graph.edges[chosen];
        int other = take(candidates);
        for (; candidates;) {
            int candidate = take(candidates);
            if (std::popcount(graph.possible[candidate] & ~graph.edges[candidate]) <
                std::popcount(graph.possible[other] & ~graph.edges[other])) other = candidate;
        }
        Partial absent = graph;
        absent.ban(chosen, other);
        visit(absent);
        graph.add(chosen, other);
        visit(graph);
    }
};

int main(int argc, char** argv) {
    try {
        if (argc != 9) throw std::invalid_argument(
            "usage: search N DIAMETER_MAX MIN_DEG MAX_DEG ROOT_DEG SHARD SHARDS MODE (all|list|centered|centered-list|centered-trees|centered-audit|centered-fast-audit|centered-fast-list)");
        Config c{std::stoi(argv[1]), std::stoi(argv[2]), std::stoi(argv[3]), std::stoi(argv[4]),
                 std::stoi(argv[5]), std::stoi(argv[6]), std::stoi(argv[7]), false, false, false, false, false};
        std::string mode = argv[8];
        c.self_centered = mode.starts_with("centered");
        c.list = mode == "list" || mode == "centered-list" || mode == "centered-fast-list";
        c.trees_only = mode == "centered-trees";
        c.audit = mode.ends_with("-audit");
        c.fast = mode.starts_with("centered-fast-");
        if (c.order < 3 || c.order > limit || c.diameter < 0 || c.diameter >= c.order ||
            c.min_degree < 2 || c.max_degree >= c.order || c.min_degree > c.max_degree ||
            c.root_degree < 0 || c.root_degree > c.max_degree || c.shard < 0 ||
            c.shards <= c.shard || (mode != "all" && mode != "centered" && !c.trees_only && !c.list &&
             mode != "centered-audit" && mode != "centered-fast-audit") ||
            (c.self_centered && c.diameter == 0) || (c.audit && c.diameter > 9) ||
            (c.fast && c.diameter < 2)) throw std::invalid_argument("invalid search bounds");
        Search search(c);
        auto start = std::chrono::steady_clock::now();
        search.run();
        auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start);
        std::cout << "done\t" << c.order << '\t' << c.diameter << '\t' << c.min_degree << '\t'
                  << c.max_degree << '\t' << c.root_degree << '\t' << c.shard << '\t' << c.shards
                  << '\t' << search.trees << '\t' << search.searched << '\t' << search.nodes << '\t'
                  << search.leaves << '\t' << search.matches << '\t'
                  << search.representatives.size() << '\t' << elapsed.count() << '\n';
        if (c.list) {
            for (int d = 1; d < c.order; ++d) {
                if (search.histogram[d]) std::cout << "diameter\t" << d << '\t' << search.histogram[d] << '\n';
            }
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
