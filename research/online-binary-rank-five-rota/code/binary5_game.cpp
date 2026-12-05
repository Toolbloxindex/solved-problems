#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = uint32_t;
using Entry = uint8_t;
using Tuple = std::array<Entry, 5>;
using Action = std::vector<Entry>;

static Mask add_vector(Mask span, unsigned vector) {
    Mask result = span;
    while (span) {
        result |= Mask{1} << (std::countr_zero(span) ^ vector);
        span &= span - 1;
    }
    return result;
}

static std::array<Entry, 32> map_points(const Tuple& images) {
    std::array<Entry, 32> map{};
    for (unsigned x = 1; x < map.size(); ++x)
        map[x] = map[x & (x - 1)] ^ images[std::countr_zero(x)];
    return map;
}

struct Geometry {
    std::array<std::vector<Mask>, 6> spaces;
    std::array<std::unordered_map<Mask, Entry>, 6> index;
    std::array<std::vector<std::array<int, 32>>, 5> next;
    std::vector<Tuple> bases;
    std::vector<Tuple> perms;

    Geometry() {
        spaces[0] = {1};
        for (int k = 0; k < 5; ++k) {
            for (Mask span : spaces[k])
                for (unsigned v = 1; v < 32; ++v)
                    if (!(span & (Mask{1} << v)))
                        spaces[k + 1].push_back(add_vector(span, v));
            auto& level = spaces[k + 1];
            std::sort(level.begin(), level.end());
            level.erase(std::unique(level.begin(), level.end()), level.end());
            for (unsigned i = 0; i < level.size(); ++i)
                index[k + 1].emplace(level[i], i);
            next[k].resize(spaces[k].size());
            for (unsigned i = 0; i < spaces[k].size(); ++i) {
                Mask span = spaces[k][i];
                for (unsigned v = 0; v < 32; ++v)
                    next[k][i][v] = span & (Mask{1} << v)
                        ? -1 : index[k + 1].at(add_vector(span, v));
            }
        }
        Tuple row{};
        enumerate_bases(row, 0, 1, 1);
        std::mt19937 random(7005);
        std::shuffle(bases.begin(), bases.end(), random);
        Tuple perm{0, 1, 2, 3, 4};
        do perms.push_back(perm); while (std::next_permutation(perm.begin(), perm.end()));
        if (bases.size() != 83328 || perms.size() != 120)
            throw std::runtime_error("bad geometry counts");
    }

    void enumerate_bases(Tuple& row, unsigned p, Mask span, unsigned first) {
        if (p == 5) {
            bases.push_back(row);
            return;
        }
        for (unsigned v = first; v < 32; ++v) {
            if (span & (Mask{1} << v)) continue;
            row[p] = v;
            enumerate_bases(row, p + 1, add_vector(span, v), v + 1);
        }
    }

    Action action(unsigned k, const Tuple& images) const {
        auto points = map_points(images);
        Action answer;
        for (Mask span : spaces[k]) {
            Mask image = 0;
            while (span) {
                image |= Mask{1} << points[std::countr_zero(span)];
                span &= span - 1;
            }
            answer.push_back(index[k].at(image));
        }
        return answer;
    }

    Tuple subspace_basis(Mask space) const {
        Tuple images{};
        Mask span = 1;
        size_t used = 0;
        for (Mask allowed : {space, ~Mask{0}}) {
            while (allowed & ~span) {
                unsigned v = std::countr_zero(allowed & ~span);
                images[used++] = v;
                span = add_vector(span, v);
            }
        }
        return images;
    }
};

struct OrbitIndex {
    struct Edge { unsigned child, action; };
    struct Node { std::vector<Edge> edges; unsigned leaf = 0; };

    const Geometry& geometry;
    unsigned dimension;
    unsigned alphabet;
    std::vector<Action> actions;
    std::vector<Node> nodes;
    std::vector<Tuple> ordered;
    std::vector<unsigned> ordered_mass;
    std::vector<uint64_t> multiset_mass;
    std::vector<Tuple> representatives;
    std::vector<unsigned> classes;
    std::vector<unsigned> parent;

    OrbitIndex(const Geometry& g, unsigned k)
        : geometry(g), dimension(k), alphabet(g.spaces[k].size()) {
        nodes.push_back({std::vector<Edge>(alphabet), 0});
        for (unsigned i = 0; i < alphabet; ++i) {
            // Map the first, coordinate subspace into the input subspace.
            unsigned action = actions.size();
            actions.push_back(g.action(k, g.subspace_basis(g.spaces[k][i])));
            if (actions.back()[0] != i) throw std::runtime_error("bad first transport");
            nodes[0].edges[i] = {1, action};
        }
        for (auto& action : actions) {
            Action inverse(alphabet);
            for (unsigned i = 0; i < alphabet; ++i) inverse[action[i]] = i;
            action = std::move(inverse);
        }
        std::vector<unsigned> stabilizer;
        Tuple images{};
        enumerate_stabilizer(images, 0, 1, stabilizer);
        if (stabilizer.size() * alphabet != 9999360)
            throw std::runtime_error("bad first stabilizer size");
        Tuple prefix{};
        append_node(1, prefix, stabilizer);

        // Adjacent swaps generate the full column-permutation group.
        parent.resize(ordered.size());
        std::iota(parent.begin(), parent.end(), 0);
        for (unsigned i = 0; i < ordered.size(); ++i) {
            for (unsigned j = 0; j < 4; ++j) {
                Tuple swapped = ordered[i];
                std::swap(swapped[j], swapped[j + 1]);
                unsigned a = root(i), b = root(ordered_id(swapped));
                parent[std::max(a, b)] = std::min(a, b);
            }
        }
        classes.resize(ordered.size());
        for (unsigned i = 0; i < ordered.size(); ++i) {
            unsigned r = root(i);
            if (r == i) {
                classes[i] = representatives.size();
                representatives.push_back(ordered[i]);
                multiset_mass.push_back(0);
            } else {
                classes[i] = classes[r];
            }
            multiset_mass[classes[i]] += ordered_mass[i];
        }
        for (unsigned i = 0; i < representatives.size(); ++i) {
            Tuple sorted = representatives[i];
            std::sort(sorted.begin(), sorted.end());
            unsigned column_stabilizer = 1;
            unsigned run = 1;
            for (unsigned j = 1; j < sorted.size(); ++j) {
                run = sorted[j] == sorted[j-1] ? run + 1 : 1;
                column_stabilizer *= run;
            }
            unsigned orderings = 120 / column_stabilizer;
            if (multiset_mass[i] % orderings)
                throw std::runtime_error("nonintegral orbit mass");
            multiset_mass[i] /= orderings;
        }
        uint64_t expected = 1;
        for (unsigned i = 1; i <= 5; ++i) expected = expected * (alphabet + i - 1) / i;
        if (std::accumulate(multiset_mass.begin(), multiset_mass.end(), uint64_t{0}) != expected)
            throw std::runtime_error("wrong total multiset mass");
    }

    unsigned root(unsigned a) {
        while (a != parent[a]) {
            parent[a] = parent[parent[a]];
            a = parent[a];
        }
        return a;
    }

    void enumerate_stabilizer(Tuple& images, unsigned position, Mask span,
                              std::vector<unsigned>& stabilizer) {
        if (position == 5) {
            stabilizer.push_back(actions.size());
            actions.push_back(geometry.action(dimension, images));
            return;
        }
        Mask candidates = (position < dimension ? geometry.spaces[dimension][0] : ~Mask{0}) & ~span;
        while (candidates) {
            unsigned v = std::countr_zero(candidates);
            candidates &= candidates - 1;
            images[position] = v;
            enumerate_stabilizer(images, position + 1, add_vector(span, v), stabilizer);
        }
    }

    unsigned append_node(unsigned depth, Tuple& prefix, const std::vector<unsigned>& stabilizer) {
        unsigned node = nodes.size();
        if (depth == 5) {
            nodes.push_back({{}, unsigned(ordered.size())});
            ordered.push_back(prefix);
            if (stabilizer.empty() || 9999360 % stabilizer.size())
                throw std::runtime_error("invalid ordered stabilizer");
            ordered_mass.push_back(9999360 / stabilizer.size());
            return node;
        }
        nodes.push_back({std::vector<Edge>(alphabet, {0, 0}), 0});
        for (unsigned i = 0; i < alphabet; ++i) {
            if (nodes[node].edges[i].child) continue;
            std::vector<unsigned> child_group;
            for (unsigned action : stabilizer) {
                unsigned source = actions[action][i];
                if (source == i) child_group.push_back(action);
            }
            prefix[depth] = i;
            unsigned child = append_node(depth + 1, prefix, child_group);
            for (unsigned action : stabilizer) {
                // Use the preimage table to install a map from source to i.
                unsigned source = inverses(action)[i];
                nodes[node].edges[source] = {child, action};
            }
        }
        return node;
    }

    const Action& inverses(unsigned action) {
        if (inverse_actions.empty()) {
            inverse_actions.resize(actions.size());
            for (unsigned a = alphabet; a < actions.size(); ++a) {
                inverse_actions[a].resize(alphabet);
                for (unsigned i = 0; i < alphabet; ++i)
                    inverse_actions[a][actions[a][i]] = i;
            }
        }
        return inverse_actions[action];
    }

    unsigned ordered_id(Tuple tuple) const {
        unsigned node = 0;
        for (unsigned depth = 0; depth < tuple.size(); ++depth) {
            auto [child, action] = nodes[node].edges[tuple[depth]];
            node = child;
            for (unsigned j = depth + 1; j < tuple.size(); ++j)
                tuple[j] = actions[action][tuple[j]];
        }
        return nodes[node].leaf;
    }

    unsigned orbit(Tuple tuple) const { return classes[ordered_id(tuple)]; }

private:
    std::vector<Action> inverse_actions;
};

static bool rank_five_normals(const Geometry& geometry, const Tuple& state) {
    Mask span = 1;
    for (Entry entry : state) {
        Mask hyperplane = geometry.spaces[4][entry];
        unsigned v = 1;
        for (; v < 32; ++v) {
            Mask points = hyperplane;
            while (points && !(std::popcount(std::countr_zero(points) & v) & 1))
                points &= points - 1;
            if (!points) break;
        }
        if (v == 32) throw std::runtime_error("missing hyperplane normal");
        if (span & (Mask{1} << v)) return false;
        span = add_vector(span, v);
    }
    return true;
}

static bool has_reply(const Geometry& g, unsigned k, const Tuple& state, const Tuple& row,
                      const OrbitIndex& index, const std::vector<bool>& winning) {
    std::array<std::array<int, 5>, 5> next{};
    for (unsigned column = 0; column < 5; ++column)
        for (unsigned j = 0; j < 5; ++j)
            next[column][j] = g.next[k][state[column]][row[j]];
    for (const Tuple& perm : g.perms) {
        Tuple successor{};
        unsigned j = 0;
        for (; j < 5; ++j) {
            int id = next[j][perm[j]];
            if (id < 0) break;
            successor[j] = id;
        }
        if (j == 5 && winning[index.orbit(successor)]) return true;
    }
    return false;
}

static unsigned basis_key(const Tuple& row) {
    unsigned code = 0;
    for (unsigned v : row) code = 32 * code + v;
    return code;
}

static uint64_t state_key(const Tuple& state) {
    uint64_t code = 0;
    for (unsigned entry : state) code = 155 * code + entry;
    return code;
}

int main(int argc, char** argv) try {
    if (argc != 2 && argc != 3)
        throw std::runtime_error("usage: binary5_game OUTPUT or binary5_game --check INPUT");
    const bool replay = argc == 3 && std::string(argv[1]) == "--check";
    if (argc == 3 && !replay) throw std::runtime_error("expected --check");
    std::fstream cert(replay ? argv[2] : argv[1], replay ? std::ios::in : std::ios::out);
    if (!cert) throw std::runtime_error("cannot open certificate");
    const std::string magic = "ROTA-BINARY5-v2";
    if (replay) {
        std::string header;
        std::getline(cert, header);
        if (header != magic) throw std::runtime_error("bad header");
    } else {
        cert << magic << '\n';
    }

    Geometry geometry;
    std::unordered_map<unsigned, Tuple> basis_by_key;
    for (const auto& row : geometry.bases) basis_by_key.emplace(basis_key(row), row);
    std::cout << "bases " << geometry.bases.size() << std::endl;
    std::unique_ptr<OrbitIndex> higher;
    std::vector<bool> higher_labels;
    for (int k = 4; k >= 0; --k) {
        auto index = k ? std::make_unique<OrbitIndex>(geometry, k) : nullptr;
        const std::vector<Tuple> empty_state{Tuple{}};
        const auto& states = index ? index->representatives : empty_state;
        std::vector<bool> labels;
        unsigned total_winning = 0;
        uint64_t labelled_winning = 0;
        for (const Tuple& state : states) {
            int tag = 1;
            if (replay) {
                uint64_t read_key;
                int read_k;
                if (!(cert >> read_k >> read_key >> tag) || read_k != k || read_key != state_key(state))
                    throw std::runtime_error("bad record or missing state");
            }
            if (k == 4) {
                int expected = rank_five_normals(geometry, state) ? 1 : 0;
                if (replay && tag != expected) throw std::runtime_error("bad terminal label");
                tag = expected;
            } else if (replay && tag != 1) {
                if (tag <= 0 || !basis_by_key.contains(unsigned(tag)) ||
                    has_reply(geometry, k, state, basis_by_key.at(tag), *higher, higher_labels))
                    throw std::runtime_error("bad defeating basis");
            } else {
                for (const Tuple& row : geometry.bases) {
                    if (has_reply(geometry, k, state, row, *higher, higher_labels)) continue;
                    if (replay) throw std::runtime_error("winning state has a defeating basis");
                    tag = basis_key(row);
                    break;
                }
            }
            if (!replay) cert << k << ' ' << state_key(state) << ' ' << tag << '\n';
            if (tag == 1) {
                ++total_winning;
                labelled_winning += index ? index->multiset_mass[labels.size()] : 1;
            }
            labels.push_back(tag == 1);
        }
        std::cout << "level " << k << " ordered " << (index ? index->ordered.size() : 1)
                  << " orbits " << states.size() << " winning " << total_winning
                  << " losing " << (states.size() - total_winning)
                  << " labelled winning " << labelled_winning << std::endl;
        higher = std::move(index);
        higher_labels = std::move(labels);
    }
    if (replay) {
        std::string excess;
        if (cert >> excess) throw std::runtime_error("excess certificate data");
    } else {
        cert.flush();
        if (!cert) throw std::runtime_error("certificate write failed");
    }
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
