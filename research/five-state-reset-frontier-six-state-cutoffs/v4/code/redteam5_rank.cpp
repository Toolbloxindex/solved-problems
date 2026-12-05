// Independent rank-five/six check: intersect forward and backward descending closures.
// Arguments: inclusive alphabet cutoff (six states). Exit 1 for an unexpected pool.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Bits = std::uint64_t;
using Pool = std::vector<Bits>;
constexpr int n = 6, full = 63, permutations = 719;
constexpr Bits bit(int s) { return Bits(1) << s; }
int take(Bits& bits) {
    const int s = std::countr_zero(bits);
    bits &= bits - 1;
    return s;
}

struct Map {
    std::array<int, n> f;
    std::array<int, 64> image{};
    int pair_index;
    int omitted;
};
std::vector<Map> maps;
std::vector<int> pairs;
std::array<Bits, n + 1> layer{};
int cutoff;
std::uint64_t nodes = 0, leaves = 0, graph_orbits = 0, roots = 0;

struct Support {
    std::vector<std::pair<int, Bits>> chunks;
    void add(int i) {
        if (chunks.empty() || chunks.back().first != i / 64) chunks.emplace_back(i / 64, 0);
        chunks.back().second |= bit(i % 64);
    }
    bool present(const Pool& pool) const {
        for (auto [i, mask] : chunks)
            if (pool[i] & mask) return true;
        return false;
    }
    void discard(Pool& pool, int& count) const {
        for (auto [i, mask] : chunks) {
            count -= std::popcount(pool[i] & mask);
            pool[i] &= ~mask;
        }
    }
};

struct Root {
    std::vector<const Map*> letters;
    std::array<std::array<Support, 64>, 64> edges;
    std::array<Bits, 64> in{}, out{};
    std::array<Support, 15> pair_support;
    std::array<Support, n> image_support;
    int graph, omitted;

    Root(int graph, int omitted) : graph(graph), omitted(omitted) {}

    bool is_expected(const Pool& pool, int count) const {
        if (count != 2400 || count + permutations < cutoff) return false;
        int possible = full;
        for (unsigned i = 0; i < letters.size(); ++i) {
            if (!(pool[i / 64] & bit(i % 64))) continue;
            const Map& map = *letters[i];
            int pair = pairs[map.pair_index];
            possible &= ~pair;
            for (int z = 0; z < n; ++z) {
                if (map.f[z] != z && map.f[std::countr_zero(unsigned(pair))] != z)
                    possible &= ~(1 << z);
            }
        }
        return possible != 0;
    }

    bool search(Bits positive, Bits negative, const Pool& pool, int count) const {
        if (count + permutations < cutoff) return true;
        for (Bits g = graph; g;)
            if (!pair_support[take(g)].present(pool)) return true;
        for (Bits g = omitted; g;)
            if (!image_support[take(g)].present(pool)) return true;
        ++nodes;
        // A live path from negative to positive must cross a free vertex:
        // every direct edge from a fixed negative to a fixed positive was deleted.
        Bits forward = negative;
        for (int rank = n - 1; rank >= 3; --rank) {
            for (Bits sources = forward & layer[rank]; sources;) {
                int s = take(sources);
                for (Bits targets = out[s] & ~forward; targets;) {
                    int t = take(targets);
                    if (edges[s][t].present(pool)) forward |= bit(t);
                }
            }
        }
        Bits backward = positive;
        for (int rank = 3; rank <= n - 1; ++rank) {
            for (Bits targets = backward & layer[rank - 1]; targets;) {
                int t = take(targets);
                for (Bits sources = in[t] & ~backward; sources;) {
                    int s = take(sources);
                    if (edges[s][t].present(pool)) backward |= bit(s);
                }
            }
        }
        if (!(forward & positive)) {
            ++leaves;
            if (is_expected(pool, count)) return true;
            std::cout << "unexpected pool size=" << count + permutations
                      << " graph=" << graph << " omitted=" << omitted << '\n';
            return false;
        }
        Bits pivots = forward & backward & ~(positive | negative);
        assert(pivots);
        int pivot = 0, yes_count = count + 1, no_count = count + 1;
        Pool yes_pool, no_pool;
        while (pivots) {
            int s = take(pivots), a = count, b = count;
            Pool yes = pool, no = pool;
            for (Bits incoming = in[s] & negative; incoming;)
                edges[take(incoming)][s].discard(yes, a);
            for (Bits outgoing = out[s] & positive; outgoing;)
                edges[s][take(outgoing)].discard(no, b);
            if (std::pair(std::max(a, b), a + b) < std::pair(std::max(yes_count, no_count), yes_count + no_count)) {
                pivot = s;
                yes_count = a;
                no_count = b;
                yes_pool = std::move(yes);
                no_pool = std::move(no);
            }
        }
        assert(pivot);
        return search(positive | bit(pivot), negative, yes_pool, yes_count)
            && search(positive, negative | bit(pivot), no_pool, no_count);
    }

    bool run() {
        for (const Map& map : maps)
            if ((graph & (1 << map.pair_index)) && (omitted & (1 << map.omitted)))
                letters.push_back(&map);
        int count = letters.size();
        if (count + permutations < cutoff) return true;
        Bits positive = 0;
        for (Bits g = graph; g;) positive |= bit(pairs[take(g)]);
        Bits negative = layer[2] & ~positive;
        for (Bits g = omitted; g;) negative |= bit(full ^ (1 << take(g)));
        for (int i = 0; i < count; ++i) {
            const Map& m = *letters[i];
            pair_support[m.pair_index].add(i);
            image_support[m.omitted].add(i);
            int pair = pairs[m.pair_index];
            const unsigned rest = full ^ pair;
            // Each proper input on a descending edge is the double fiber plus
            // a nonempty proper subset of the other points.
            for (unsigned extra = (rest - 1) & rest; extra; extra = (extra - 1) & rest) {
                int s = pair | extra, t = m.image[s];
                edges[s][t].add(i);
                out[s] |= bit(t);
                in[t] |= bit(s);
            }
        }
        Pool pool((count + 63) / 64, ~Bits(0));
        if (count % 64) pool.back() = bit(count % 64) - 1;
        for (Bits g = negative; g;) {
            int s = take(g);
            for (Bits h = out[s] & positive; h;) edges[s][take(h)].discard(pool, count);
        }
        return search(positive, negative, pool, count);
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    cutoff = std::atoi(argv[1]);
    if (cutoff < 3119) return 2;
    std::array<int, 64> pair_index{};
    for (int s = 1; s <= full; ++s) {
        int rank = std::popcount(unsigned(s));
        layer[rank] |= bit(s);
        if (rank == 2) {
            pair_index[s] = pairs.size();
            pairs.push_back(s);
        }
    }
    // Generate the rank-five maps directly from their double fiber and
    // bijections of its five blocks onto five distinct output points.
    for (int i = 0; i < 15; ++i) {
        unsigned pair = pairs[i];
        int u = std::countr_zero(pair), v = std::countr_zero(pair & (pair - 1));
        std::array<int, 6> p{0, 1, 2, 3, 4, 5};
        do {
            Map m;
            m.pair_index = i;
            m.omitted = p.back();
            for (int s = 0, j = 0; s < n; ++s)
                if (s != v) m.f[s] = p[j++];
            m.f[v] = m.f[u];
            for (int s = 1; s <= full; ++s)
                for (Bits b = s; b;) m.image[s] |= 1 << m.f[take(b)];
            maps.push_back(m);
        } while (std::next_permutation(p.begin(), p.end()));
    }
    assert(maps.size() == 10800);

    struct Relabel { std::array<int, 15> pair; std::array<int, n> point; };
    std::vector<Relabel> relabelings;
    std::array<int, n> perm{0, 1, 2, 3, 4, 5};
    do {
        Relabel r;
        r.point = perm;
        for (int i = 0; i < 15; ++i) {
            Bits points = pairs[i];
            int a = perm[take(points)], b = perm[take(points)];
            r.pair[i] = pair_index[(1 << a) | (1 << b)];
        }
        relabelings.push_back(r);
    } while (std::next_permutation(perm.begin(), perm.end()));
    std::array<bool, 32768> seen{};
    unsigned marked = 0;
    for (unsigned g = 0; g < seen.size(); ++g) {
        if (seen[g]) continue;
        ++graph_orbits;
        std::vector<const Relabel*> stabilizer;
        for (const auto& r : relabelings) {
            unsigned h = 0;
            for (Bits b = g; b;) h |= 1 << r.pair[take(b)];
            if (!seen[h]) { seen[h] = true; ++marked; }
            if (g == h) stabilizer.push_back(&r);
        }
        Bits seen_images = 0;
        for (unsigned i = 0; i <= full; ++i) {
            if (seen_images & bit(i)) continue;
            for (const Relabel* r : stabilizer) {
                int remapped = 0;
                for (Bits b = i; b;) remapped |= 1 << r->point[take(b)];
                seen_images |= bit(remapped);
            }
            ++roots;
            if (std::popcount(g) * std::popcount(i) * 120 + permutations < cutoff) continue;
            if (!Root(g, i).run()) return 1;
        }
        assert(seen_images == ~Bits(0));
        if (graph_orbits % 32 == 0)
            std::cout << "progress graphs=" << graph_orbits << " roots=" << roots << " nodes=" << nodes << std::endl;
    }
    assert(marked == seen.size());
    std::cout << "EXHAUSTED cutoff=" << cutoff << " labeled_graphs=" << marked
              << " graph_orbits=" << graph_orbits << " joint_roots=" << roots
              << " nodes=" << nodes << " family_leaves=" << leaves << '\n';
    return (cutoff == 3119 && !leaves) ? 1 : 0;
}
