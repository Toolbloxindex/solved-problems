// Alternate replay of the four-block exclusion. Uses a bitset graph,
// complement counts for cover tests, and an independent search traversal.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <vector>

using Mask = std::uint32_t;
using Bits = std::bitset<2048>;
constexpr Mask all = (1u << 20) - 1;

struct FamilySearch {
    std::vector<std::vector<Mask>> residuals;
    std::vector<std::vector<std::int8_t>> allowed_cache;
    std::vector<Mask> blocks;
    std::vector<Bits> neighbors;
    std::vector<unsigned> selected;
    std::vector<std::unique_ptr<Bits>> triples;
    std::uint64_t nodes = 0;
    std::array<Bits, 20> at_point{};
    std::array<int, 20> count{};
    std::array<int, 20> lower{};
    std::array<int, 20> upper{};
    bool constrained = false;

    FamilySearch(const std::vector<Mask> &anchors) : residuals(7), allowed_cache(7) {
        residuals[0].push_back(all);
        unsigned seen = 0;
        for (Mask a : anchors) {
            for (int j = ++seen; j > 0; --j)
                for (Mask previous : residuals[j - 1])
                    residuals[j].push_back(previous & ~a);
        }
        for (int j = 1; j <= 6; ++j)
            allowed_cache[j].resize(all + 1);
        // Deliberately use the opposite candidate order from quads.cpp.
        for (Mask b = all; b > 0; --b) {
            if (std::popcount(b) != 4)
                continue;
            bool linear = true;
            for (Mask a : anchors)
                if (std::popcount(a & b) > 1)
                    linear = false;
            if (linear && allowed(b, 1))
                blocks.push_back(b);
        }
        if (blocks.size() > Bits().size())
            throw std::runtime_error("graph exceeds bitset width");
        neighbors.resize(blocks.size());
        for (unsigned i = 0; i < blocks.size(); ++i)
            for (int p = 0; p < 20; ++p)
                if (blocks[i] & (1u << p))
                    at_point[p].set(i);
        triples.resize(blocks.size() * blocks.size());
        for (unsigned i = 0; i < blocks.size(); ++i)
            for (unsigned j = i + 1; j < blocks.size(); ++j)
                if (std::popcount(blocks[i] & blocks[j]) <= 1 && allowed(blocks[i] | blocks[j], 2)) {
                    neighbors[i].set(j);
                    neighbors[j].set(i);
                }
    }

    bool allowed(Mask u, unsigned n) {
        auto &cached = allowed_cache[n][u];
        if (cached != 0)
            return cached > 0;
        for (unsigned a = 0; a + n <= 6; ++a)
            for (auto r : residuals[a])
                if (std::popcount(r & ~u) <= int(2 * (6 - a - n))) {
                    cached = -1;
                    return false;
                }
        cached = 1;
        return true;
    }

    bool cover_test(Mask u, unsigned n, unsigned start) {
        // Singles and pairs have been checked when building the graph.
        if (n >= 3 && !allowed(u, n))
            return false;
        if (n == 6)
            return true;
        for (unsigned i = start; i < selected.size(); ++i)
            if (!cover_test(u | blocks[selected[i]], n + 1, i + 1))
                return false;
        return true;
    }

    const Bits &coexist(unsigned i, unsigned j) {
        auto &cache = triples[std::min(i, j) * blocks.size() + std::max(i, j)];
        if (!cache) {
            Bits compatible = neighbors[i] & neighbors[j];
            Mask pair = blocks[i] | blocks[j];
            for (auto k = compatible._Find_first(); k < blocks.size(); k = compatible._Find_next(k))
                if (!allowed(pair | blocks[k], 3))
                    compatible.reset(k);
            cache = std::make_unique<Bits>(compatible);
        }
        return *cache;
    }

    bool point_feasible(Bits &options, int need) {
        if (!constrained)
            return true;
        for (int p = 0; p < 20; ++p) {
            if (count[p] > upper[p])
                return false;
            if (count[p] == upper[p])
                options &= ~at_point[p];
        }
        int required = 0;
        for (int p = 0; p < 20; ++p) {
            int deficit = lower[p] - count[p];
            if (deficit <= 0)
                continue;
            if (deficit > need || (options & at_point[p]).count() < unsigned(deficit))
                return false;
            required += deficit;
        }
        return required <= 4 * need;
    }

    bool find(Bits options, int need) {
        ++nodes;
        if (!point_feasible(options, need) || options.count() < unsigned(need))
            return false;
        std::vector<unsigned> order;
        std::vector<int> bounds;
        Bits to_color = options;
        for (int n_colors = 1; to_color.any(); ++n_colors) {
            Bits available = to_color;
            // libstdc++ finds the next set bit without visiting every unset bit.
            for (auto i = available._Find_first(); i < blocks.size(); i = available._Find_next(i)) {
                order.push_back(i);
                bounds.push_back(n_colors);
                to_color.reset(i);
                available &= ~neighbors[i];
            }
        }
        for (int j = int(order.size()) - 1; j >= 0 && bounds[j] >= need; --j) {
            auto i = order[j];
            options.reset(i);
            if (!cover_test(blocks[i], 1, 0))
                continue;
            if (need == 1 && !constrained)
                return true;
            Bits tail = neighbors[i] & options;
            for (auto j : selected)
                tail &= coexist(i, j);
            selected.push_back(i);
            if (constrained)
                for (int p = 0; p < 20; ++p)
                    count[p] += bool(blocks[i] & (1u << p));
            if ((need == 1 && point_feasible(tail, 0)) || (need > 1 && find(tail, need - 1)))
                return true;
            if (constrained)
                for (int p = 0; p < 20; ++p)
                    count[p] -= bool(blocks[i] & (1u << p));
            selected.pop_back();
        }
        return false;
    }
};

int main(int argc, char **argv) {
    int seed_count = 0;
    bool forced_sides = false;
    if (argc == 2 && std::string_view(argv[1]) == "--seeded") {
        seed_count = 2;
    } else if (argc == 3 && std::string_view(argv[1]) == "--seed-count") {
        seed_count = std::stoi(argv[2]);
    } else if (argc == 3 && std::string_view(argv[1]) == "--forced-count") {
        seed_count = 2 * std::stoi(argv[2]);
        forced_sides = true;
    } else if (argc != 1) {
        return 1;
    }
    if (seed_count < 0 || seed_count > 6)
        return 1;
    int k, target, order;
    std::vector<Mask> previous_anchors;
    std::unique_ptr<FamilySearch> state;
    while (std::cin >> k >> target >> order) {
        if (k < 1 || k > 6 || order != 6 || target < 1)
            return 1;
        std::vector<Mask> anchors(k);
        for (auto &a : anchors)
            if (!(std::cin >> a))
                return 1;
        if (!state || previous_anchors != anchors) {
            state = std::make_unique<FamilySearch>(anchors);
            previous_anchors = anchors;
        }
        FamilySearch &search = *state;
        search.selected.clear();
        search.count.fill(0);
        search.nodes = 0;
        Bits options;
        for (unsigned i = 0; i < search.blocks.size(); ++i)
            options.set(i);
        if (target <= seed_count)
            return 1;
        Mask forced_anchors = 0;
        std::vector<Mask> seeds;
        for (int j = 0; j < seed_count; ++j) {
            if (forced_sides && j % 2 == 0) {
                unsigned side;
                if (!(std::cin >> side) || side >= anchors.size() || (forced_anchors >> side) & 1)
                    return 1;
                forced_anchors |= 1u << side;
            }
            Mask seed;
            if (!(std::cin >> seed))
                return 1;
            unsigned i = 0;
            while (i < search.blocks.size() && search.blocks[i] != seed)
                ++i;
            if (i == search.blocks.size() || !options.test(i) || !search.cover_test(seed, 1, 0))
                return 1;
            options &= search.neighbors[i];
            for (auto v : search.selected)
                options &= search.coexist(i, v);
            search.selected.push_back(i);
            seeds.push_back(seed);
        }
        bool result = false;
        if (forced_sides) {
            search.constrained = true;
            for (int p = 0; p < 20; ++p) {
                const Mask bit = 1u << p;
                int anchored = 0, unforced = 0, seeded = 0;
                for (int s = 0; s < k; ++s) {
                    if (anchors[s] & bit) {
                        ++anchored;
                        unforced += !(forced_anchors & (1u << s));
                    }
                }
                for (Mask b : seeds)
                    seeded += bool(b & bit);
                int free = 8 - seed_count / 2 - unforced;
                search.upper[p] = std::min(free, (19 - 4 * anchored - 3 * seeded) / 3);
                search.lower[p] = std::max(0, 11 - 3 * anchored - 2 * seeded - free);
            }
            // Choosing all quads is necessary under the point lower bounds.
            // Try every possible total, since a q-minimum subset may lose incidences.
            for (int q = 24 - k; q >= target && !result; --q)
                result = search.find(options, q - seed_count);
        } else {
            result = search.find(options, target - seed_count);
        }
        std::cout << "candidate blocks=" << options.count() << " nodes=" << search.nodes
                  << " feasible=" << result << std::endl;
    }
}
