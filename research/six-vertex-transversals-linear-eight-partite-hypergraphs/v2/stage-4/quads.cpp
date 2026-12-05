// Exhaustion of four-block families against a fixed roster of five-blocks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using Mask = unsigned;
constexpr int points = 20;
constexpr Mask universe = (1u << points) - 1;
using Family = std::vector<Mask>;

struct Search {
    Family anchors;
    Family candidates;
    std::array<Family, 7> anchor_unions;
    std::array<std::vector<std::int8_t>, 7> memo;
    std::vector<std::vector<bool>> adjacent;
    std::vector<int> chosen;
    std::array<Family, 6> subsets;
    std::uint64_t nodes = 0;
    int target;
    int order;

    explicit Search(Family fixed, int required, int limit)
        : anchors(std::move(fixed)), target(required), order(limit) {
        for (Mask select = 0; select < (1u << anchors.size()); ++select) {
            Mask united = 0;
            for (unsigned i = 0; i < anchors.size(); ++i)
                if (select & (1u << i))
                    united |= anchors[i];
            anchor_unions[std::popcount(select)].push_back(united);
        }
        for (int j = 1; j <= order; ++j)
            memo[j].resize(1u << points);
        for (Mask b = 0; b <= universe; ++b)
            if (std::popcount(b) == 4 && allowed(b, 1)
                && std::ranges::all_of(anchors, [&](Mask a) { return std::popcount(a & b) <= 1; }))
                candidates.push_back(b);
        adjacent.assign(candidates.size(), std::vector<bool>(candidates.size()));
        for (unsigned i = 0; i < candidates.size(); ++i)
            for (unsigned j = 0; j < i; ++j) {
                Mask b = candidates[i], c = candidates[j];
                adjacent[i][j] = adjacent[j][i] = std::popcount(b & c) <= 1 && allowed(b | c, 2);
            }
        subsets[0].push_back(0);
    }

    bool allowed(Mask united, int j) {
        auto &value = memo[j][united];
        if (value)
            return value == 1;
        for (int i = 0; i + j <= 6; ++i)
            for (auto mask : anchor_unions[i])
                if (std::popcount(united | mask) >= 8 + 2 * (i + j)) {
                    value = -1;
                    return false;
                }
        value = 1;
        return true;
    }

    bool extend(const std::vector<int> &options, int need) {
        ++nodes;
        if (need == 0)
            return true;
        // A proper coloring of the remaining pairwise compatibility graph
        // bounds clique size, including in every prefix of this ordering.
        std::vector<std::vector<int>> colors;
        for (auto i : options) {
            auto slot = std::ranges::find_if(colors, [&](const auto &class_) {
                return std::ranges::none_of(class_, [&](int j) { return adjacent[i][j]; });
            });
            if (slot == colors.end())
                colors.push_back({i});
            else
                slot->push_back(i);
        }
        for (int i = int(colors.size()) - 1; i >= need - 1; --i) {
            // Assemble the remaining vertices in a fixed order.
            std::vector<int> earlier;
            for (int j = 0; j <= i; ++j)
                earlier.insert(earlier.end(), colors[j].begin(), colors[j].end());
            for (auto it = colors[i].rbegin(); it != colors[i].rend(); ++it) {
                int v = *it;
                earlier.pop_back();
                Mask b = candidates[v];
                bool valid = true;
                for (int j = 2; j < order && valid; ++j)
                    for (auto base : subsets[j])
                        if (!allowed(base | b, j + 1)) {
                            valid = false;
                            break;
                        }
                if (!valid)
                    continue;
                std::vector<int> tail;
                for (auto w : earlier)
                    if (adjacent[v][w])
                        tail.push_back(w);
                if (int(tail.size()) < need - 1)
                    continue;
                std::array<std::size_t, 6> sizes{};
                for (int j = order - 1; j >= 1; --j) {
                    sizes[j] = subsets[j].size();
                    for (auto base : subsets[j - 1])
                        subsets[j].push_back(base | b);
                }
                chosen.push_back(v);
                if (extend(tail, need - 1))
                    return true;
                chosen.pop_back();
                for (int j = 1; j < order; ++j)
                    subsets[j].resize(sizes[j]);
            }
        }
        return false;
    }

    void run(const Family &seeds) {
        for (Mask block : seeds) {
            auto slot = std::ranges::find(candidates, block);
            if (slot == candidates.end())
                throw std::runtime_error("invalid seed block");
            int v = int(slot - candidates.begin());
            for (auto u : chosen)
                if (!adjacent[v][u])
                    throw std::runtime_error("incompatible seed blocks");
            for (int j = order - 1; j >= 1; --j)
                for (auto base : subsets[j - 1])
                    subsets[j].push_back(base | block);
            chosen.push_back(v);
        }
        std::vector<int> options;
        for (unsigned i = 0; i < candidates.size(); ++i)
            if (std::ranges::all_of(chosen, [&](int v) { return adjacent[i][v]; }))
                options.push_back(i);
        bool has_family = extend(options, target - int(seeds.size()));
        std::cout << "candidate blocks=" << options.size() << " nodes=" << nodes
                  << " feasible=" << has_family;
        for (auto v : chosen)
            std::cout << ' ' << candidates[v];
        std::cout << std::endl;
    }
};

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--seeded"))
        return 1;
    const bool seeded = argc == 2;
    int k, target, order;
    while (std::cin >> k >> target >> order) {
        if (k < 1 || k > 6 || target < 1 || order < 2 || order > 6)
            return 1;
        Family anchors(k);
        for (auto &a : anchors)
            if (!(std::cin >> a))
                return 1;
        Search search(anchors, target, order);
        Family seeds(seeded ? 2 : 0);
        for (auto &q : seeds)
            if (!(std::cin >> q))
                return 1;
        search.run(seeds);
    }
}
