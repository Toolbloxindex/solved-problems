#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Layer = std::array<Mask, 3>;
using Signatures = std::vector<std::vector<Mask>>;

struct Transition {
    std::array<int, 3> children;
    Layer proper{};
    std::array<std::array<Layer, 27>, 3> rejected{};
};

struct Boundary {
    Mask proper;
    std::vector<Transition> transitions;
};

std::vector<Boundary> read_boundaries() {
    int count;
    if (!(std::cin >> count)) {
        throw std::runtime_error("missing boundary count");
    }
    std::vector<Boundary> boundaries(count);
    for (auto& boundary : boundaries) {
        int variants;
        std::cin >> boundary.proper >> variants;
        boundary.transitions.resize(variants);
        for (auto& rule : boundary.transitions) {
            int mappings;
            std::cin >> rule.children[0] >> rule.children[1] >> rule.children[2] >> mappings;
            for (int j = 0; j < mappings; ++j) {
                int slot, word, a, b, c;
                std::cin >> slot >> word >> a >> b >> c;
                const Mask bit = Mask{1} << word;
                rule.proper[slot] |= bit;
                rule.rejected[0][a][slot] |= bit;
                rule.rejected[1][b][slot] |= bit;
                rule.rejected[2][c][slot] |= bit;
            }
        }
    }
    if (!std::cin) {
        throw std::runtime_error("incomplete transition table");
    }
    return boundaries;
}

std::vector<Layer> project(const std::vector<Mask>& signatures,
                           const std::array<Layer, 27>& rejected) {
    std::vector<Layer> result;
    for (Mask mask : signatures) {
        Layer layer{};
        while (mask) {
            const auto& item = rejected[std::countr_zero(mask)];
            for (int i = 0; i < 3; ++i) {
                layer[i] |= item[i];
            }
            mask &= mask - 1;
        }
        result.push_back(layer);
    }
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}

std::vector<Mask> maximal(std::unordered_set<Mask> candidates) {
    std::vector<Mask> sorted(candidates.begin(), candidates.end());
    std::sort(sorted.begin(), sorted.end(), [](Mask a, Mask b) {
        const int difference = std::popcount(a) - std::popcount(b);
        return difference == 0 ? a < b : difference > 0;
    });
    std::vector<Mask> kept;
    for (Mask candidate : sorted) {
        if (std::none_of(kept.begin(), kept.end(), [candidate](Mask other) {
                return (candidate & other) == candidate;
            })) {
            kept.push_back(candidate);
        }
    }
    return kept;
}

std::vector<Mask> expand(const Boundary& boundary, const Signatures& lower) {
    std::unordered_set<Mask> candidates{0};
    for (const auto& rule : boundary.transitions) {
        const auto a = project(lower[rule.children[0]], rule.rejected[0]);
        const auto b = project(lower[rule.children[1]], rule.rejected[1]);
        const auto c = project(lower[rule.children[2]], rule.rejected[2]);
        for (const auto& first : a) {
            for (const auto& second : b) {
                Layer remaining;
                for (int i = 0; i < 3; ++i) {
                    remaining[i] = rule.proper[i] & ~(first[i] | second[i]);
                }
                for (const auto& third : c) {
                    const Mask works = (remaining[0] & ~third[0]) |
                                       (remaining[1] & ~third[1]) |
                                       (remaining[2] & ~third[2]);
                    candidates.insert(boundary.proper & ~works);
                }
            }
        }
    }
    return maximal(std::move(candidates));
}

int main(int argc, char** argv) {
    const auto boundaries = read_boundaries();
    const int limit = argc == 2 ? std::stoi(argv[1]) : 2;
    Signatures lower(boundaries.size(), {0});
    for (int depth = 1; depth <= limit; ++depth) {
        Signatures upper;
        std::cout << "Depth " << depth << std::endl;
        for (std::size_t i = 0; i < boundaries.size(); ++i) {
            const auto& boundary = boundaries[i];
            auto masks = expand(boundary, lower);
            std::cout << "Type " << i << " maximal masks " << masks.size()
                      << " maximum rejected " << std::popcount(masks.front())
                      << " proper " << std::popcount(boundary.proper) << std::endl;
            std::cout << "Masks";
            for (Mask mask : masks) {
                std::cout << ' ' << mask;
            }
            std::cout << '\n';
            upper.push_back(std::move(masks));
        }
        if (lower == upper) {
            std::cout << "Fixed point" << std::endl;
            break;
        }
        lower = std::move(upper);
    }
}
