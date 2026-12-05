// Independent cutoff verifier. State-distance intervals split the search;
// the admissible alphabet follows from the one-letter distance inequalities.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

using Bits = std::uint32_t;
using Word = std::uint64_t;
constexpr int Sets = 32;
constexpr int Words = (3125 + 63) / 64;
using Mask = std::array<Word, Words>;

Bits bit(int s) { return Bits(1) << s; }
int take(Bits& bits) {
    const int s = std::countr_zero(bits);
    bits &= bits - 1;
    return s;
}

struct Letter {
    int id;
    std::array<unsigned char, Sets> image{};
};

struct Bounds {
    std::array<int, Sets> lo{}, hi{};
};

class Verifier {
    int n, all, threshold, cutoff;
    int mode;
    int words = 0;
    std::array<Bits, Sets> subsets{}, supersets{}, children{}, destinations{};
    std::array<std::array<Mask, Sets>, Sets> edge{};
    std::vector<std::array<int, Sets>> renamings;
    std::unordered_set<Bits> visited_profiles;
    std::vector<Letter> letters;
    std::vector<int> root_ids;
    std::uint64_t profiles = 0, roots = 0, nodes = 0;

    bool intersects(const Mask& a, const Mask& b) const {
        for (int w = 0; w < words; ++w)
            if (a[w] & b[w]) return true;
        return false;
    }

    bool tighten(const Bounds& before, const Bounds& after, Mask& live) const {
        for (int s = 1; s <= all; ++s) {
            if (after.lo[s] > after.hi[s]) return false;
            for (Bits next = destinations[s]; next;) {
                const int t = take(next);
                if (after.lo[s] > after.hi[t] + 1 &&
                    before.lo[s] <= before.hi[t] + 1) {
                    for (int w = 0; w < words; ++w)
                        live[w] &= ~edge[s][t][w];
                }
            }
        }
        int count = 0;
        for (int w = 0; w < words; ++w) count += std::popcount(live[w]);
        return count >= cutoff;
    }

    bool search(const Bounds& bounds, const Mask& live) {
        ++nodes;
        std::array<int, Sets> parent{}, depth{};
        Bits seen = bit(all);
        Bits queue = seen;
        while (queue) {
            Bits following = 0;
            while (queue) {
                const int s = take(queue);
                const int d = depth[s];
                if (d + bounds.hi[s] < threshold) {
                    // A fixed upper bound at this endpoint conflicts with
                    // the observed path. Split at the first lower-bound drop
                    // along the path from the full state set.
                    int pivot = s;
                    while (bounds.lo[parent[pivot]] < threshold - depth[parent[pivot]]) {
                        assert(parent[pivot] != 0);
                        pivot = parent[pivot];
                    }
                    const int value = threshold - depth[pivot];
                    assert(bounds.lo[pivot] < value && value <= bounds.hi[pivot]);
                    Bounds low = bounds, high = bounds;
                    for (Bits u = subsets[pivot]; u;) {
                        const int x = take(u);
                        low.hi[x] = std::min(low.hi[x], value - 1);
                    }
                    for (Bits u = supersets[pivot]; u;) {
                        const int x = take(u);
                        high.lo[x] = std::max(high.lo[x], value);
                    }
                    Mask low_live = live, high_live = live;
                    return (tighten(bounds, low, low_live) && search(low, low_live))
                        || (tighten(bounds, high, high_live) && search(high, high_live));
                }
                if (std::has_single_bit(unsigned(s))) {
                    if (mode == 1 && d != threshold) return false;
                    std::cout << "survivor threshold=" << d << " ids";
                    for (std::size_t j = 0; j < root_ids.size(); ++j)
                        if (live[j / 64] >> (j % 64) & 1)
                            std::cout << ' ' << root_ids[j];
                    std::cout << '\n';
                    return true;
                }
                if (mode == 1 && d >= threshold) continue;
                for (Bits next = destinations[s] & ~seen; next;) {
                    const int t = take(next);
                    if (intersects(live, edge[s][t])) {
                        parent[t] = s;
                        depth[t] = d + 1;
                        seen |= bit(t);
                        following |= bit(t);
                    }
                }
            }
            queue = following;
        }
        if (mode == 2) {
            std::cout << "survivor nonsynchronizing\n";
            return true;
        }
        return false;
    }

    bool root(Bits collapse) {
        ++profiles;
        if (visited_profiles.contains(collapse)) return false;
        ++roots;
        for (const auto& permutation : renamings) {
            Bits renamed = 0;
            for (Bits sets = collapse; sets;) renamed |= bit(permutation[take(sets)]);
            visited_profiles.insert(renamed);
        }
        Bounds bounds;
        for (int s = 1; s <= all; ++s) {
            if (std::has_single_bit(unsigned(s))) continue;
            if (collapse & bit(s)) bounds.lo[s] = bounds.hi[s] = 1;
            else {
                bounds.lo[s] = 2;
                bounds.hi[s] = threshold + 1;
            }
        }
        bounds.lo[all] = threshold;
        if (mode == 1) bounds.hi[all] = threshold;

        std::vector<const Letter*> admitted;
        for (const auto& letter : letters) {
            bool valid = true;
            for (int s = 1; s <= all && valid; ++s)
                valid = bounds.lo[s] <= bounds.hi[letter.image[s]] + 1;
            if (valid) admitted.push_back(&letter);
        }
        if (admitted.size() < std::size_t(cutoff)) return false;
        edge = {};
        destinations = {};
        root_ids.clear();
        words = int((admitted.size() + 63) / 64);
        Mask live{};
        for (std::size_t j = 0; j < admitted.size(); ++j) {
            const Word flag = Word(1) << (j % 64);
            const auto& letter = *admitted[j];
            root_ids.push_back(letter.id);
            live[j / 64] |= flag;
            for (int s = 1; s <= all; ++s) {
                const int t = letter.image[s];
                destinations[s] |= bit(t);
                edge[s][t][j / 64] |= flag;
            }
        }
        return search(bounds, live);
    }

    bool enumerate(int s, Bits collapse) {
        if (s == all) return root(collapse);
        if (std::has_single_bit(unsigned(s))) return enumerate(s + 1, collapse | bit(s));
        return enumerate(s + 1, collapse) ||
            ((children[s] & collapse) == children[s] && enumerate(s + 1, collapse | bit(s)));
    }

public:
    Verifier(int states, int target, int minimum, int search_mode)
        : n(states), all((1 << n) - 1), threshold(target), cutoff(minimum), mode(search_mode) {}

    bool run() {
        for (int s = 1; s <= all; ++s) {
            for (int t = 1; t <= all; ++t) {
                if ((s & t) == t) subsets[s] |= bit(t);
                if ((s & t) == s) supersets[s] |= bit(t);
            }
            for (Bits u = s; u;) {
                const int i = take(u);
                if (const int child = s ^ (1 << i)) children[s] |= bit(child);
            }
        }
        std::vector<int> permutation(n);
        std::iota(permutation.begin(), permutation.end(), 0);
        do {
            std::array<int, Sets> mapped{};
            for (int s = 1; s <= all; ++s)
                for (Bits u = s; u;) mapped[s] |= 1 << permutation[take(u)];
            renamings.push_back(mapped);
        } while (std::next_permutation(permutation.begin(), permutation.end()));

        int count = 1, identity = 0;
        for (int i = 0; i < n; ++i) {
            identity += i * count;
            count *= n;
        }
        for (int id = 0; id < count; ++id) {
            if (id == identity) continue;
            Letter letter{id};
            std::array<int, 5> image{};
            for (int i = 0, x = id; i < n; ++i, x /= n) image[i] = x % n;
            for (int s = 1; s <= all; ++s)
                for (Bits u = s; u;) letter.image[s] |= 1 << image[take(u)];
            letters.push_back(letter);
        }

        const bool found = enumerate(1, 0);
        std::cout << (found ? "SURVIVOR" : "EXHAUSTED") << " n=" << n
                  << " threshold=" << threshold << " cutoff=" << cutoff << " mode=" << mode
                  << " profiles=" << profiles << " orbits=" << roots
                  << " marked=" << visited_profiles.size() << " nodes=" << nodes << '\n';
        return found;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const int n = std::atoi(argv[1]), target = std::atoi(argv[2]);
    // Modes: 0 requires synchronization, 1 requires exact threshold,
    // and 2 also accepts nonsynchronizing alphabets.
    const int cutoff = std::atoi(argv[3]), mode = std::atoi(argv[4]);
    if (n < 3 || n > 5 || target < 3 || target > 6 || cutoff < 1 ||
        mode < 0 || mode > 2) return 2;
    return Verifier(n, target, cutoff, mode).run() ? 1 : 0;
}
