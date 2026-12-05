// Sharp cardinality search restricted to rank n-1 and n at threshold n.
// Args: n, inclusive cutoff, output prefix, split-image-roots (0/1), [all].
// IDs encode f(0) as the least significant digit. Exit 0: complete search.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using Bits = uint64_t;
using Pool = std::vector<Bits>;
Bits bit(int i) { return Bits(1) << i; }
int pop(Bits& b) {
    int v = std::countr_zero(b);
    b &= b - 1;
    return v;
}
struct Edge {
    std::vector<std::pair<int, Bits>> chunks;
    void add(int i) {
        if (chunks.empty() || chunks.back().first != i / 64)
            chunks.emplace_back(i / 64, 0);
        chunks.back().second |= bit(i % 64);
    }
    bool present(const Pool& pool) const {
        for (auto [i, mask] : chunks)
            if (pool[i] & mask) return true;
        return false;
    }
    void remove(Pool& pool, int& size) const {
        for (auto [i, mask] : chunks) {
            size -= std::popcount(pool[i] & mask);
            pool[i] &= ~mask;
        }
    }
};
struct Map {
    int id, pair;
    std::array<int, 64> image;
};
int n, full, perms, cutoff, best = 0;
uint64_t nodes = 0, total_orbits = 0, image_roots = 0;
uint64_t family_leaves = 0, other_leaves = 0;
bool fixed_cutoff = false;
std::string prefix;
std::vector<Map> maps;
Bits by_rank[7]{};

struct Search {
    std::vector<const Map*> maps;
    Edge edge[64][64], required[64], image_required[64];
    Bits outgoing[64]{}, incoming[64]{};
    Bits pairs, images;
    bool matches_family(const Pool& pool, int size) const {
        int factorial = 1;
        for (int i = 2; i <= n - 2; ++i) factorial *= i;
        if (size != (n - 1) * (n - 1) * (n - 2) * factorial) return false;
        int distinguished = full;
        for (size_t i = 0; i < maps.size(); ++i) {
            if (!(pool[i / 64] & bit(i % 64))) continue;
            const Map& f = *maps[i];
            distinguished &= ~f.pair;
            for (int z = 1; z <= full; z <<= 1)
                if (f.image[z] != z && f.image[f.pair] != z) distinguished &= ~z;
        }
        return distinguished;
    }
    void visit(Bits yes, Bits no, const Pool& pool, int size) {
        if (size + perms < cutoff) return;
        for (Bits p = pairs; p;)
            if (!required[pop(p)].present(pool)) return;
        for (Bits p = images; p;)
            if (!image_required[pop(p)].present(pool)) return;
        ++nodes;
        Bits reachable = yes;
        int next[64]{};
        int conflict = 0;
        for (int rank = 3; rank <= n && !conflict; ++rank) {
            for (Bits src = by_rank[rank] & ~reachable; src && !conflict;) {
                int s = pop(src);
                for (Bits dst = outgoing[s] & reachable; dst;) {
                    int t = pop(dst);
                    if (!edge[s][t].present(pool)) continue;
                    reachable |= bit(s);
                    next[s] = t;
                    if (no & bit(s)) conflict = s;
                    break;
                }
            }
        }
        if (conflict) {
            // Every solution assigns at least one undecided vertex on this path.
            // Choose the split with greatest minimum loss of maps.
            int pivot = 0, as_yes_size = 0, as_no_size = 0;
            Pool as_yes, as_no;
            for (int s = next[conflict]; !(yes & bit(s)); s = next[s]) {
                Pool a = pool, b = pool;
                int ka = size, kb = size;
                for (Bits src = incoming[s] & no; src;)
                    edge[pop(src)][s].remove(a, ka);
                for (Bits dst = outgoing[s] & yes; dst;)
                    edge[s][pop(dst)].remove(b, kb);
                if (!pivot || std::max(ka, kb) < std::max(as_yes_size, as_no_size)) {
                    pivot = s;
                    as_yes = std::move(a);
                    as_no = std::move(b);
                    as_yes_size = ka;
                    as_no_size = kb;
                }
            }
            if (!pivot) std::abort();  // A direct conflicting edge was already removed.
            if (as_yes_size >= as_no_size) {
                visit(yes | bit(pivot), no, as_yes, as_yes_size);
                visit(yes, no | bit(pivot), as_no, as_no_size);
            } else {
                visit(yes, no | bit(pivot), as_no, as_no_size);
                visit(yes | bit(pivot), no, as_yes, as_yes_size);
            }
            return;
        }
        const int count = size + perms;
        if (count < cutoff) std::abort();
        if (fixed_cutoff) {
            if (matches_family(pool, size)) ++family_leaves;
            else ++other_leaves;
            if (count <= best) return;
        } else {
            cutoff = count + 1;
        }
        best = count;
        std::ofstream out(prefix + ".ids");
        for (size_t i = 0; i < maps.size(); ++i)
            if (pool[i / 64] & bit(i % 64)) out << maps[i]->id << '\n';
        for (const Map& f : ::maps)
            if (!f.pair) out << f.id << '\n';
        if (!(out << std::flush)) std::abort();
        std::cout << "best=" << best << " pair_mask=" << pairs << " nodes=" << nodes << std::endl;
    }
    Search(Bits p, Bits im, bool split_images) : pairs(p), images(im) {
        for (const Map& f : ::maps)
            if (f.pair && (pairs & bit(f.pair)) && (!split_images || (images & bit(f.image[full]))))
                maps.push_back(&f);
        const int k = maps.size();
        if (k + perms < cutoff) return;
        for (int i = 0; i < k; ++i) {
            const Map& f = *maps[i];
            required[f.pair].add(i);
            if (split_images) image_required[f.image[full]].add(i);
            for (int s = 1; s <= full; ++s) {
                const int t = f.image[s];
                if (std::popcount(unsigned(s)) < 3 || (s & f.pair) != f.pair) continue;
                edge[s][t].add(i);
                outgoing[s] |= bit(t);
                incoming[t] |= bit(s);
            }
        }
        Pool pool((k + 63) / 64, ~Bits(0));
        if (k % 64) pool.back() = bit(k % 64) - 1;
        const Bits yes = pairs | by_rank[1];
        Bits no = (by_rank[2] & ~pairs) | bit(full) | images;
        for (int s = 1; s <= full; ++s) {
            if (std::popcount(unsigned(s)) < 3) continue;
            bool mergeable = false;
            for (Bits p = pairs; p;) {
                int pair = pop(p);
                if ((s & pair) == pair) { mergeable = true; break; }
            }
            if (!mergeable) no |= bit(s);
        }
        if (yes & no) return;
        int size = k;
        for (Bits a = no; a;) {
            int s = pop(a);
            for (Bits b = outgoing[s] & yes; b;) edge[s][pop(b)].remove(pool, size);
        }
        visit(yes, no, pool, size);
    }
};

int main(int argc, char** argv) {
    if (argc != 5 && (argc != 6 || std::string(argv[5]) != "all")) return 2;
    fixed_cutoff = argc == 6;
    n = std::stoi(argv[1]);
    cutoff = std::stoi(argv[2]);
    prefix = argv[3];
    const int split_images = std::stoi(argv[4]);
    if (n < 3 || n > 6 || cutoff < 1 || split_images < 0 || split_images > 1) return 2;
    const int initial = cutoff;
    full = (1 << n) - 1;
    for (int s = 1; s <= full; ++s) by_rank[std::popcount(unsigned(s))] |= bit(s);
    int total = 1;
    for (int i = 0; i < n; ++i) total *= n;
    for (int id = 0; id < total; ++id) {
        int f[6]{}, fiber[6]{}, rank = 0;
        bool identity = true;
        for (int i = 0, d = id; i < n; ++i, d /= n) {
            f[i] = d % n;
            fiber[f[i]] |= 1 << i;
            identity &= f[i] == i;
        }
        for (int b : fiber) rank += b != 0;
        if (identity || rank < n - 1) continue;
        Map m{.id = id, .pair = 0, .image = {}};
        if (rank == n) ++perms;
        for (int b : fiber) if (std::popcount(unsigned(b)) == 2) m.pair = b;
        for (int s = 1; s <= full; ++s)
            m.image[s] = m.image[s & (s - 1)] | (1 << f[std::countr_zero(unsigned(s))]);
        maps.push_back(m);
    }
    std::vector<std::array<int, 64>> relabelings;
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 0);
    do {
        auto& table = relabelings.emplace_back();
        for (int s = 1; s <= full; ++s)
            table[s] = table[s & (s - 1)] | (1 << p[std::countr_zero(unsigned(s))]);
    } while (std::next_permutation(p.begin(), p.end()));
    std::vector<Bits> seen;
    for (Bits pairs = by_rank[2];; pairs = (pairs - 1) & by_rank[2]) {
        if (!std::binary_search(seen.begin(), seen.end(), pairs)) {
            std::vector<Bits> orbit;
            std::vector<const std::array<int, 64>*> stabilizer;
            for (const auto& relabel : relabelings) {
                Bits image = 0;
                for (Bits b = pairs; b;) image |= bit(relabel[pop(b)]);
                orbit.push_back(image);
                if (image == pairs) stabilizer.push_back(&relabel);
            }
            std::sort(orbit.begin(), orbit.end());
            orbit.erase(std::unique(orbit.begin(), orbit.end()), orbit.end());
            const size_t old = seen.size();
            seen.insert(seen.end(), orbit.begin(), orbit.end());
            std::inplace_merge(seen.begin(), seen.begin() + old, seen.end());
            ++total_orbits;
            if (split_images) {
                for (Bits images = by_rank[n - 1];; images = (images - 1) & by_rank[n - 1]) {
                    bool minimal = true;
                    for (const auto* relabel : stabilizer) {
                        Bits remapped = 0;
                        for (Bits b = images; b;) remapped |= bit((*relabel)[pop(b)]);
                        if (remapped < images) { minimal = false; break; }
                    }
                    if (minimal) {
                        ++image_roots;
                        Search search(pairs, images, true);
                    }
                    if (!images) break;
                }
            } else {
                Search search(pairs, 0, false);
            }
        }
        if (!pairs) break;
    }
    std::cout << "EXHAUSTED n=" << n << " threshold=" << n << " initial=" << initial
              << " final=" << cutoff << " best=" << best << " orbits=" << total_orbits
              << " graphs=" << seen.size() << " image_roots=" << image_roots
              << " nodes=" << nodes;
    if (fixed_cutoff) std::cout << " family_leaves=" << family_leaves << " other_leaves=" << other_leaves;
    std::cout << '\n';
}
