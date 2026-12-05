// Independent threshold-six audit. Propagate deadline constraints forward
// along paths in a candidate superalphabet. The static suffix bounds are conditional
// on an exact one-letter pair graph and the required alphabet cardinality.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bits = std::uint64_t;
using Pool = std::vector<Bits>;
constexpr int full = 63, depth = 6, rank_five_limit = 2400;
constexpr Bits bit(int i) { return Bits(1) << i; }
int pop(Bits& bits) {
    int i = std::countr_zero(bits);
    bits &= bits - 1;
    return i;
}
struct Map {
    std::array<unsigned char, 64> image{};
    unsigned kernel = 0;
    int rank = 0;
};
struct Relabeling {
    std::array<unsigned char, 64> sets{};
    std::array<unsigned, 15> pairs{};
};
std::vector<Map> maps;
std::vector<Relabeling> symmetries;
std::vector<int> pair_sets;
std::array<int, 64> pair_index{};
Bits singles = 0;
int cutoff, minimum_rank;
std::uint64_t roots = 0, nodes = 0;

void generate() {
    for (unsigned s = 1; s <= full; ++s) {
        switch (std::popcount(s)) {
        case 1: singles |= bit(s); break;
        case 2: pair_index[s] = pair_sets.size(); pair_sets.push_back(s); break;
        }
    }
    auto action = [](const std::array<int, 6>& f) {
        std::array<unsigned char, 64> images{};
        for (unsigned s = 1; s <= full; ++s)
            images[s] = images[s & (s - 1)] | (1 << f[std::countr_zero(s)]);
        return images;
    };
    std::array<int, 6> f{0, 1, 2, 3, 4, 5};
    do {
        Relabeling p{action(f), {}};
        for (int i = 0; i < 15; ++i) p.pairs[i] = 1U << pair_index[p.sets[pair_sets[i]]];
        symmetries.push_back(p);
    } while (std::next_permutation(f.begin(), f.end()));
    auto identity = f;
    for (int i = 0; i < 46656; ++i) {
        int digits = i;
        for (auto& x : f) { x = digits % 6; digits /= 6; }
        if (f == identity) continue;
        Map m{action(f)};
        m.rank = std::popcount(m.image[full]);
        if (m.rank < minimum_rank) continue;
        for (int j = 0; j < 15; ++j)
            if (std::has_single_bit(m.image[pair_sets[j]])) m.kernel |= 1U << j;
        maps.push_back(m);
    }
    assert(symmetries.size() == 720);
    assert(maps.size() == (minimum_rank == 3 ? 45719U : 34919U));
}

unsigned transform_graph(unsigned d, const Relabeling& p) {
    unsigned image = 0;
    for (; d; d &= d - 1) image |= p.pairs[std::countr_zero(d)];
    return image;
}

struct Support {
    std::vector<std::pair<int, Bits>> chunks;
    void add(int i) {
        if (chunks.empty() || chunks.back().first != i / 64) chunks.emplace_back(i / 64, 0);
        chunks.back().second |= bit(i % 64);
    }
    bool intersects(const Pool& pool) const {
        for (auto [w, mask] : chunks) if (pool[w] & mask) return true;
        return false;
    }
};
struct Count {
    int five = 0, other = 0;
    int capacity() const { return std::min(rank_five_limit, five) + other; }
    void add(const Map& f) { (f.rank == 5 ? five : other)++; }
};
using Bounds = std::array<int, 64>;

struct Search {
    std::array<std::array<Support, 64>, 64> edge;
    std::array<Support, 64> image_support, pair_support;
    std::array<Bits, 64> incoming{}, outgoing{};
    std::vector<const Map*> maps;
    Pool five;
    Bits d;
    Bounds upper;

    Search(std::vector<const Map*> eligible, Bits graph, Bounds suffix)
        : maps(std::move(eligible)), five((maps.size()+63)/64), d(graph), upper(suffix) {
        for (int i = 0; i < int(maps.size()); ++i) {
            const Map& f = *maps[i];
            if (f.rank == 5) five[i/64] |= bit(i%64);
            if (f.rank == minimum_rank) image_support[f.image[full]].add(i);
            for (Bits collapsing = d; collapsing;) {
                int p = pop(collapsing);
                if (std::has_single_bit(f.image[p])) pair_support[p].add(i);
            }
            for (int s = 1; s <= full; ++s) {
                int t = f.image[s];
                if (s == t || std::has_single_bit(unsigned(s))) continue;
                incoming[t] |= bit(s);
                outgoing[s] |= bit(t);
                edge[s][t].add(i);
            }
        }
    }

    bool supported(const Pool& pool, Bits images) const {
        for (Bits edges = d; edges;)
            if (!pair_support[pop(edges)].intersects(pool)) return false;
        while (images) if (!image_support[pop(images)].intersects(pool)) return false;
        return true;
    }

    struct Branch {
        Pool pool;
        Count count;
        Bounds lower, upper;
    };

    void omit(Branch& branch, const Support& support) const {
        for (auto [w, mask] : support.chunks) {
            Bits removed = branch.pool[w] & mask;
            branch.pool[w] ^= removed;
            branch.count.five -= std::popcount(removed & five[w]);
            branch.count.other -= std::popcount(removed & ~five[w]);
            if (branch.count.capacity() < cutoff) break;
        }
    }

    Branch split(const Branch& parent, int s, int threshold, bool fast) const {
        Branch branch = parent;
        if (fast) {
            for (int t = s; t && branch.count.capacity() >= cutoff; t = (t-1)&s) {
                if (branch.upper[t] <= threshold) continue;
                branch.upper[t] = threshold;
                for (Bits sources = incoming[t]; sources && branch.count.capacity() >= cutoff;) {
                    int u = pop(sources);
                    if (branch.lower[u] > threshold+1) omit(branch, edge[u][t]);
                }
            }
        } else {
            int extra = full ^ s;
            for (int a = extra;; a = (a-1)&extra) {
                int u = a | s;
                if (branch.lower[u] <= threshold) {
                    branch.lower[u] = threshold+1;
                    for (Bits targets = outgoing[u]; targets && branch.count.capacity() >= cutoff;) {
                        int t = pop(targets);
                        if (branch.upper[t] < threshold) omit(branch, edge[u][t]);
                    }
                }
                if (!a || branch.count.capacity() < cutoff) break;
            }
        }
        return branch;
    }

    // If any possible path would take a known slow subset to a known fast
    // one prematurely, its intermediate deadlines must constrain the pool.
    bool search(const Branch& branch, Bits images) const {
        ++nodes;
        if (!supported(branch.pool, images)) return false;
        Bounds claimed = branch.lower, previous{};
        std::array<Bits, depth+1> queue{};
        for (int s = 1; s <= full; ++s) {
            if (branch.lower[s] > branch.upper[s]) return false;
            if (claimed[s] > 1) queue[claimed[s]] |= bit(s);
        }
        for (int time = depth; time > 0; --time) {
            while (queue[time]) {
                int s = pop(queue[time]);
                if (claimed[s] != time) continue;
                if (branch.upper[s] < time) {
                    int best = branch.count.capacity()+1;
                    int tie = best;
                    Branch fast_child{}, slow_child{};
                    for (int t = previous[s], v = time+1; t; t = previous[t], ++v) {
                        if (v <= branch.lower[t] || v > branch.upper[t]) continue;
                        Branch fast = split(branch, t, v-1, true);
                        Branch slow = split(branch, t, v-1, false);
                        int high = std::max(fast.count.capacity(), slow.count.capacity());
                        int low = std::min(fast.count.capacity(), slow.count.capacity());
                        if (high < cutoff) return false;
                        if (std::pair{high,low} < std::pair{best,tie}) {
                            best = high;
                            tie = low;
                            fast_child = std::move(fast);
                            slow_child = std::move(slow);
                        }
                    }
                    if (best <= branch.count.capacity()) {
                        return (fast_child.count.capacity() >= cutoff && search(fast_child, images)) ||
                               (slow_child.count.capacity() >= cutoff && search(slow_child, images));
                    }
                    // A fixed incompatible edge can occur in an oversized
                    // root pool. Branch on omitting one edge of the path.
                    for (int b = s, a = previous[b]; a; b = a, a = previous[a]) {
                        Branch child = branch;
                        omit(child, edge[a][b]);
                        if (child.count.capacity() >= cutoff && search(child, images)) return true;
                    }
                    return false;
                }
                if (time == 1) continue;
                for (Bits targets = outgoing[s]; targets;) {
                    int t = pop(targets);
                    if (claimed[t] >= time-1 || !edge[s][t].intersects(branch.pool)) continue;
                    claimed[t] = time-1;
                    previous[t] = s;
                    queue[time-1] |= bit(t);
                }
            }
        }
        std::cout << "unrefuted pool size=" << branch.count.five + branch.count.other << '\n';
        return true;
    }

    bool check(Pool pool, Count count, Bits images) const {
        Bounds lower{};
        for (int s = 1; s < full; ++s) {
            if (std::has_single_bit(unsigned(s))) continue;
            lower[s] = 1;
            for (int p : pair_sets)
                if ((s & p) == p && !(d & bit(p))) lower[s] = 2;
            for (Bits todo = images; todo;) {
                int i = pop(todo);
                if ((s & i) == i) lower[s] = 5;
            }
        }
        lower[full] = depth;
        ++roots;
        return search({std::move(pool), count, lower, upper}, images);
    }
};

bool too_fast(const Map& f, int s, const Bounds& upper, int limit) {
    for (int i = 1; i < limit; ++i) {
        s = f.image[s];
        if (upper[s] + i < limit) return true;
    }
    return false;
}

Bounds upper_bounds(const std::vector<const Map*>& pool, Bits d) {
    Bounds upper;
    upper.fill(depth);
    for (int s = 1; s <= full; ++s) if (singles & bit(s)) upper[s] = 0;
    for (int p : pair_sets) {
        if (d & bit(p)) { upper[p] = 1; continue; }
        Count avoiding;
        for (auto* f : pool) if (!((d | singles) & bit(f->image[p]))) avoiding.add(*f);
        upper[p] = avoiding.capacity() < cutoff ? 2 : 3;
    }
    for (int rank = 3; rank <= 6; ++rank) {
        int suffix = 0;
        for (unsigned s = 1; s <= full; ++s)
            if (std::popcount(s) < rank) suffix = std::max(suffix, upper[s]);
        for (unsigned s = 1; s <= full; ++s) {
            if (std::popcount(s) != rank) continue;
            for (int p : pair_sets)
                if ((s & p) == unsigned(p)) upper[s] = std::min(upper[s], upper[p] + suffix);
        }
    }
    // Run in descending mask order, then close under inclusion once.
    for (int s = full; s >= 1; --s) {
        std::array<Count, depth+1> by_suffix{};
        for (auto* f : pool) by_suffix[upper[f->image[s]]].add(*f);
        Count eligible;
        for (int j = depth; j >= 0; --j) {
            eligible.five += by_suffix[j].five;
            eligible.other += by_suffix[j].other;
            if (eligible.capacity() >= cutoff) {
                upper[s] = std::min(upper[s], j + 1);
                break;
            }
        }
        for (int t = (s-1)&s; t; t = (t-1)&s) upper[t] = std::min(upper[t], upper[s]);
    }
    return upper;
}

bool graph(unsigned d) {
    Bits collapsed = 0;
    for (int i = 0; i < 15; ++i) if (d & (1U << i)) collapsed |= bit(pair_sets[i]);
    Bounds coarse;
    coarse.fill(depth);
    for (Bits s = singles; s;) coarse[pop(s)] = 0;
    for (Bits p = collapsed; p;) coarse[pop(p)] = 1;
    std::vector<const Map*> candidates;
    Count total;
    for (const auto& f : maps) {
        if ((f.kernel & ~d) || too_fast(f, full, coarse, depth)) continue;
        candidates.push_back(&f);
        total.add(f);
    }
    if (total.capacity() < cutoff) return false;
    Bounds upper = upper_bounds(candidates, collapsed);
    if (upper[full] < depth) return false;
    std::vector<const Relabeling*> stabilizer;
    for (const auto& p : symmetries) if (transform_graph(d, p) == d) stabilizer.push_back(&p);
    std::vector<int> images;
    for (unsigned i = 1; i < full; ++i) {
        if (std::popcount(i) != minimum_rank || upper[i] < 5) continue;
        images.push_back(i);
    }
    if (images.empty()) return false;
    if (minimum_rank == 3) {
        // Every target has some rank-three image. For each representative
        // choose that image as a compulsory anchor and allow other images.
        for (int image : images) {
            bool canonical = true;
            for (auto* p : stabilizer) if (p->sets[image] < image) canonical = false;
            if (!canonical) continue;
            std::vector<const Map*> allowed;
            Count count;
            for (auto* f : candidates) {
                if (too_fast(*f, full, upper, depth) || too_fast(*f, image, upper, 5)) continue;
                allowed.push_back(f);
                count.add(*f);
            }
            if (count.capacity() < cutoff) continue;
            Search solver(std::move(allowed), collapsed, upper);
            Pool pool(solver.five.size(), ~Bits(0));
            if (solver.maps.size()%64) pool.back() = bit(solver.maps.size()%64)-1;
            if (solver.check(std::move(pool), count, bit(image))) return true;
        }
        return false;
    }

    // Counts classify maps by the rank-four full image and the set of
    // asserted images that would yield a forbidden short power. Rank five
    // and rank six have separate groups. Sum over submasks of the complement.
    const int dim = images.size(), limit = 1 << dim;
    std::array<int, 64> index;
    index.fill(-1);
    for (int i = 0; i < dim; ++i) index[images[i]] = i;
    struct Class { int group; unsigned bad; };
    std::vector<Class> classified;
    std::vector<const Map*> allowed;
    std::vector<std::vector<int>> counts(dim+2, std::vector<int>(limit));
    for (auto* f : candidates) {
        if (too_fast(*f, full, upper, depth)) continue;
        int group = f->rank == 4 ? index[f->image[full]] : dim + (f->rank-5);
        if (group < 0) continue;
        unsigned bad = 0;
        for (int j = 0; j < dim; ++j) if (too_fast(*f, images[j], upper, 5)) bad |= 1U << j;
        if (group < dim && (bad & (1U << group))) continue;
        ++counts[group][bad];
        classified.push_back({group, bad});
        allowed.push_back(f);
    }
    for (auto& row : counts) {
        for (int stride = 1; stride < limit; stride *= 2)
            for (int start = 0; start < limit; start += 2*stride)
                for (int i = start; i < start+stride; ++i) row[i+stride] += row[i];
    }
    Search solver(std::move(allowed), collapsed, upper);
    // Tabulate compatible map bits for each half of a collection. The low
    // and high halves independently test each map's bad image constraints.
    const int half = dim/2, half_limit = 1 << half;
    std::vector<Pool> keep_low(half_limit, Pool(solver.five.size()));
    std::vector<Pool> keep_high(limit / half_limit, Pool(solver.five.size()));
    std::vector<Pool> groups(dim+1, Pool(solver.five.size()));
    for (int i = 0; i < int(classified.size()); ++i) {
        auto [group, bad] = classified[i];
        for (int x = 0; x < half_limit; ++x)
            if (!(bad & unsigned(x))) keep_low[x][i/64] |= bit(i%64);
        for (int x = 0; x < limit/half_limit; ++x)
            if (!(bad & (unsigned(x)<<half))) keep_high[x][i/64] |= bit(i%64);
        groups[std::min(group, dim)][i/64] |= bit(i%64);
    }
    for (unsigned x = 1; x < unsigned(limit); ++x) {
        int complement = (limit-1) ^ x;
        Count count{counts[dim][complement], counts[dim+1][complement]};
        Bits image_sets = 0;
        bool possible = true;
        for (unsigned a = x; a; a &= a-1) {
            int j = std::countr_zero(a);
            if (!counts[j][complement]) { possible = false; break; }
            count.other += counts[j][complement];
            image_sets |= bit(images[j]);
        }
        if (!possible || count.capacity() < cutoff) continue;
        for (auto* p : stabilizer) {
            Bits renamed = 0;
            for (Bits a = image_sets; a;) renamed |= bit(p->sets[pop(a)]);
            if (renamed < image_sets) { possible = false; break; }
        }
        if (!possible) continue;
        Pool pool = groups.back();
        for (unsigned a = x; a; a &= a-1) {
            const auto& group = groups[std::countr_zero(a)];
            for (unsigned w = 0; w < pool.size(); ++w) pool[w] |= group[w];
        }
        for (unsigned w = 0; w < pool.size(); ++w)
            pool[w] &= keep_low[x & (half_limit-1)][w] & keep_high[x >> half][w];
        if (solver.check(std::move(pool), count, image_sets)) return true;
    }
    return false;
}
}

int main(int argc, char** argv) {
    if (argc != 5) throw std::invalid_argument("cutoff rank first last");
    cutoff = std::stoi(argv[1]);
    minimum_rank = std::stoi(argv[2]);
    int first = std::stoi(argv[3]), last = std::stoi(argv[4]);
    if (cutoff < 3130 || (minimum_rank != 3 && minimum_rank != 4) ||
            first < 1 || last < first || last > 156) return 2;
    generate();
    std::vector<bool> marked(1 << 15);
    int orbit = 0;
    for (unsigned d = 0; d < marked.size(); ++d) {
        if (marked[d]) continue;
        ++orbit;
        for (const auto& p : symmetries) marked[transform_graph(d, p)] = true;
        if (orbit < first || orbit > last) continue;
        if (graph(d)) {
            std::cerr << "Unrefuted orbit " << orbit << ", graph " << d << '\n';
            return 1;
        }
        if ((orbit-first+1)%10 == 0)
            std::cout << "through=" << orbit << " roots=" << roots << " nodes=" << nodes << std::endl;
    }
    assert(orbit == 156 && std::count(marked.begin(), marked.end(), true) == 32768);
    std::cout << "exhausted cutoff=" << cutoff << " rank=" << minimum_rank
              << " range=" << first << '-' << last << " roots=" << roots << " nodes=" << nodes << '\n';
}
