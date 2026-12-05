// Rank-anchored cutoff for six-state basic alphabets with a rank <= 4 letter.
// Reuses the Stage 4 map encoding, downset enumeration ingredients, interval
// split and proof obligations of Search::dfs. Stage 4 remains byte-identical.
#define main stage4_cli
#ifdef STAGE5_USE_RANK_CAP
#include "bounded.cpp"
#else
#include "stage4_intervals.cpp"
#endif
#undef main

namespace {
uint64_t anchors = 0;

struct AnchoredSearch : Search {
    AnchoredSearch(U d, int image, const vector<const Map*>& root_pool) : Search(d) {
        const int rank = popcount(unsigned(image));
        Bounds box;
        for (int s = 1; s <= q; ++s) {
            if (singleton & bit(s)) continue;
            box.lo[s] = (D & bit(s)) ? 1 : 2;
            box.hi[s] = (D & bit(s)) ? 1 : T + 1;
            if ((s & image) == image) box.lo[s] = T - 1;
        }
        box.lo[q] = T;
        required.emplace_back(); // the anchor image must occur
        for (const Map* f : root_pool) {
            const int full_image = f->im[q];
            const int r = popcount(unsigned(full_image));
            if (r < rank || (r == rank && full_image < image)) continue;
            // Prefix one anchor letter, then repeat f; a set in D needs <=1 more step.
            int y = image;
            bool permitted = true;
            for (int j = 1; j <= T - 3; ++j) {
                y = f->im[y];
                if (D & bit(y)) { permitted = false; break; }
            }
            if (!permitted) continue;
            if (full_image == image) add(required[0], ids.size());
            ids.push_back(f);
        }
        const int k = ids.size();
#ifdef STAGE5_USE_RANK_CAP
        const int low_count = rank_mask();
        if (bounded_size(k, low_count) < K) return;
#else
        if (k < K) return;
#endif
        if (required[0].empty()) return;
        for (U a = D & ~singleton; a;) {
            int s = take(a);
            if (D & (up[s] & ~bit(s))) continue;
            auto& support = required.emplace_back();
            for (int i = 0; i < k; ++i)
                if (singleton & bit(ids[i]->im[s])) add(support, i);
            if (support.empty()) return;
        }
        for (int i = 0; i < k; ++i) {
            const Map& f = *ids[i];
            for (int s = 1; s <= q; ++s) {
                if (singleton & bit(s)) continue;
                const int y = f.im[s];
                if (s == y) continue;
                assert(box.lo[s] <= box.hi[y] + 1);
                adj[s] |= bit(y);
                add(edge[s][y], i);
            }
        }
        B pool((k + 63) / 64, ~U(0));
        if (k % 64) pool.back() = bit(k % 64) - 1;
        ++anchors;
#ifdef STAGE5_USE_RANK_CAP
        if (dfs(box, pool, k, low_count)) std::exit(1);
#else
        if (dfs(box, pool, k)) std::exit(1);
#endif
    }
};

U rename(const Perm& permutation, U d) {
    U result = 0;
    for (int i = 0; i < 8; ++i) result |= permutation[i][(d >> (8 * i)) & 255];
    return result;
}
void run_root(U d) {
    vector<const Map*> root_pool;
    U images = 0;
    for (const Map& f : maps) {
        if (f.fibers & ~d) continue;
        int y = q;
        bool permitted = true;
        for (int j = 1; j <= T - 2; ++j) {
            y = f.im[y];
            if (d & bit(y)) { permitted = false; break; }
        }
        if (!permitted) continue;
        const int image = f.im[q];
        if (popcount(unsigned(image)) <= n - 2) images |= bit(image);
        root_pool.push_back(&f);
    }
    if (int(root_pool.size()) < K || !images) return;
    vector<const Perm*> stabilizer;
    for (const Perm& p : sym) if (rename(p, d) == d) stabilizer.push_back(&p);
    while (images && !capped) {
        const int image = take(images);
        bool representative = true;
        for (const Perm* p : stabilizer) {
            if (rename(*p, bit(image)) < bit(image)) { representative = false; break; }
        }
        if (representative) AnchoredSearch(d, image, root_pool);
    }
}
void anchored_roots(U d, U unassigned) {
    if (capped || reached_end) return;
    if (unassigned) {
        const int s = countr_zero(unassigned);
        anchored_roots(d, unassigned & ~up[s]);
        anchored_roots(d | down[s], unassigned & ~down[s]);
        return;
    }
    ++raw_roots;
    if (!canonical(d)) return;
    ++canonical_roots;
    if (canonical_roots > unsigned(last_root)) { reached_end = true; return; }
    if (canonical_roots < unsigned(first_root) || (canonical_roots - 1) % nshards != unsigned(shard)) return;
    ++processed;
    if (processed % 256 == 0)
        cerr << "start root " << canonical_roots << " processed " << processed << " anchors " << anchors
             << " nodes " << nodes << " K " << K << '\n';
    run_root(d);
    if (!capped) completed = canonical_roots;
}
}

int main(int argc, char** argv) {
    if (argc != 8) return 2;
    n = atoi(argv[1]);
    K = atoi(argv[2]);
    shard = atoi(argv[3]);
    nshards = atoi(argv[4]);
    limit = strtoull(argv[5], nullptr, 10);
    first_root = atoi(argv[6]);
    last_root = atoi(argv[7]);
    if (n < 4 || n > 6 || K < 1 || shard < 0 || shard >= nshards || first_root < 1 || last_root < first_root)
        return 2;
    T = n;
    initial_K = K;
    mode = 2;
    options = 2;
    q = (1 << n) - 1;
    // Search::dfs returns early for a surviving pool in standard cutoff mode.
    // This runner exits immediately on such a survivor so later roots cannot mask it.
    init();
    anchored_roots(singleton, down[q] & ~(singleton | bit(q)));
    cout << (capped ? "CAPPED" : "EXHAUSTED") << " n=" << n << " T=" << T << " K=" << K
         << " first=" << first_root << " last=" << last_root << " completed=" << completed
         << " shard=" << shard << '/' << nshards << " raw=" << raw_roots << " canonical=" << canonical_roots
         << " processed=" << processed << " anchors=" << anchors << " nodes=" << nodes << '\n';
    return capped ? 3 : 0;
}
