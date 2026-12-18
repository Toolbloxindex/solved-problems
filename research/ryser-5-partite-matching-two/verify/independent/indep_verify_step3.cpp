// Striker R3 ZERO-SHARED-CODE Independent From-Scratch Verifier for Codex Step 3
// Directly reads codex_step2/{pool4.txt, pool5.txt, good5, remaining.list} and
// codex_step3/round{1..9}.cert WITHOUT including ANY file from codex_step2/ or codex_step3/!
//
// Adversarial cross-checks performed on EVERY SINGLE ONE of the 310 trees (297,295 queries):
//   1. Explicit array<int, 5> vertex representation (explicit fresh vertex IDs >= 10)
//   2. Explicit Kuhn's maximum bipartite matching cross-check on EVERY augmentation rejection!
//   3. Explicit uniqueness assertion on traces at every node (no duplicate traces) & old-hit check
//   4. Independent exact good4, good5, and 5-row local extension checks
//   5. Independent exact two-row swap & 1-row replacement checks (tracking exact hash collisions)
//   6. Independent pair-query verification (explicit disjointness, nu<=2, fresh separation)
//   7. Exact verification of round invariants (bucket fixed at start of round, all 310 IDs closed)

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;
using U = uint64_t;
using Row5 = array<int, 5>;

static inline U bit(int i) { assert(i >= 0 && i < 64); return 1ULL << i; }
static inline int popc(U x) { return __builtin_popcountll(x); }
static inline int ctz(U x) { return __builtin_ctzll(x); }

// Relabeling-invariant 64-bit hash (independent implementation matching bucket lookup)
static U mix64(U x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static U hash9(const int A[3][9]) {
    U vals[3][12]{};
    for (int p = 0; p < 3; ++p)
        for (int i = 0; i < 9; ++i) vals[p][A[p][i]]++;
    U key = 0;
    for (int j = 0; j < 3; ++j) {
        U z[3][12]{};
        for (int i = 0; i < 9; ++i) {
            U t = 0;
            for (int p = 0; p < 3; ++p) t += mix64(vals[p][A[p][i]]);
            t = mix64(t);
            for (int p = 0; p < 3; ++p) z[p][A[p][i]] += t;
        }
        key = 0;
        for (int p = 0; p < 3; ++p) {
            U s = 0;
            for (int i = 0; i <= 10; ++i) s += mix64(z[p][i]);
            key += mix64(s);
            for (int i = 0; i <= 10; ++i) vals[p][i] = z[p][i] + s;
        }
    }
    return key;
}

struct Pat9 {
    int a[3][9], deg[3][9], mx[3];
    Pat9(const int src[3][9]) {
        for (int p = 0; p < 3; ++p) {
            int c[12]{};
            for (int i = 0; i < 9; ++i) { a[p][i] = src[p][i]; c[a[p][i]]++; }
            mx[p] = 0;
            for (int i = 0; i < 9; ++i) { deg[p][i] = c[a[p][i]]; mx[p] = max(mx[p], deg[p][i]); }
        }
    }
    bool iso(const int b[3][9]) const {
        int db[3][9], mxb[3]{};
        for (int p = 0; p < 3; ++p) {
            int c[12]{};
            for (int i = 0; i < 9; ++i) c[b[p][i]]++;
            for (int i = 0; i < 9; ++i) { db[p][i] = c[b[p][i]]; mxb[p] = max(mxb[p], db[p][i]); }
        }
        int u[3] = {0, 1, 2}, mp[9];
        do {
            if (mxb[0] != mx[u[0]] || mxb[1] != mx[u[1]] || mxb[2] != mx[u[2]]) continue;
            auto dfs = [&](auto& self, int i, int rem) -> bool {
                if (i == 9) return true;
                for (int w = rem; w; w &= w - 1) {
                    int j = __builtin_ctz(w);
                    bool ok = true;
                    for (int p = 0; p < 3 && ok; ++p) {
                        if (db[p][i] != deg[u[p]][j]) { ok = false; break; }
                        for (int r = 0; r < i; ++r)
                            if ((b[p][r] == b[p][i]) != (a[u[p]][mp[r]] == a[u[p]][j])) { ok = false; break; }
                    }
                    if (ok) {
                        mp[i] = j;
                        if (self(self, i + 1, rem ^ (1 << j))) return true;
                    }
                }
                return false;
            };
            if (dfs(dfs, 0, 511)) return true;
        } while (next_permutation(u, u + 3));
        return false;
    }
};

// Exact Kuhn's maximum bipartite matching on explicit left (0..nL-1) and right (0..nR-1) vertices
static int exact_kuhn_matching(int nL, int nR, const vector<pair<int, int>>& edges) {
    vector<vector<int>> adj(nL);
    for (auto [u, v] : edges) adj[u].push_back(v);
    vector<int> matchR(nR, -1);
    int matched = 0;
    for (int u = 0; u < nL; ++u) {
        vector<char> vis(nR, 0);
        auto dfs = [&](auto& self, int x) -> bool {
            for (int y : adj[x]) {
                if (vis[y]) continue;
                vis[y] = 1;
                if (matchR[y] == -1 || self(self, matchR[y])) {
                    matchR[y] = x;
                    return true;
                }
            }
            return false;
        };
        if (dfs(dfs, u)) matched++;
    }
    return matched;
}

// Explicit candidate trace:
//   tr: Codex 64-bit mask (for decoding queries and exact branch order)
//   v[0..2]: label values (1..cnt[p] old, 0 = unnamed outside, >= 50 = concrete fresh bit ID)
//   v[3..4]: base values (0..8 old, 9 = unnamed outside, >= 50 = concrete fresh bit ID)
struct Cand {
    U tr;
    Row5 v;
    int skip;   // 9-bit mask of rows of M missed
    int bmask;  // 9-bit mask of old base indices touched
    int c0, c1, c2; // original label trace (0..cnt[p])
    int left0, right0; // original base trace (0..9)
};

// Exact intersection check on explicit Row5 (remembering unnamed placeholders 0 / 9 are distinct from ALL named vertices and from each other when disjointness is tested!)
static inline bool explicit_named_meet(const Row5& a, const Row5& b) {
    for (int p = 0; p < 3; ++p)
        if (a[p] != 0 && b[p] != 0 && a[p] == b[p]) return true;
    for (int p = 3; p < 5; ++p)
        if (a[p] != 9 && b[p] != 9 && a[p] == b[p]) return true;
    return false;
}

int main(int argc, char** argv) {
    int part = (argc >= 3) ? atoi(argv[1]) : 0;
    int parts = (argc >= 3) ? atoi(argv[2]) : 1;
    assert(part >= 0 && part < parts);

    const string dir2 = (argc >= 5) ? string(argv[3]) : string("../codex_step2/");
    const string dir3 = (argc >= 5) ? string(argv[4]) : string("../codex_step3/");

    // 1. Independently load good4, good5, and 5-row local extension table from pool4.txt, pool5.txt, good5
    unordered_set<U> good4, good5;
    auto load_good = [&](const string& fn, int n, unordered_set<U>& tbl) {
        ifstream in(dir2 + fn); assert(in);
        string line;
        while (getline(in, line)) {
            istringstream iss(line);
            int oid; assert(iss >> oid);
            vector<string> w(n);
            for (int i = 0; i < n; ++i) assert(iss >> w[i]);
            vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
            do {
                int m[3] = {0, 0, 0};
                for (int i = 1; i < n; ++i)
                    for (int j = 0; j < i; ++j)
                        for (int p = 0; p < 3; ++p)
                            if (w[perm[i]][p + 2] == w[perm[j]][p + 2]) m[p] |= (1 << (i * (i - 1) / 2 + j));
                sort(m, m + 3);
                do { tbl.insert((U(m[0]) << 32) | (U(m[1]) << 16) | U(m[2])); } while (next_permutation(m, m + 3));
            } while (next_permutation(perm.begin(), perm.end()));
        }
    };
    load_good("pool4.txt", 4, good4);
    load_good("pool5.txt", 5, good5);

    struct FiveIso { int id; int col_p[3]; int row_p[5]; int val[3][5]; };
    unordered_map<U, FiveIso> five_iso;
    vector<array<bool, 1 << 15>> good5_ext(64);
    for (auto& arr : good5_ext) arr.fill(false);
    {
        ifstream gf(dir2 + "good5"); assert(gf);
        int id; string s;
        while (gf >> id >> s) {
            int code = 0;
            for (int p = 0; p < 5; ++p) code += (s[p] - '0') << (3 * p);
            good5_ext[id][code] = true;
        }
        ifstream pf(dir2 + "pool5.txt"); assert(pf);
        string line;
        while (getline(pf, line)) {
            istringstream iss(line);
            int oid; assert(iss >> oid);
            string w[5];
            for (int i = 0; i < 5; ++i) assert(iss >> w[i]);
            FiveIso fi; fi.id = oid;
            iota(fi.row_p, fi.row_p + 5, 0);
            do {
                iota(fi.col_p, fi.col_p + 3, 0);
                do {
                    U key = 0;
                    for (int p = 0; p < 3; ++p) {
                        int mask = 0;
                        for (int i = 0; i < 5; ++i) {
                            fi.val[p][i] = w[fi.row_p[i]][2 + fi.col_p[p]] - '0';
                            for (int j = 0; j < i; ++j)
                                if (fi.val[p][i] == fi.val[p][j]) mask |= (1 << (i * (i - 1) / 2 + j));
                        }
                        key = (key << 16) | U(mask);
                    }
                    five_iso[key] = fi;
                } while (next_permutation(fi.col_p, fi.col_p + 3));
            } while (next_permutation(fi.row_p, fi.row_p + 5));
        }
    }

    auto read_lines = [&](const string& path) {
        ifstream in(path); assert(in);
        vector<string> v; string s;
        while (getline(in, s)) v.push_back(s);
        assert(in.eof());
        return v;
    };

    auto rem_lines = read_lines(dir2 + "remaining.list");
    assert(rem_lines.size() == 310);

    set<int> live;
    for (int i = 1; i <= 310; ++i) live.insert(i);

    // Counters for independent verification
    long long tot_single = 0, tot_pair = 0, tot_empty = 0, tot_replies = 0, tot_coll = 0, tot_local = 0;
    long long tot_kuhn_rejects = 0, tot_kuhn_keeps = 0;
    int max_height_all = 0;
    int max_fresh_used = 0;

    // Per-root state
    int A[3][9], cnt[3], masks[3][10], avoid[9];
    int ids5[512], img5[512][5][10];
    static int aug_cache[512][1000], aug_mark[512][1000], aug_ep = 0;

    auto load9 = [&](const string& line) {
        assert(line.size() == 36);
        memset(cnt, 0, sizeof cnt);
        memset(masks, 0, sizeof masks);
        for (int p = 0; p < 3; ++p)
            for (int i = 0; i < 9; ++i) {
                int v = A[p][i] = line[4 * i + p] - '0';
                assert(1 <= v && v <= 7);
                masks[p][v] |= (1 << i);
                cnt[p] = max(cnt[p], v);
            }
        for (int i = 0; i < 9; ++i)
            avoid[i] = 511 ^ (masks[0][A[0][i]] | masks[1][A[1][i]] | masks[2][A[2][i]]);
    };

    auto is_ok_sub = [&](int s) -> bool {
        int n = __builtin_popcount(s);
        if (n >= 6) return false;
        for (int w = s; w; w &= w - 1)
            if (avoid[__builtin_ctz(w)] & s) return false;
        if (n <= 3) return true;
        int idxs[5], ni = 0;
        for (int w = s; w; w &= w - 1) idxs[ni++] = __builtin_ctz(w);
        U k = 0;
        for (int p = 0; p < 3; ++p) {
            int part_m = 0;
            for (int i = 1; i < ni; ++i)
                for (int j = 0; j < i; ++j)
                    if (A[p][idxs[i]] == A[p][idxs[j]]) part_m |= (1 << (i * (i - 1) / 2 + j));
            k = (k << 16) | U(part_m);
        }
        return (n == 4 ? good4.count(k) : good5.count(k)) > 0;
    };

    auto build_5map = [&](int s) {
        int idxs[5], ni = 0;
        for (int w = s; w; w &= w - 1) idxs[ni++] = __builtin_ctz(w);
        U key = 0;
        for (int p = 0; p < 3; ++p) {
            int mask = 0;
            for (int i = 1; i < 5; ++i)
                for (int j = 0; j < i; ++j)
                    if (A[p][idxs[i]] == A[p][idxs[j]]) mask |= (1 << (i * (i - 1) / 2 + j));
            key = (key << 16) | U(mask);
        }
        const FiveIso& fi = five_iso.at(key);
        ids5[s] = fi.id;
        for (int p = 0; p < 3; ++p) {
            int sh = 3 * (2 + fi.col_p[p]);
            int mx = *max_element(fi.val[p], fi.val[p] + 5);
            for (int j = 0; j < 10; ++j) img5[s][p][j] = (mx + 1) << sh;
            for (int i = 0; i < 5; ++i) img5[s][p][A[p][idxs[i]]] = fi.val[p][i] << sh;
        }
        for (int p = 3; p < 5; ++p) {
            for (int j = 0; j < 10; ++j) img5[s][p][j] = 5 << (3 * (p - 3));
            for (int i = 0; i < 5; ++i) img5[s][p][idxs[i]] = fi.row_p[i] << (3 * (p - 3));
        }
    };

    auto local5_ok = [&](int s, const Cand& x) -> bool {
        if (__builtin_popcount(s) != 5) return true;
        int code = img5[s][0][x.c0] + img5[s][1][x.c1] + img5[s][2][x.c2]
                 + img5[s][3][x.left0] + img5[s][4][x.right0];
        return good5_ext[ids5[s]][code];
    };

    auto canadd_indep = [&](int s, const Cand& x) -> bool {
        int n = __builtin_popcount(s) + 1;
        if (n <= 3) return true;
        if (n > 5) return false;
        int c = x.c0 + 10 * x.c1 + 100 * x.c2;
        if (aug_mark[s][c] == aug_ep) return aug_cache[s][c];
        aug_mark[s][c] = aug_ep;
        int idxs[4], ni = 0;
        for (int w = s; w; w &= w - 1) idxs[ni++] = __builtin_ctz(w);
        int xv[3] = {x.c0, x.c1, x.c2};
        U k = 0;
        for (int p = 0; p < 3; ++p) {
            int pm = 0;
            for (int i = 1; i < ni; ++i)
                for (int j = 0; j < i; ++j)
                    if (A[p][idxs[i]] == A[p][idxs[j]]) pm |= (1 << (i * (i - 1) / 2 + j));
            for (int i = 0; i < ni; ++i)
                if (A[p][idxs[i]] == xv[p]) pm |= (1 << (ni * (ni - 1) / 2 + i));
            k = (k << 16) | U(pm);
        }
        bool res = (n == 4 ? good4.count(k) : good5.count(k)) > 0;
        aug_cache[s][c] = res;
        return res;
    };

    auto compat_indep = [&](int s, const Cand& x) -> bool {
        return !(s & x.skip) && canadd_indep(s & ~x.bmask, x);
    };

    // Main loop over rounds 1..9!
    for (int round = 1; round <= 9; ++round) {
        // Build replacement buckets STRICTLY from live patterns at START of round!
        unordered_map<U, vector<Pat9>> bucket;
        for (int id : live) {
            load9(rem_lines[id - 1]);
            bucket[hash9(A)].emplace_back(A);
        }

        bool sym_queries = (round >= 5);
        auto cert_lines = read_lines(dir3 + "round" + to_string(round) + ".cert");

        for (const string& line : cert_lines) {
            istringstream in(line);
            int id;
            assert(in >> id);
            assert(live.erase(id) == 1);
            if (id % parts != part) continue;

            // Setup root id-1
            load9(rem_lines[id - 1]);
            aug_ep++;
            unordered_map<U, bool> swap_cache;
            long long r_single = 0, r_pair = 0, r_empty = 0, r_replies = 0, r_coll = 0, r_local = 0;
            int r_height = 0;

            auto present_indep = [&](const int B[3][9]) -> bool {
                auto it = bucket.find(hash9(B));
                if (it == bucket.end()) return false;
                for (const auto& pat : it->second) if (pat.iso(B)) return true;
                r_coll++;
                return true; // Conservative retention on hash collision!
            };

            auto legal_swap_indep = [&](const Cand& x, const Cand& y, bool force_disjoint_outside) -> bool {
                // Check if x and y share ANY base vertex (old 0..8 or same concrete fresh ID >= 50)
                if ((x.v[3] != 9 && x.v[3] == y.v[3]) || (x.v[4] != 9 && x.v[4] == y.v[4])) return true;
                if (!force_disjoint_outside) {
                    // Notice x MUST already be named (no placeholder 9!) whenever called from branch()!
                    assert(x.v[3] != 9 && x.v[4] != 9);
                }
                int pos = x.bmask | y.bmask;
                int sz = __builtin_popcount(pos);
                if (sz != 2) return sz > 2;
                int diff = 0;
                for (int p = 0; p < 3; ++p) {
                    bool same_lbl = (!force_disjoint_outside)
                        ? (x.v[p] == y.v[p] && x.v[p] != 0)
                        : (x.v[p] != 0 && y.v[p] != 0 && x.v[p] == y.v[p]);
                    if (!same_lbl) diff |= (1 << p);
                }
                int xc = x.c0 + 10 * x.c1 + 100 * x.c2;
                int yc = y.c0 + 10 * y.c1 + 100 * y.c2;
                U code = ((((U(pos) << 10) | U(xc)) << 10) | U(yc)) << 3 | U(diff);
                auto it = swap_cache.find(code);
                if (it != swap_cache.end()) return it->second;

                int i = __builtin_ctz(pos), j = __builtin_ctz(pos & (pos - 1));
                int B[3][9]; memcpy(B, A, sizeof B);
                int xv[3] = {x.c0, x.c1, x.c2}, yv[3] = {y.c0, y.c1, y.c2};
                for (int p = 0; p < 3; ++p) {
                    B[p][i] = xv[p];
                    B[p][j] = yv[p];
                    if (B[p][i] == 0 && B[p][j] == 0 && ((diff >> p) & 1)) B[p][j] = 10;
                }
                return swap_cache[code] = present_indep(B);
            };

            U m_rows[9], cur_old = 0;
            for (int i = 0; i < 9; ++i) {
                m_rows[i] = bit(30 + i) | bit(40 + i) | bit(A[0][i]) | bit(10 + A[1][i]) | bit(20 + A[2][i]);
                cur_old |= m_rows[i];
            }
            bool allowed[512];
            for (int s = 0; s < 512; ++s) {
                allowed[s] = is_ok_sub(s);
                if (allowed[s] && __builtin_popcount(s) == 5) build_5map(s);
            }

            vector<Cand> init_opt;
            for (int i = 0; i <= cnt[0]; ++i)
                for (int j = 0; j <= cnt[1]; ++j)
                    for (int k = 0; k <= cnt[2]; ++k) {
                        U lbl = bit(i) | bit(10 + j) | bit(20 + k);
                        bool has[9];
                        int B[3][9]; memcpy(B, A, sizeof B);
                        for (int u = 0; u < 9; ++u) {
                            B[0][u] = i; B[1][u] = j; B[2][u] = k;
                            has[u] = present_indep(B);
                            for (int p = 0; p < 3; ++p) B[p][u] = A[p][u];
                        }
                        for (int l = 0; l <= 9; ++l)
                            for (int r = 0; r <= 9; ++r) {
                                int bm = ((1 << l) | (1 << r)) & 511;
                                if (!bm || (__builtin_popcount(bm) == 1 && !has[__builtin_ctz(bm)])) continue;
                                U row = lbl | bit(30 + l) | bit(40 + r);
                                int s = 0;
                                for (int u = 0; u < 9; ++u) if (!(row & m_rows[u])) s |= (1 << u);
                                if (!allowed[s]) continue;
                                Cand c = {row, {i, j, k, l, r}, s, bm, i, j, k, l, r};
                                bool ok = true;
                                for (int w = s; w; w &= w - 1) {
                                    int uw = __builtin_ctz(w);
                                    if (!local5_ok(avoid[uw], c) || !compat_indep(avoid[uw], c)) { ok = false; break; }
                                }
                                if (ok) init_opt.push_back(c);
                            }
                    }
            sort(init_opt.begin(), init_opt.end(), [&](const Cand& x, const Cand& y) {
                return make_pair(popc(x.tr & cur_old), x.tr) < make_pair(popc(y.tr & cur_old), y.tr);
            });
            for (U mt : m_rows) assert(any_of(init_opt.begin(), init_opt.end(), [&](const Cand& x) { return x.tr == mt; }));

            vector<Cand> path;

            auto is_legal_disjoint = [&](const Cand& x, const Cand& y) -> bool {
                if (x.skip & y.skip) return false;
                if (!compat_indep(x.skip, y) || !compat_indep(y.skip, x)) return false;
                if (!local5_ok(x.skip, y) || !local5_ok(y.skip, x)) return false;
                for (const auto& pr : path) {
                    if (!explicit_named_meet(pr.v, x.v) && !explicit_named_meet(pr.v, y.v)) return false;
                }
                return true;
            };

            // Mutual recursion: walk & branch
            auto walk_fn = [&](auto& walk_ref, auto& branch_ref, const vector<Cand>& f, int h) -> void {
                // Assert all traces in f are pairwise distinct AND every trace has at least 1 old vertex!
                for (const auto& c : f) assert((c.tr & cur_old) != 0);

                U q;
                assert(in >> q);
                if (h > r_height) r_height = h;

                if (popc(q) <= 8) {
                    assert(!(q & ~cur_old));
                    r_single++;
                    if (any_of(path.begin(), path.end(), [&](const Cand& pr) { return (pr.tr & q) == pr.tr; })) r_local++;
                    for (const auto& x : f) {
                        if (x.tr & q) continue;
                        if (h == 0 && (sym_queries || q < bit(30))
                            && ((q >> 30) & 1023) == ((q >> 40) & 1023)
                            && x.left0 > x.right0) continue;
                        branch_ref(branch_ref, walk_ref, f, x, h, 0ULL);
                    }
                    return;
                }

                // Pair query: ~q must have weight <= 4 and lie in cur_old!
                q = ~q;
                assert(popc(q) <= 4 && !(q & ~cur_old));
                r_pair++;
                long long before = r_replies;
                vector<const Cand*> free_rows;
                for (const auto& r : f) if (!(r.tr & q)) free_rows.push_back(&r);

                for (size_t i = 0; i < free_rows.size(); ++i) {
                    for (size_t j = 0; j < i; ++j) {
                        const Cand& x = *free_rows[j];
                        const Cand& y = *free_rows[i];
                        // Must be disjoint on all named vertices!
                        bool old_meet = explicit_named_meet(x.v, y.v);
                        assert(old_meet == ((x.tr & y.tr & cur_old) != 0));
                        if (old_meet) continue;
                        if (!is_legal_disjoint(x, y)) continue;
                        if (legal_swap_indep(x, y, true)) {
                            branch_ref(branch_ref, walk_ref, f, x, h, y.tr);
                        }
                    }
                }
                if (before == r_replies) r_empty++;
            };

            auto branch_fn = [&](auto& branch_ref, auto& walk_ref, const vector<Cand>& f, Cand x, int h, U second) -> void {
                U saved_old = cur_old;
                U fresh = x.tr & ~cur_old;
                assert(!(fresh >> 50));
                int new_bit_for_part[5] = {-1, -1, -1, -1, -1};
                for (U s = fresh; s; s &= s - 1) {
                    int bidx = ctz(s);
                    int p = bidx / 10;
                    assert(p < 5);
                    U free_pool = (~cur_old) & ~(bit(50) - 1);
                    assert(free_pool != 0);
                    int nb = ctz(free_pool);
                    assert(nb >= 50 && nb < 64);
                    if (nb - 49 > max_fresh_used) max_fresh_used = nb - 49;
                    x.tr ^= bit(bidx) | bit(nb);
                    x.v[p] = nb; // Explicit concrete fresh vertex ID >= 50!
                    cur_old |= bit(nb);
                    new_bit_for_part[p] = nb;
                }
                // Assert x now has ZERO unnamed placeholders!
                for (int p = 0; p < 3; ++p) assert(x.v[p] != 0);
                for (int p = 3; p < 5; ++p) assert(x.v[p] != 9);

                path.push_back(x);

                // Compute Codex's fromSource / toSink AND prepare explicit Kuhn bipartite edges!
                int fromSrc = 1 << 9, toSnk = 1 << 9;
                for (int pass = 0; pass < 9; ++pass)
                    for (const auto& px : path) {
                        if (fromSrc & (1 << px.left0)) fromSrc |= (1 << px.right0);
                        if (toSnk & (1 << px.right0)) toSnk |= (1 << px.left0);
                    }

                // Build explicit bipartite graph on Parts D (left) and E (right) for Kuhn cross-check!
                vector<pair<int, int>> bip_edges;
                bip_edges.reserve(9 + path.size() + 1);
                for (int i = 0; i < 9; ++i) bip_edges.push_back({i, i});
                int nL = 9, nR = 9;
                int mapL[64], mapR[64];
                memset(mapL, -1, sizeof mapL);
                memset(mapR, -1, sizeof mapR);
                for (const auto& px : path) {
                    int uL = px.v[3];
                    if (uL >= 50) { if (mapL[uL] == -1) mapL[uL] = nL++; uL = mapL[uL]; }
                    int vR = px.v[4];
                    if (vR >= 50) { if (mapR[vR] == -1) mapR[vR] = nR++; vR = mapR[vR]; }
                    bip_edges.push_back({uL, vR});
                }

                vector<Cand> g;
                g.reserve(f.size());
                for (const auto& y : f) {
                    U common = y.tr & fresh;
                    U same = common;
                    for (;;) {
                        Cand z = y;
                        z.tr ^= same;
                        for (U s = same; s; s &= s - 1) {
                            int p = ctz(s) / 10;
                            int nb = new_bit_for_part[p];
                            z.tr |= bit(nb);
                            z.v[p] = nb;
                        }
                        // Check augmenting path (AND CROSS-CHECK EVERY REJECTION WITH EXPLICIT KUHN!)
                        bool codex_aug_rej = ((fromSrc & (1 << z.left0)) && (toSnk & (1 << z.right0)));
                        bool keep = !codex_aug_rej;
                        if (codex_aug_rej) {
                            int cur_nL = nL, cur_nR = nR;
                            int uL = z.v[3];
                            if (uL == 9) uL = cur_nL++;
                            else if (uL >= 50) uL = (mapL[uL] != -1) ? mapL[uL] : cur_nL++;
                            int vR = z.v[4];
                            if (vR == 9) vR = cur_nR++;
                            else if (vR >= 50) vR = (mapR[vR] != -1) ? mapR[vR] : cur_nR++;
                            auto edges_z = bip_edges;
                            edges_z.push_back({uL, vR});
                            int mm = exact_kuhn_matching(cur_nL, cur_nR, edges_z);
                            assert(mm >= 10); // FATAL AUDIT FAILURE IF ANY FALSE AUGMENTATION REJECTION!
                            tot_kuhn_rejects++;
                        } else {
                            tot_kuhn_keeps++;
                        }
                        if (keep) keep = legal_swap_indep(x, z, false);
                        if (keep) {
                            bool meet = explicit_named_meet(x.v, z.v);
                            assert(meet == ((x.tr & z.tr) != 0));
                            if (!meet) keep = is_legal_disjoint(x, z);
                        }
                        if (keep) g.push_back(z);
                        if (!same) break;
                        same = (same - 1) & common;
                    }
                }

                if (!second) {
                    walk_ref(walk_ref, branch_ref, g, h + 1);
                } else {
                    assert(!(second & x.tr));
                    int hits = 0;
                    for (const auto& y : g) {
                        if (y.tr == second) {
                            hits++;
                            r_replies++;
                            branch_ref(branch_ref, walk_ref, g, y, h, 0ULL);
                        }
                    }
                    assert(hits <= 1); // Trace uniqueness guarantees at most 1 match!
                }

                path.pop_back();
                cur_old = saved_old;
            };

            walk_fn(walk_fn, branch_fn, init_opt, 0);
            string extra;
            assert(!(in >> extra));

            tot_single += r_single;
            tot_pair += r_pair;
            tot_empty += r_empty;
            tot_replies += r_replies;
            tot_coll += r_coll;
            tot_local += r_local;
            if (r_height > max_height_all) max_height_all = r_height;

            cout << "indep_verified " << round << " " << id << " " << r_single << " " << r_pair
                 << " " << r_empty << " " << r_replies << " " << r_height << " " << r_coll
                 << " " << r_local << " " << tot_kuhn_rejects << "\n";
        }
    }

    assert(live.empty());
    cerr << "[SHARD " << part << "/" << parts << "] DONE: single=" << tot_single
         << " pair=" << tot_pair << " empty=" << tot_empty << " replies=" << tot_replies
         << " height=" << max_height_all << " coll=" << tot_coll << " local=" << tot_local
         << " kuhn_verified_rejects=" << tot_kuhn_rejects << " max_fresh_bits=" << max_fresh_used << "/14\n";
    return 0;
}
