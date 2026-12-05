// Stage 5 independent cutoff check, based on the previous independent AI review's
// redteam4_layers.cpp (Tomás Correia campaign). Keeps that reverse verifier,
// adding a verified rank cap and largest-image anchors, with direct edge deletion.
// Args: inclusive cutoff, valid rank cap, zero-based shard, shard count.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using Bits = uint64_t;
constexpr Bits one(int x){return Bits(1)<<x;}
int take(Bits& a){int x=std::countr_zero(a);a &= a-1;return x;}
using Wordset=std::vector<Bits>;
int n, full, threshold, cutoff, rank_cap, shard, shards;
Bits universe, atoms;
std::array<Bits,64> subsets{}, supersets{};
std::vector<Bits> reps, orbit_table;
std::vector<std::array<std::array<Bits,256>,8>> conjugacies;
uint64_t labeled=0, marked=0, visited=0, processed=0, tested=0, work=0;

int bound(int count, int low) { return low + std::min(rank_cap, count - low); }

void insert_orbit(Bits d){
    // SplitMix64 finalizer, followed by linear probing. All d contain the atoms.
    auto locate = [](Bits g){
        Bits h=g;
        h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;
        h=(h^(h>>27))*0x94d049bb133111ebULL;
        size_t i=(h^(h>>31))&(orbit_table.size()-1);
        while(orbit_table[i] && orbit_table[i]!=g) i=(i+1)&(orbit_table.size()-1);
        return i;
    };
    ++labeled;
    if(orbit_table[locate(d)]) return;
    reps.push_back(d);
    for(const auto& p:conjugacies){
        Bits g=0; for(int b=0;b<8;++b) g |= p[b][(d>>(b*8))&255];
        size_t i=locate(g);
        if(!orbit_table[i]){orbit_table[i]=g;++marked;}
    }
}
void antichains(Bits d, Bits available){
    // Enumerate nonempty antichains of excluded sets, each selected in increasing code order.
    while(available){
        int x=take(available);
        Bits e=d&~supersets[x];
        insert_orbit(e);
        antichains(e, available&~(subsets[x]|supersets[x]));
    }
}
struct Map {std::array<uint8_t,64> to{}; Bits blocks=0, powers=0; int id=0,rank=0;};
std::vector<Map> transforms;
void init(){
    for(int s=1;s<=full;++s){
        if(std::has_single_bit(unsigned(s))) atoms|=one(s);
        for(int x=s;x;x=(x-1)&s){subsets[s]|=one(x);supersets[x]|=one(s);}
    }
    universe=subsets[full];
    std::vector<int> p(n); std::iota(p.begin(),p.end(),0);
    do {
        auto& tab=conjugacies.emplace_back();
        for(int m=1;m<=full;++m){
            int x=0; for(int i=0;i<n;++i) if(m&(1<<i)) x|=1<<p[i];
            for(int b=1;b<256;++b) if(b&(1<<(m%8))) tab[m/8][b]|=one(x);
        }
    } while(std::next_permutation(p.begin(),p.end()));
    orbit_table.resize(size_t(1)<<(n==6?24:14));
    antichains(universe,universe&~atoms);
    assert(marked==labeled);
    std::cout<<"profiles="<<labeled<<" orbits="<<reps.size()<<std::endl;
    orbit_table.clear();orbit_table.shrink_to_fit();
    int total=1; for(int i=0;i<n;++i) total*=n;
    for(int id=0;id<total;++id){
        int f[6], k=id; bool ident=true;
        for(int i=n-1;i>=0;--i){f[i]=k%n;k/=n;ident &= f[i]==i;}
        if(ident) continue;
        Map m; m.id=id;
        for(int j=0;j<n;++j){
            int b=0; for(int i=0;i<n;++i) if(f[i]==j) b|=1<<i;
            if(b){++m.rank;m.blocks|=one(b);}
        }
        for(int x=1;x<=full;++x){
            int y=0; for(unsigned a=x;a;a&=a-1)y|=1<<f[std::countr_zero(a)];
            m.to[x]=y;
        }
        for(int j=1,x=full;j<=threshold-2;++j){x=m.to[x];m.powers|=one(x);}
        transforms.push_back(m);
    }
}
struct Edge {
    std::vector<std::pair<unsigned,Bits>> mask;
    void append(unsigned i){unsigned w=i/64;if(mask.empty() || mask.back().first!=w) mask.emplace_back(w,0);mask.back().second|=one(i%64);}
    bool met(const Wordset& a)const{for(auto [w,m]:mask) if(a[w]&m)return true;return false;}
    void remove(Wordset& a, const Wordset& low_maps, int& count, int& low) const {
        for (auto [w, mask] : mask) {
            Bits removed = a[w] & mask;
            a[w] ^= removed;
            count -= std::popcount(removed);
            low -= std::popcount(removed & low_maps[w]);
        }
    }
};
struct Box {std::array<int8_t,64> L{},U{};};
struct Root {
    std::vector<const Map*> eligible;
    Edge e[64][64], anchor_support;
    Wordset low_maps;
    Bits incoming[64]{},outgoing[64]{};
    std::vector<int> maximal;
    bool search(const Box& b, const Wordset& pool, int size, int low) {
        if (bound(size, low) < cutoff || !anchor_support.met(pool)) return false;
        for(int x:maximal) {
            bool found=false;
            for(Bits a=outgoing[x]&atoms; a && !found; ) found = e[x][take(a)].met(pool);
            if(!found)return false;
        }
        ++work;
        // Reverse multi-source search: each U[y] is a possible suffix length.
        // If an optimistic suffix conflicts with L[x], its traced path must be broken.
        std::array<Bits,8> queue{};
        std::array<int8_t,64> distance=b.U, succ{};
        for(int x=1;x<=full;++x) if(b.U[x]<threshold) queue[b.U[x]]|=one(x);
        int pivot=0, pval=0;
        for(int j=0;j<threshold && !pivot;++j) {
            while(queue[j] && !pivot){
                int y=take(queue[j]);
                if(distance[y]!=j) continue;
                if(j<b.L[y]){
                    // Along the path, L at the start exceeds the suffix budget.
                    // At the seed U is <= the traced budget, so there is a drop.
                    // Any ambiguous intermediate distance gives an exhaustive split.
                    for(int x=succ[y],v=j;x;x=succ[x]){
                        --v;
                        if(b.L[x]<=v && b.U[x]>v){pivot=x;pval=v;}
                    }
                    assert(pivot);
                    break;
                }
                if(j+1>=threshold)continue;
                for(Bits a=incoming[y];a;){
                    int x=take(a);
                    if(distance[x]>j+1 && e[x][y].met(pool)){
                        distance[x]=j+1;succ[x]=y;queue[j+1]|=one(x);
                    }
                }
            }
        }
        if(!pivot){
            std::cout<<"SURVIVOR size="<<size<<" profile="<<visited<<" nodes="<<work<<" ids";
            for(unsigned i=0;i<eligible.size();++i)if(pool[i/64]&one(i%64))std::cout<<' '<<eligible[i]->id;
            std::cout<<'\n';return true;
        }
        // Recheck ALL affected inequalities; no minimal-source or pivot-only shortcuts.
        // For a low branch only image-end upper bounds change; for a high one only source lower bounds change.
        Box child=b;
        Wordset a=pool; int k=size, l=low;
        for(Bits s=subsets[pivot];s && bound(k,l)>=cutoff;){
            int y=take(s);if(b.U[y]<=pval)continue;
            child.U[y]=pval;
            assert(child.L[y]<=child.U[y]);
            for(Bits x=incoming[y];x && bound(k,l)>=cutoff;){int z=take(x);if(b.L[z]>pval+1)e[z][y].remove(a,low_maps,k,l);}
        }
        if(bound(k,l)>=cutoff && search(child,a,k,l)) return true;
        child=b;a=pool;k=size;l=low;
        for(Bits s=supersets[pivot];s && bound(k,l)>=cutoff;){
            int x=take(s);if(b.L[x]>pval)continue;
            child.L[x]=pval+1;
            assert(child.L[x]<=child.U[x]);
            for(Bits y=outgoing[x];y && bound(k,l)>=cutoff;){int z=take(y);if(b.U[z]<pval)e[x][z].remove(a,low_maps,k,l);}
        }
        return bound(k,l)>=cutoff && search(child,a,k,l);
    }
    bool solve(Bits d, int anchor, const std::vector<const Map*>& root_pool) {
        int rank = std::popcount(unsigned(anchor));
        int low = 0;
        for (const Map* f : root_pool) {
            int im = f->to[full];
            if (f->rank < rank || (f->rank == rank && im > anchor)) continue;
            bool keep = true;
            int y = anchor;
            for (int j = 1; j <= threshold - 3; ++j) {
                y = f->to[y];
                if (d & one(y)) { keep = false; break; }
            }
            if (!keep) continue;
            if (im == anchor) anchor_support.append(eligible.size());
            low += f->rank <= n - 2;
            eligible.push_back(f);
        }
        int k = eligible.size();
        if (bound(k, low) < cutoff || anchor_support.mask.empty()) return false;
        for (Bits a = d & ~atoms; a;) {
            int x = take(a);
            if ((supersets[x] & d) == one(x)) maximal.push_back(x);
        }
        Box b;
        for (int x = 1; x <= full; ++x) {
            if (one(x) & atoms) b.L[x] = b.U[x] = 0;
            else if (one(x) & d) b.L[x] = b.U[x] = 1;
            else { b.L[x] = 2; b.U[x] = threshold; }
            if ((x & anchor) == anchor) b.L[x] = std::max<int>(b.L[x], threshold - 1);
            if (b.L[x] > b.U[x]) return false;
        }
        b.L[full] = threshold;
        low_maps.resize((k + 63) / 64);
        for (int i = 0; i < k; ++i) {
            const Map& f = *eligible[i];
            if (f.rank <= n - 2) low_maps[i / 64] |= one(i % 64);
            for (int x = 1; x <= full; ++x) {
                int y = f.to[x];
                assert(b.L[x] <= b.U[y] + 1);
                if (x != y && !(one(x) & atoms)) {
                    e[x][y].append(i);
                    outgoing[x] |= one(y);
                    incoming[y] |= one(x);
                }
            }
        }
        Wordset a((k + 63) / 64, ~Bits(0));
        if (k % 64) a.back() = one(k % 64) - 1;
        ++tested;
        return search(b, a, k, low);
    }
};

bool solve_profile(Bits d) {
    std::vector<const Map*> root_pool;
    Bits images = 0;
    int low = 0;
    for (const auto& f : transforms) {
        if ((f.blocks & ~d) || (f.powers & d)) continue;
        root_pool.push_back(&f);
        if (f.rank <= n - 2) {
            images |= one(f.to[full]);
            ++low;
        }
    }
    if (!images || bound(root_pool.size(), low) < cutoff) return false;
    auto rename = [](const auto& tab, Bits s) {
        Bits g = 0;
        for (int b = 0; b < 8; ++b) g |= tab[b][(s >> (b * 8)) & 255];
        return g;
    };
    // Mark full minimum-rank-image orbits; take the largest mask in each.
    std::vector<const std::array<std::array<Bits,256>,8>*> stabilizer;
    for (const auto& p : conjugacies)
        if (rename(p, d) == d) stabilizer.push_back(&p);
    while (images) {
        int s = 63 - std::countl_zero(images);
        for (const auto* p : stabilizer) images &= ~rename(*p, one(s));
        if (Root().solve(d, s, root_pool)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    n = 6;
    threshold = 6;
    cutoff = std::atoi(argv[1]);
    rank_cap = std::atoi(argv[2]);
    shard = std::atoi(argv[3]);
    shards = std::atoi(argv[4]);
    if (rank_cap < 3119 || cutoff <= rank_cap || shards < 1 || shard < 0 || shard >= shards) return 2;
    full = (1 << n) - 1;
    std::cout << "n=" << n << " T=" << threshold << " K=" << cutoff << " rank_cap=" << rank_cap
              << " shard=" << shard << '/' << shards << std::endl;
    init();
    for (Bits d : reps) {
        if (visited++ % shards != unsigned(shard)) continue;
        if (++processed % 256 == 0)
            std::cout << "progress processed=" << processed << " anchors=" << tested
                      << " nodes=" << work << std::endl;
        if (solve_profile(d)) return 1;
    }
    std::cout << "EXHAUSTED K=" << cutoff << " rank_cap=" << rank_cap
              << " shard=" << shard << '/' << shards << " profiles=" << labeled
              << " orbits=" << visited << " processed=" << processed
              << " anchors=" << tested << " nodes=" << work << '\n';
}
