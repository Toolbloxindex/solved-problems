// Stage 6 cutoff search. Derived from redteam5_unrestricted.cpp (Tomás Correia
// campaign). Uses distance intervals, pair-graph roots and image constraints.
// Arguments: cutoff, rank-five/six cap, shard, shard count, first and last
// profile (inclusive), node limit (0 for unlimited), strong branching (0/1),
// global pair bound (0/3), pair roots (0/1), minimum-rank filter (0/3/4),
// separate permutations (0/1), local bounds (0/1), image collections (0/1),
// per-graph shared edge supports (0/1), construct pools with split masks (0/1).
// Profile and shard indices start at one and zero respectively. IDs are big-endian.
// Exit 0: exhausted; 1: a saturated survivor; 2: invalid arguments; 3: node cap.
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
bool separate_permutations = false;
Bits universe, atoms;
std::array<Bits,64> subsets{}, supersets{};
std::vector<Bits> reps, orbit_table;
std::vector<std::array<std::array<Bits,256>,8>> conjugacies;
uint64_t labeled=0, marked=0, visited=0, processed=0, tested=0, work=0;
uint64_t node_limit=0;
unsigned first_profile=1, last_profile=16142;
int split_rule=1, pair_bound=0, rank_filter=0;
bool pair_roots=false;
bool local_bounds=false;
bool split_images=false;
bool shared_edges=false, mask_pools=false;
Bits pair_masks, triple_masks;

int bound(int count, int uncapped) { return uncapped + std::min(rank_cap, count - uncapped); }
bool uncapped_rank(int rank) {
    return rank <= n - 2 || (separate_permutations && rank == n);
}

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
        if(std::popcount(unsigned(s))==2) pair_masks|=one(s);
        if(std::popcount(unsigned(s))==3) triple_masks|=one(s);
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
    if (pair_roots) {
        for (Bits graph=pair_masks;; graph=(graph-1)&pair_masks) {
            insert_orbit(atoms|graph);
            if (!graph) break;
        }
    } else antichains(universe,universe&~atoms);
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
    Edge e[64][64];
    std::vector<Edge> image_support;
    Bits active_shared_images=0;
    bool supports_images(const Wordset& pool) const {
        for (Bits a=active_shared_images;a;)
            if (!image_groups[take(a)].met(pool)) return false;
        return std::all_of(image_support.begin(),image_support.end(),
                           [&](const Edge& support) { return support.met(pool); });
    }
    Wordset low_maps;
    Bits incoming[64]{},outgoing[64]{};
    std::vector<int> maximal;
    bool search(const Box& b, const Wordset& pool, int size, int low) {
        if (bound(size, low) < cutoff || !supports_images(pool)) return false;
        for(int x:maximal) {
            bool found=false;
            for(Bits a=outgoing[x]&atoms; a && !found; ) found = e[x][take(a)].met(pool);
            if(!found)return false;
        }
        ++work;
        if (node_limit && work > node_limit) {
            std::cout << "CAPPED profile=" << visited << " processed=" << processed
                      << " anchors=" << tested << " nodes=" << work - 1 << '\n';
            std::exit(3);
        }
        // Reverse multi-source search: each U[y] is a possible suffix length.
        // If an optimistic suffix conflicts with L[x], its traced path must be broken.
        std::array<Bits,8> queue{};
        std::array<int8_t,64> distance=b.U, succ{};
        for(int x=1;x<=full;++x) if(b.U[x]<threshold) queue[b.U[x]]|=one(x);
        std::vector<std::pair<int,int>> pivots;
        pivots.reserve(threshold);
        for(int j=0;j<threshold && pivots.empty();++j) {
            while(queue[j] && pivots.empty()){
                int y=take(queue[j]);
                if(distance[y]!=j) continue;
                if(j<b.L[y]){
                    // Along the path, L at the start exceeds the suffix budget.
                    // At the seed U is <= the traced budget, so there is a drop.
                    // Any ambiguous intermediate distance gives an exhaustive split.
                    for(int x=succ[y],v=j;x;x=succ[x]){
                        --v;
                        if(b.L[x]<=v && b.U[x]>v){pivots.emplace_back(x,v);}
                    }
                    assert(!pivots.empty());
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
        if(pivots.empty()){
            std::cout<<"SURVIVOR size="<<size<<" profile="<<visited<<" nodes="<<work<<" ids";
            for(unsigned i=0;i<eligible.size();++i)if(pool[i/64]&one(i%64))std::cout<<' '<<eligible[i]->id;
            std::cout<<'\n';return true;
        }
        struct Child { Box box; Wordset pool; int size, low; };
        auto child = [&](int pivot, int pval, bool fast) {
            Child c{b, pool, size, low};
            // Subsets inherit an upper bound and supersets inherit a lower bound.
            if (fast) {
                for (Bits s=subsets[pivot];s && bound(c.size,c.low)>=cutoff;) {
                    int y=take(s); if(b.U[y]<=pval) continue;
                    c.box.U[y]=pval;
                    assert(c.box.L[y]<=c.box.U[y]);
                    for(Bits x=incoming[y];x && bound(c.size,c.low)>=cutoff;) {
                        int z=take(x);
                        if(b.L[z]>pval+1) e[z][y].remove(c.pool,low_maps,c.size,c.low);
                    }
                }
            } else {
                for(Bits s=supersets[pivot];s && bound(c.size,c.low)>=cutoff;) {
                    int x=take(s); if(b.L[x]>pval) continue;
                    c.box.L[x]=pval+1;
                    assert(c.box.L[x]<=c.box.U[x]);
                    for(Bits y=outgoing[x];y && bound(c.size,c.low)>=cutoff;) {
                        int z=take(y);
                        if(b.U[z]<pval) e[x][z].remove(c.pool,low_maps,c.size,c.low);
                    }
                }
            }
            if (bound(c.size,c.low)>=cutoff) {
                if (!supports_images(c.pool)) c.size=c.low=0;
                else for (int x:maximal) {
                    bool found=false;
                    for(Bits a=outgoing[x]&atoms; a && !found;) found=e[x][take(a)].met(c.pool);
                    if (!found) { c.size=c.low=0; break; }
                }
            }
            return c;
        };
        auto capacity=[](const Child& c) { return bound(c.size,c.low); };
        Child best_fast{}, best_slow{};
        std::pair<int,int> best{size+1,size+1};
        if (!split_rule) pivots.erase(pivots.begin(),pivots.end()-1);
        for (auto [pivot,pval]:pivots) {
            Child fast=child(pivot,pval,true), slow=child(pivot,pval,false);
            int a=capacity(fast), d=capacity(slow);
            if (a<cutoff && d<cutoff) return false;
            const std::pair<int,int> score{std::max(a,d),std::min(a,d)};
            if (score<best) { best=score; best_fast=std::move(fast); best_slow=std::move(slow); }
        }
        assert(best.first<=size);
        auto visit=[&](const Child& c) {
            return capacity(c)>=cutoff && search(c.box,c.pool,c.size,c.low);
        };
        return visit(best_fast) || visit(best_slow);
    }
    std::array<Edge,64> image_groups;
    void prepare_shared(Bits d, const std::vector<const Map*>& maps) {
        eligible=maps;
        low_maps.resize((maps.size()+63)/64);
        for (Bits a=d&~atoms; a;) {
            int x=take(a);
            if ((supersets[x]&d)==one(x)) maximal.push_back(x);
        }
        for (unsigned i=0;i<maps.size();++i) {
            const Map& f=*maps[i];
            if (uncapped_rank(f.rank)) low_maps[i/64]|=one(i%64);
            if (f.rank==4) image_groups[f.to[full]].append(i);
            for (int x=1;x<=full;++x) {
                int y=f.to[x];
                if (x==y || (atoms&one(x))) continue;
                e[x][y].append(i);
                outgoing[x]|=one(y);
                incoming[y]|=one(x);
            }
        }
    }
    bool solve_shared(Bits d, Bits images, const std::array<int,64>& root_upper,
                      const Wordset& pool, int size, int uncapped) {
        if (bound(size,uncapped)<cutoff) return false;
        Box b;
        for (int x=1;x<=full;++x) {
            if (atoms&one(x)) b.L[x]=0;
            else if (d&one(x)) b.L[x]=1;
            else b.L[x]=(subsets[x]&pair_masks&~d) ? 2 : 1;
            if (subsets[x]&images) b.L[x]=threshold-1;
            b.U[x]=root_upper[x];
        }
        b.L[full]=threshold;
        for (int x=1;x<=full;++x) if (b.L[x]>b.U[x]) return false;
        active_shared_images=images;
        ++tested;
        return search(b,pool,size,uncapped);
    }

    bool solve(Bits d, int anchor, const std::vector<const Map*>& root_pool,
               const std::array<int,64>& root_upper, Bits images) {
        int rank = images ? 4 : std::popcount(unsigned(anchor));
        std::array<int,64> image_index{};
        image_index.fill(-1);
        if (images) {
            for (Bits a=images;a;) {
                int x=take(a);
                image_index[x]=image_support.size();
                image_support.emplace_back();
            }
        } else {
            image_index[anchor]=0;
            image_support.emplace_back();
        }
        int low = 0;
        Box b;
        for (int x = 1; x <= full; ++x) {
            if (one(x) & atoms) b.L[x] = b.U[x] = 0;
            else if (one(x) & d) b.L[x] = b.U[x] = 1;
            else {
                b.L[x] = !pair_roots || (subsets[x] & pair_masks & ~d) ? 2 : 1;
                b.U[x] = threshold;
                if (pair_bound && (one(x) & pair_masks)) b.U[x] = pair_bound;
                if (pair_bound && (one(x) & triple_masks) && (subsets[x] & d & pair_masks))
                    b.U[x] = pair_bound + 1;
            }
            if (local_bounds) b.U[x]=std::min<int>(b.U[x],root_upper[x]);
            if (images ? (subsets[x]&images)!=0 : (x & anchor)==anchor)
                b.L[x] = std::max<int>(b.L[x], threshold - 1);
            if (b.L[x] > b.U[x]) return false;
        }
        b.L[full] = threshold;
        if (b.L[full]>b.U[full]) return false;
        for (const Map* f : root_pool) {
            int im = f->to[full];
            if (f->rank < rank || (f->rank == rank && (images ? image_index[im]<0 : im>anchor))) continue;
            bool keep = true;
            if (!images) {
                int y = anchor;
                for (int j = 1; j <= threshold - 3; ++j) {
                    y = f->to[y];
                    if (d & one(y)) { keep = false; break; }
                }
            }
            if (!keep) continue;
            for (int x = 1; x <= full; ++x) {
                if (b.L[x] > b.U[f->to[x]] + 1) { keep=false; break; }
            }
            if (!keep) continue;
            if (image_index[im]>=0) image_support[image_index[im]].append(eligible.size());
            low += uncapped_rank(f->rank);
            eligible.push_back(f);
        }
        int k = eligible.size();
        if (bound(k, low) < cutoff ||
            std::any_of(image_support.begin(),image_support.end(),[](const Edge& e){return e.mask.empty();}))
            return false;
        for (Bits a = d & ~atoms; a;) {
            int x = take(a);
            if ((supersets[x] & d) == one(x)) maximal.push_back(x);
        }
        low_maps.resize((k + 63) / 64);
        for (int i = 0; i < k; ++i) {
            const Map& f = *eligible[i];
            if (uncapped_rank(f.rank)) low_maps[i / 64] |= one(i % 64);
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
        if (!pair_roots && (f.blocks & ~d)) continue;
        if (pair_roots) {
            bool keep = true;
            for (Bits fibers=f.blocks;fibers;) {
                const int fiber=take(fibers);
                if (subsets[fiber] & pair_masks & ~d) { keep=false; break; }
            }
            if (!keep) continue;
        }
        if (f.powers & d) continue;
        root_pool.push_back(&f);
        low += uncapped_rank(f.rank);
        if (f.rank <= n - 2) {
            if (!rank_filter || f.rank==rank_filter) images |= one(f.to[full]);
        }
    }
    if (pair_bound) {
        images &= ~pair_masks;
        for (Bits a=triple_masks; a;) {
            const int s=take(a);
            if (subsets[s] & d & pair_masks) images &= ~one(s);
        }
    }
    if (!images || bound(root_pool.size(), low) < cutoff) return false;
    std::array<int,64> root_upper{};
    if (local_bounds) {
        root_upper.fill(threshold);
        for (Bits a=atoms; a;) root_upper[take(a)]=0;
        for (Bits a=pair_masks; a;) {
            int x=take(a);
            if (d & one(x)) { root_upper[x]=1; continue; }
            int eligible=0, uncapped=0;
            for (const Map* f : root_pool) if (!(d & one(f->to[x]))) {
                ++eligible;
                uncapped+=uncapped_rank(f->rank);
            }
            root_upper[x]=bound(eligible,uncapped)<cutoff ? 2 : 3;
        }
        for (int r=3;r<=n;++r) {
            // Merge the easiest pair first, then use an upper bound uniform
            // over the possible images of size at most r-1.
            int suffix=0;
            for (int x=1;x<=full;++x)
                if (std::popcount(unsigned(x))<r) suffix=std::max(suffix,root_upper[x]);
            for (int x=1;x<=full;++x) if (std::popcount(unsigned(x))==r) {
                if (d & one(x)) { root_upper[x]=1; continue; }
                int first=threshold;
                for (Bits a=subsets[x]&pair_masks; a;) first=std::min(first,root_upper[take(a)]);
                root_upper[x]=std::min(threshold,first+suffix);
            }
        }
        // If too few still-eligible letters can take x to a sufficiently slow
        // image, x's current upper endpoint can be lowered. Every update uses
        // established upper endpoints and does not rely on exact distances.
        for (int x=1;x<=full;++x) {
            while (root_upper[x]>1) {
                int eligible=0, uncapped=0;
                for (const Map* f:root_pool) if (root_upper[f->to[x]]>=root_upper[x]-1) {
                    ++eligible;
                    uncapped+=uncapped_rank(f->rank);
                }
                if (bound(eligible,uncapped)>=cutoff) break;
                --root_upper[x];
            }
        }
        // Restore inclusion-monotonicity even if a bound was found on a larger set.
        for (int x=full;x>=1;--x)
            for (Bits a=subsets[x]&~one(x);a;) {
                int y=take(a);
                root_upper[y]=std::min(root_upper[y],root_upper[x]);
            }
        if (root_upper[full]<threshold) return false;
        for (Bits a=images;a;) {
            int x=take(a);
            if (root_upper[x]<threshold-1) images&=~one(x);
        }
        if (!images) return false;
    }
    auto rename = [](const auto& tab, Bits s) {
        Bits g = 0;
        for (int b = 0; b < 8; ++b) g |= tab[b][(s >> (b * 8)) & 255];
        return g;
    };
    // Mark full minimum-rank-image orbits; take the largest mask in each.
    std::vector<const std::array<std::array<Bits,256>,8>*> stabilizer;
    for (const auto& p : conjugacies)
        if (rename(p, d) == d) stabilizer.push_back(&p);
    if (split_images) {
        std::vector<int> positions;
        for (Bits a=images;a;) positions.push_back(take(a));
        const unsigned dim=positions.size(), count=1U<<dim, universe=count-1;
        std::array<int,64> index{};
        index.fill(-1);
        for (unsigned i=0;i<dim;++i) index[positions[i]]=i;
        std::vector<Bits> expanded(count);
        for (unsigned i=1;i<count;++i) expanded[i]=expanded[i&(i-1)]|one(positions[std::countr_zero(i)]);
        struct Record { const Map* f; unsigned forbidden; int group; };
        std::vector<Record> classified;
        std::vector<std::vector<unsigned>> frequency(dim+2,std::vector<unsigned>(count));
        auto avoids_short_power = [&](const Map* f,int x,int budget) {
            for (int i=1;i<budget;++i) {
                x=f->to[x];
                if (i+root_upper[x]<budget) return false;
            }
            return true;
        };
        for (const Map* f : root_pool) {
            if (f->rank<4 || !avoids_short_power(f,full,threshold)) continue;
            int group=f->rank==4 ? index[f->to[full]] : (f->rank==5 ? dim : dim+1);
            if (group<0) continue;
            unsigned forbidden=0;
            for (unsigned i=0;i<dim;++i)
                if (!avoids_short_power(f,positions[i],threshold-1)) forbidden|=1U<<i;
            if (group<int(dim) && (forbidden & (1U<<group))) continue;
            ++frequency[group][forbidden];
            classified.push_back({f,forbidden,group});
        }
        Root shared;
        if (shared_edges) {
            std::vector<const Map*> maps;
            for (const auto& entry:classified) maps.push_back(entry.f);
            shared.prepare_shared(d,maps);
        }
        struct HalfMasks { std::vector<Wordset> allowed, disallowed; };
        const int half=dim/2;
        const unsigned half_mask=(1U<<half)-1;
        Wordset always_allowed;
        HalfMasks by_low, by_high;
        if (mask_pools) {
            const size_t words=(classified.size()+63)/64;
            always_allowed.resize(words);
            std::vector<Wordset> allowed(dim,Wordset(words)), disallowed(dim,Wordset(words));
            for (unsigned i=0;i<classified.size();++i) {
                const auto& entry=classified[i];
                const Bits flag=one(i%64);
                if (entry.group>=int(dim)) always_allowed[i/64]|=flag;
                else allowed[entry.group][i/64]|=flag;
                for (unsigned a=entry.forbidden;a;a&=a-1)
                    disallowed[std::countr_zero(a)][i/64]|=flag;
            }
            auto unions=[&](int start,int width) {
                const unsigned subsets=1U<<width;
                HalfMasks masks{std::vector<Wordset>(subsets,Wordset(words)),
                                std::vector<Wordset>(subsets,Wordset(words))};
                for (unsigned x=1;x<subsets;++x) {
                    const unsigned previous=x&(x-1), bit=start+std::countr_zero(x);
                    for (size_t w=0;w<words;++w) {
                        masks.allowed[x][w]=masks.allowed[previous][w]|allowed[bit][w];
                        masks.disallowed[x][w]=masks.disallowed[previous][w]|disallowed[bit][w];
                    }
                }
                return masks;
            };
            by_low=unions(0,half);
            by_high=unions(half,dim-half);
        }
        for (auto& f:frequency) for (unsigned bit=1;bit<count;bit<<=1)
            for (unsigned x=0;x<count;++x) if (x&bit) f[x]+=f[x^bit];
        for (unsigned x=1;x<count;++x) {
            const unsigned complement=universe^x;
            int capacity=frequency[dim+1][complement]+std::min<unsigned>(rank_cap,frequency[dim][complement]);
            bool supported=true;
            for (unsigned a=x;a;a&=a-1) {
                int i=std::countr_zero(a);
                if (!frequency[i][complement]) { supported=false; break; }
                capacity+=frequency[i][complement];
            }
            if (!supported || capacity<cutoff) continue;
            const Bits collection=expanded[x];
            bool representative=true;
            for (const auto* p:stabilizer) if (rename(*p,collection)>collection) { representative=false; break; }
            if (!representative) continue;
            if (mask_pools) {
                const unsigned a=x&half_mask, b=x>>half;
                const auto& al=by_low.allowed[a];
                const auto& ah=by_high.allowed[b];
                const auto& dl=by_low.disallowed[a];
                const auto& dh=by_high.disallowed[b];
                Wordset pool(always_allowed.size());
                for (size_t w=0;w<pool.size();++w)
                    pool[w]=(always_allowed[w]|al[w]|ah[w]) & ~(dl[w]|dh[w]);
                const int rank_five=frequency[dim][complement];
                const int uncapped=capacity-std::min(rank_cap,rank_five);
                if (shared.solve_shared(d,collection,root_upper,pool,uncapped+rank_five,uncapped)) return true;
                continue;
            }
            if (shared_edges) {
                Wordset pool((classified.size()+63)/64);
                int size=0, uncapped=0;
                for (unsigned i=0;i<classified.size();++i) {
                    const auto& entry=classified[i];
                    if ((entry.forbidden&x)==0 && (entry.group>=int(dim) || (x&(1U<<entry.group)))) {
                        pool[i/64]|=one(i%64);
                        ++size;
                        uncapped+=uncapped_rank(entry.f->rank);
                    }
                }
                if (shared.solve_shared(d,collection,root_upper,pool,size,uncapped)) return true;
                continue;
            }
            std::vector<const Map*> pool;
            for (const auto& entry:classified) {
                if ((entry.forbidden&x)==0 && (entry.group>=int(dim) || (x&(1U<<entry.group))))
                    pool.push_back(entry.f);
            }
            if (Root().solve(d,0,pool,root_upper,collection)) return true;
        }
        return false;
    }
    while (images) {
        int s = 63 - std::countl_zero(images);
        for (const auto* p : stabilizer) images &= ~rename(*p, one(s));
        if (Root().solve(d, s, root_pool, root_upper, 0)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 17) return 2;
    n = 6;
    threshold = 6;
    cutoff = std::atoi(argv[1]);
    rank_cap = std::atoi(argv[2]);
    shard = std::atoi(argv[3]);
    shards = std::atoi(argv[4]);
    first_profile=std::stoul(argv[5]);
    last_profile=std::stoul(argv[6]);
    node_limit=std::stoull(argv[7]);
    split_rule=std::stoi(argv[8]);
    if (!first_profile || last_profile<first_profile || last_profile>16142 || split_rule<0 || split_rule>1) return 2;
    pair_bound=std::stoi(argv[9]);
    pair_roots=std::stoi(argv[10]);
    rank_filter=std::stoi(argv[11]);
    if (pair_bound && (pair_bound!=3 || cutoff<3130)) return 2;
    if (pair_roots && (!pair_bound || last_profile>156)) return 2;
    if (rank_filter && rank_filter!=3 && rank_filter!=4) return 2;
    separate_permutations=std::stoi(argv[12]);
    local_bounds=std::stoi(argv[13]);
    split_images=std::stoi(argv[14]);
    shared_edges=std::stoi(argv[15]);
    mask_pools=std::stoi(argv[16]);
    if (mask_pools && !shared_edges) return 2;
    if (shared_edges && !(split_images && pair_roots)) return 2;
    if (split_images && (!local_bounds || !separate_permutations || rank_filter!=4)) return 2;
    if (local_bounds && !pair_bound) return 2;
    if (separate_permutations) rank_cap -= 719;
    if (rank_cap < (separate_permutations ? 2400 : 3119) || cutoff <= rank_cap + (separate_permutations ? 719 : 0) || shards < 1 || shard < 0 || shard >= shards) return 2;
    full = (1 << n) - 1;
    std::cout << "n=" << n << " T=" << threshold << " K=" << cutoff << " rank_cap=" << rank_cap
              << " shard=" << shard << '/' << shards << " first=" << first_profile << " last=" << last_profile
              << " split=" << split_rule << " pair_bound=" << pair_bound << " pair_roots=" << pair_roots << " rank=" << rank_filter << " separate_permutations=" << separate_permutations << " local=" << local_bounds << " image_collections=" << split_images << " shared_edges=" << shared_edges << " mask_pools=" << mask_pools << std::endl;
    init();
    for (Bits d : reps) {
        ++visited;
        if (visited<first_profile || visited>last_profile || (visited-1)%shards!=unsigned(shard)) continue;
        if (++processed % (pair_roots ? 8 : 256) == 0)
            std::cout << "progress processed=" << processed << " anchors=" << tested
                      << " nodes=" << work << std::endl;
        if (solve_profile(d)) return 1;
    }
    std::cout << "EXHAUSTED K=" << cutoff << " rank_cap=" << rank_cap
              << " shard=" << shard << '/' << shards << " profiles=" << labeled
              << " orbits=" << visited << " processed=" << processed
              << " anchors=" << tested << " nodes=" << work << '\n';
}
