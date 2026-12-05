// Independent pair-distance-four audit: exhaust the first-image set of a
// distinguished pair, count with a subset zeta transform, and replay the pool.
// IDs encode f(0) as the most significant digit. See STAGE-6.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
constexpr unsigned n=6, p=15, diagonal=15, size=1U<<p, all=size-1;
using Mask=uint16_t;
struct Letter { std::array<uint8_t,p> image; Mask collapsed; unsigned id; };
std::array<std::array<unsigned,n>,n> index{};
std::array<std::array<unsigned,2>,p> points{};
std::vector<std::array<unsigned,p>> perms;
std::vector<Letter> letters;

Mask bit(unsigned i) { return Mask(1U<<i); }
unsigned take(Mask& m) { unsigned i=std::countr_zero(m); m&=m-1; return i; }

void prepare() {
    unsigned next=0;
    for (unsigned j=0;j<n;++j) {
        index[j][j]=diagonal;
        for (unsigned i=0;i<j;++i) {
            index[i][j]=index[j][i]=next;
            points[next++]={i,j};
        }
    }
    std::array<unsigned,n> perm;
    std::iota(perm.begin(),perm.end(),0);
    do {
        auto& table=perms.emplace_back();
        for (unsigned i=0;i<p;++i) table[i]=index[perm[points[i][0]]][perm[points[i][1]]];
    } while (std::next_permutation(perm.begin(),perm.end()));
    for (unsigned id=0;id<46656;++id) {
        unsigned digits=id;
        std::array<unsigned,n> map;
        bool identity=true;
        for (unsigned i=n;i--;) { map[i]=digits%n; digits/=n; identity &= map[i]==i; }
        if (identity) continue;
        Letter f{{},0,id};
        for (unsigned i=0;i<p;++i) {
            f.image[i]=index[map[points[i][0]]][map[points[i][1]]];
            if (f.image[i]==diagonal) f.collapsed|=bit(i);
        }
        letters.push_back(f);
    }
}

std::array<int,p> pair_distances(const std::vector<const Letter*>& pool) {
    std::array<Mask,p> predecessors{};
    Mask frontier=0, reached=0;
    for (const auto* f:pool) {
        frontier |= f->collapsed;
        for (unsigned x=0;x<p;++x) if (f->image[x]!=diagonal) predecessors[f->image[x]] |= bit(x);
    }
    std::array<int,p> d;
    d.fill(-1);
    for (int step=1;frontier;++step) {
        reached |= frontier;
        Mask next=0;
        while (frontier) { const unsigned x=take(frontier); d[x]=step; next |= predecessors[x]; }
        frontier=next & ~reached;
    }
    return d;
}
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    prepare();
    std::array<bool,size> seen{};
    unsigned graphs=0, anchors=0, relevant=0, large_pools=0;
    unsigned best_sync=0, best_nonsync=0;
    // All candidate pools smaller than this lower target are skipped. The
    // check at exit requires that both objectives have attained the target.
    constexpr unsigned target=2000;
    for (Mask d=0; d<=all; ++d) {
        if (seen[d]) continue;
        ++graphs;
        std::vector<const std::array<unsigned,p>*> stabilizer;
        for (const auto& perm:perms) {
            Mask image=0;
            for (Mask bits=d;bits;) image |= bit(perm[take(bits)]);
            seen[image]=true;
            if (image==d) stabilizer.push_back(&perm);
        }
        const Mask complement=all & ~d;
        std::vector<const Letter*> kernel_allowed;
        for (const Letter& f:letters) if (!(f.collapsed & complement)) kernel_allowed.push_back(&f);
        for (Mask choices=complement;choices;) {
            const unsigned anchor=take(choices);
            for (const auto* perm:stabilizer) choices &= ~bit((*perm)[anchor]);
            ++anchors;
            if (kernel_allowed.size()<target) continue;
            struct Type { const Letter* f; Mask output, bad; };
            std::vector<Type> types;
            Mask possible=0;
            for (const Letter* f:kernel_allowed) {
                const Mask image=bit(f->image[anchor]);
                if (!(image & complement)) continue;
                const Mask forbidden=d|bit(diagonal);
                if (bit(f->image[f->image[anchor]]) & forbidden) continue;
                Mask bad=0;
                for (Mask a=complement;a;) {
                    const unsigned x=take(a);
                    if (bit(f->image[x]) & forbidden) bad|=bit(x);
                }
                types.push_back({f,image,bad});
                possible |= image;
            }
            if (types.size()<target) continue;
            ++relevant;
            // Every first image really used belongs to possible. Compress its
            // bits, then count possible outputs y with a bad set disjoint from X.
            std::vector<unsigned> positions;
            for (Mask a=possible;a;) positions.push_back(take(a));
            const unsigned count=1U<<positions.size(), universe=count-1;
            std::vector<Mask> expanded(count);
            for (unsigned x=1;x<count;++x) expanded[x]=expanded[x&(x-1)]|bit(positions[std::countr_zero(x)]);
            std::array<unsigned,size> compressed{};
            for (unsigned x=0;x<count;++x) compressed[expanded[x]]=x;
            std::vector<std::vector<unsigned>> frequencies(positions.size(),std::vector<unsigned>(count));
            for (const auto& t:types) {
                ++frequencies[std::countr_zero(compressed[t.output])][compressed[t.bad & possible]];
            }
            for (auto& f:frequencies) {
                for (unsigned s=1;s<count;s<<=1)
                    for (unsigned x=0;x<count;++x)
                        if (x&s) f[x]+=f[x^s];
            }
            for (unsigned x=1;x<count;++x) {
                unsigned cardinality=0;
                for (unsigned a=x;a;a&=a-1) cardinality+=frequencies[std::countr_zero(a)][universe^x];
                if (cardinality<target || (cardinality<best_sync && cardinality<best_nonsync)) continue;
                ++large_pools;
                std::vector<const Letter*> pool;
                for (const auto& t:types) {
                    if ((t.output & expanded[x]) && !(t.bad & expanded[x])) pool.push_back(t.f);
                }
                assert(pool.size()==cardinality);
                const auto distances=pair_distances(pool);
                assert(distances[anchor]==-1 || distances[anchor]>=4);
                const bool sync=std::none_of(distances.begin(),distances.end(),[](int v){return v<0;});
                unsigned& best=sync?best_sync:best_nonsync;
                // A nonsynchronizing pool might contain a synchronizing subpool
                // only if all its pairs already merge, so no sync optimum is lost.
                if (cardinality<=best) continue;
                best=cardinality;
                std::cout << "best=" << best << " sync=" << sync << " anchor_pair=" << points[anchor][0]
                          << ',' << points[anchor][1] << " anchor_distance=" << distances[anchor] << '\n';
                std::ofstream out(std::string(argv[1])+(sync?"-sync.ids":"-all.ids"));
                for (const auto* f:pool) out << f->id << '\n';
                if (!(out << std::flush)) return 2;
            }
        }
    }
    assert(std::all_of(seen.begin(),seen.end(),[](bool v){return v;}));
    assert(best_sync>=target && best_nonsync>=target);
    std::cout << "EXHAUSTED graphs=" << graphs << " anchors=" << anchors << " relevant=" << relevant
              << " replayed=" << large_pools << " best_sync=" << best_sync << " best_nonsync=" << best_nonsync << '\n';
}
