// A second upper-bound enumeration. Enumerates maximal antichains of
// one-letter collapse families; branches on the first missing *downward*
// support of a forbidden short path. No distance intervals.
// Args: n threshold cutoff shard shard_count node_limit [mode [best-output]].
// Modes: 0 any avoiding alphabet (default), 1 synchronizing, 2 exact threshold.
// best-output enables maximization. A survivor (possibly
// nonsynchronizing) returns 1, an exhausted shard 0, a capped shard 3.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <numeric>
#include <unordered_set>
#include <utility>
#include <vector>

using W=std::uint64_t;
using Mask=std::vector<W>;
using Sparse=std::vector<std::pair<int,W>>;
constexpr int N=64;
W bit(int s){return W{1}<<s;}
int take(W& a){const int s=std::countr_zero(a);a&=a-1;return s;}
int n,full,T,K,initial_K,shard,shards,mode,best;
std::string best_output;
std::uint64_t limit,nodes,labeled,roots,tested,large;
bool capped;
W single,down[N],above[N];
std::unordered_set<W> marked;
std::vector<std::array<int,N>> rename_sets;
struct Letter {int id;std::array<std::uint8_t,N> image;W fibers{},powers{};};
std::vector<Letter> maps;

bool any(const Mask& a,const Sparse& s){for(const auto& [i,m]:s)if(a[i]&m)return true;return false;}
int count(const Mask& a,const Sparse& s){int r=0;for(const auto& [i,m]:s)r+=std::popcount(a[i]&m);return r;}
void append(Sparse& a,int i){
    if(a.empty()||a.back().first!=i/64)a.emplace_back(i/64,0);
    a.back().second|=bit(i%64);
}

std::array<std::array<Sparse,N>,N> edge,ext;
std::array<W,N> adj{};
std::array<Sparse,N> collapsed;
Sparse join(int s,W targets){
    Mask buf((maps.size()+63)/64,0);
    for(W b=targets&adj[s];b;){int y=take(b);for(const auto& [i,w]:edge[s][y])buf[i]|=w;}
    Sparse m;
    for(int i=0;i<int(buf.size());++i)if(buf[i])m.emplace_back(i,buf[i]);
    return m;
}
const Sparse& sub_edge(int s,int t){
    auto& m=ext[s][t];
    if(m.empty())m=join(s,down[t]);
    assert(!m.empty());return m;
}
struct Check{
    W D;
    std::array<Sparse,N> collapse;
    W generated=0;
    Check(W d):D(d){}
    const Sparse& finish(int s){
        if(!(generated&bit(s))){collapse[s]=join(s,D);generated|=bit(s);}
        return collapse[s];
    }
    bool search(const Mask& a,int k,std::vector<const Sparse*>& needed){
        if(k<K||capped)return false;
        for(const Sparse* s:needed)if(!any(a,*s))return false;
        if(limit&&nodes==limit){capped=true;return false;}
        ++nodes;
        int p[N]{}; W seen=bit(full),front=seen;
        int u=0;
        for(int i=0;i<=T-3 && front && !u;++i){
            for(W b=front;b;){int s=take(b);if(any(a,finish(s))){u=s;break;}}
            if(i==T-3||u)break;
            W next=0;
            for(W b=front;b;){
                const int s=take(b);
                for(W c=adj[s]&~(seen|D);c;){int t=take(c);if(any(a,edge[s][t])){p[t]=s;seen|=bit(t);next|=bit(t);}}
            }
            front=next;
        }
        if(!u){
            int length=-1;
            if(mode!=0||!best_output.empty()){
                W live=bit(full),used=live;
                for(int i=1;live && (mode!=2 || i<=T);++i){
                    W next=0;
                    for(W b=live;b;){
                        int s=take(b);
                        for(W c=adj[s]&~used;c;){int t=take(c);if(any(a,edge[s][t])){used|=bit(t);next|=bit(t);}}
                    }
                    if(next&single){length=i;break;}
                    live=next;
                }
            }
            if((mode==1&&length<0)||(mode==2&&length!=T))return false;
            std::cout<<"survivor D="<<D<<" k="<<k<<" length="<<length<<" nodes="<<nodes<<'\n';
            if(best_output.empty()){
                std::cout<<"ids";
                for(int i=0;i<int(maps.size());++i)if(a[i/64]&bit(i%64))std::cout<<' '<<maps[i].id;
                std::cout<<'\n';return true;
            }
            std::ofstream out(best_output);
            for(int i=0;i<int(maps.size());++i)if(a[i/64]&bit(i%64))out<<maps[i].id<<'\n';
            if(!(out<<std::flush))std::exit(2);
            best=k;K=k+1;return false;
        }
        std::vector<std::pair<int,const Sparse*>> cut{{count(a,collapse[u]),&collapse[u]}};
        while(p[u]){const auto& b=sub_edge(p[u],u);cut.emplace_back(count(a,b),&b);u=p[u];}
        // Each earlier support must be present; branch on the first absent.
        std::stable_sort(cut.begin(),cut.end(),[](const auto& x,const auto& y){return x.first>y.first;});
        const auto old=needed.size();
        for(const auto& [removed,s]:cut){
            if(std::find(needed.begin(),needed.end(),s)!=needed.end())continue;
            if(k-removed>=K){
                Mask b=a;
                for(const auto& [i,m]:*s)b[i]&=~m;
                if(search(b,k-removed,needed)){needed.resize(old);return true;}
            }
            needed.push_back(s);
        }
        needed.resize(old);return false;
    }
    bool run(){
        Mask a((maps.size()+63)/64,0);
        int k=0;
        for(int i=0;i<int(maps.size());++i){
            if((maps[i].fibers&~D)||(maps[i].powers&D))continue;
            a[i/64]|=bit(i%64);++k;
        }
        if(k<K)return false;
        std::vector<const Sparse*> need;
        for(W b=D&~single;b;){
            int s=take(b);
            if(D&(above[s]&~bit(s)))continue;
            if(!any(a,collapsed[s]))return false;
            need.push_back(&collapsed[s]);
        }
        ++large;
        return search(a,k,need);
    }
};

bool antichains(W remain,W d){
    if(capped)return false;
    ++labeled;
    if(!marked.contains(d)){
        const auto root=roots++;
        for(const auto& r:rename_sets){W e=0;for(W a=d;a;)e|=bit(r[take(a)]);marked.insert(e);}
        if(root%shards==unsigned(shard)){
            ++tested;if(tested%512==0)std::cerr<<"start orbit "<<root<<" tested "<<tested<<" nodes "<<nodes<<'\n';
            if(Check(d).run())return true;
        }
    }
    while(remain){int s=take(remain);if(antichains(remain&~(down[s]|above[s]),d|down[s]))return true;}
    return false;
}
int main(int argc,char** argv){
    if(argc<7||argc>9)return 2;
    n=std::atoi(argv[1]);T=std::atoi(argv[2]);K=std::atoi(argv[3]);shard=std::atoi(argv[4]);shards=std::atoi(argv[5]);limit=std::strtoull(argv[6],nullptr,10);
    if(argc>=8)mode=std::atoi(argv[7]);
    if(argc==9)best_output=argv[8];
    initial_K=K;
    if(n<3||n>6||T<3||T>25||K<1||shard<0||shard>=shards||mode<0||mode>2)return 2;
    full=(1<<n)-1;
    for(int s=1;s<=full;++s){
        if(std::has_single_bit(unsigned(s)))single|=bit(s);
        for(int t=1;t<=full;++t)if((s&t)==t){down[s]|=bit(t);above[t]|=bit(s);}
    }
    std::vector<int> perm(n);std::iota(perm.begin(),perm.end(),0);
    do{
        auto& r=rename_sets.emplace_back();
        for(int s=1;s<=full;++s)for(int i=0;i<n;++i)if(s&(1<<i))r[s]|=1<<perm[i];
    }while(std::next_permutation(perm.begin(),perm.end()));
    int total=1,identity=0;
    for(int i=0;i<n;++i){identity+=i*total;total*=n;}
    for(int id=0;id<total;++id)if(id!=identity){
        Letter f{id,{}};
        std::array<int,6> units{};for(int i=0,m=id;i<n;++i,m/=n)units[i]=1<<(m%n);
        for(int s=1;s<=full;++s)for(int i=0;i<n;++i)if(s&(1<<i))f.image[s]|=units[i];
        W seen=0;
        for(int t:units)if(t&&!(seen&bit(t))){
            seen|=bit(t);
            int fiber=0;
            for(int i=0;i<n;++i)if(units[i]==t)fiber|=1<<i;
            f.fibers|=bit(fiber);
        }
        int s=full;
        for(int j=1;j<=T-2;++j){s=f.image[s];f.powers|=bit(s);}
        maps.push_back(f);
    }
    for(int i=0;i<int(maps.size());++i)for(int s=1;s<=full;++s){
        if(single&bit(s))continue;
        int t=maps[i].image[s];
        adj[s]|=bit(t);append(edge[s][t],i);
    }
    for(int s=1;s<=full;++s)if(!(single&bit(s)))collapsed[s]=join(s,single);
    if(n==6)marked.reserve(8000000);
    bool yes=antichains(down[full]&~(single|bit(full)),single);
    std::cout<<(yes?"FOUND":capped?"CAPPED":"EXHAUSTED")<<" n="<<n<<" T="<<T<<" K="<<initial_K<<" final_K="<<K<<" best="<<best<<" mode="<<mode<<" shard="<<shard<<'/'<<shards<<" labeled="<<labeled<<" marked="<<marked.size()<<" roots="<<roots<<" tested="<<tested<<" large="<<large<<" nodes="<<nodes<<'\n';
    return yes?1:capped?3:0;
}
