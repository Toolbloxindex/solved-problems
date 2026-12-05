// Canonical distance-profile cutoff search for basic automata on up to six states.
// n target min_letters mode shard shard_count node_limit [options [first_root last_root [best_output]]]
// options bits: 1 smaller child first; 2 enforce maximal D supports;
// 4 require a rank <= n-2 letter. best_output enables maximization.
// Modes: 0 synchronizing >= target, 1 exact target, 2 >= target or nonsynchronizing.
// Exit: 0 complete UNSAT shard, 1 survivor, 2 usage error, 3 node cap.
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
#include <vector>
using namespace std;
using U=uint64_t;
using B=vector<U>;
constexpr int M=64;
U bit(int i){return U(1)<<i;}
int take(U& x){int i=countr_zero(x);x&=x-1;return i;}
using Perm=array<array<U,256>,8>;
struct Map{array<uint8_t,M> im{}; U fibers=0; int id=0;};
struct Bounds{array<uint8_t,M> lo{},hi{};};
struct Entry{int i;U m;};
using Sparse=vector<Entry>;
int n,q,T,K,initial_K,mode,shard,nshards,options,first_root=1,last_root=1000000;
uint64_t completed;
string best_output;
bool reached_end;
int best_k=0;
uint64_t limit,nodes,canonical_roots,raw_roots,processed,large;
bool capped;
vector<Perm> sym;
vector<Map> maps;
U down[M],up[M];
U singleton;
void init(){
    int nn=1,id=0;
    for(int i=0;i<n;++i){singleton|=bit(1<<i);id+=i*nn;nn*=n;}
    for(int i=0;i<nn;++i)if(i!=id){
        Map f;f.id=i;
        array<int,6> p{},blocks{};
        for(int j=0,d=i;j<n;++j,d/=n){p[j]=1<<(d%n);blocks[d%n]|=1<<j;}
        for(int s=1;s<=q;++s){int j=countr_zero(unsigned(s));f.im[s]=f.im[s&(s-1)]|p[j];}
        for(int s:blocks)if(s)f.fibers|=bit(s);
        maps.push_back(f);
    }
    for(int s=1;s<=q;++s)for(int z=1;z<=q;++z){
        if((s&z)==z)down[s]|=bit(z);
        if((s&z)==s)up[s]|=bit(z);
    }
    vector<int> p(n);iota(p.begin(),p.end(),0);
    while(next_permutation(p.begin(),p.end())){
        int image[M]{};for(int s=1;s<=q;++s)image[s]=image[s&(s-1)]|(1<<p[countr_zero(unsigned(s))]);
        auto& a=sym.emplace_back();
        for(int i=0;i<8;++i) for(int x=1;x<256;++x)
            a[i][x]=a[i][x&(x-1)]|bit(image[i*8+countr_zero(unsigned(x))]);
    }
}
bool canonical(U d){
    for(auto& p:sym){U e=0;for(int i=0;i<8;++i)e|=p[i][(d>>(i*8))&255];if(e<d)return false;}
    return true;
}
struct Search{
    array<array<Sparse,M>,M> edge;
    array<U,M> adj{};
    vector<Sparse> required;
    vector<const Map*> ids;
    U D;
    Search(U d):D(d){}
    static bool some(const B& b,const Sparse& m){for(auto [i,w]:m)if(b[i]&w)return true;return false;}
    static void erase(B& b,const Sparse& m,int& k){for(auto [i,w]:m){U hit=b[i]&w;k-=popcount(hit);b[i]^=hit;}}
    static void add(Sparse& a,int i){int k=i/64;U w=bit(i%64);if(!a.empty()&&a.back().i==k)a.back().m|=w;else a.push_back({k,w});}
    // High branch: new violated inequalities for any superset of s
    // already follow from the new inequality at s and monotonicity of hi.
    bool high(const Bounds& old,Bounds& now,B& b,int& k,int s,int v){
        if(v>old.hi[s])return false;
        now=old;
        for(U x=up[s];x;){int u=take(x);now.lo[u]=max(int(now.lo[u]),v);}
        for(U x=adj[s];x;){int t=take(x);if(old.hi[t]+1<v){erase(b,edge[s][t],k);if(k<K)return false;}}
        return true;
    }
    // Low branch: only minimal x with lo[x]>=v+1 matter. For each,
    // remove maps sending x into a subset of s (new high endpoint v-1).
    bool low(const Bounds& old,Bounds& now,B& b,int& k,int s,int v){
        if(v<=old.lo[s])return false;
        now=old;
        for(U x=down[s];x;){int u=take(x);now.hi[u]=min(int(now.hi[u]),v-1);}
        U skip=0;
        for(int x=1;x<=q;++x)if(!(skip&bit(x))&&old.lo[x]>=v+1){
            skip|=up[x];
            for(U y=adj[x]&down[s];y;){erase(b,edge[x][take(y)],k);if(k<K)return false;}
        }
        return true;
    }
    bool dfs(const Bounds& box,const B& b,int k){
        if(capped||k<K)return false;
        for(const auto& r:required)if(!some(b,r))return false;
        if(limit && nodes==limit){capped=true;return false;}
        ++nodes;
        int depth[M]{},parent[M]{},pivot=0,value=0,rt=-1;
        U seen=bit(q), layer=seen;
        // Find a conflicting optimistic path or an exact reset length.
        while(layer && !pivot && rt<0){
            U next=0;
            for(U a=layer;a;){
                int s=take(a),d=depth[s];
                if(d+box.hi[s]<T){
                    pivot=s;
                    while(true){
                        int p=parent[pivot];assert(p);
                        if(box.lo[p]>=T-depth[p])break;
                        pivot=p;
                    }
                    value=T-depth[pivot];
                    assert(box.lo[pivot]<value&&value<=box.hi[pivot]);
                    break;
                }
                if(singleton&bit(s)){rt=d;break;}
                if(mode==1 && d>=T)continue;
                for(U c=adj[s]&~seen;c;){int t=take(c);if(some(b,edge[s][t])){
                    seen|=bit(t);next|=bit(t);parent[t]=s;depth[t]=d+1;
                }}
            }
            layer=next;
        }
        if(pivot){
            Bounds lo,hi;
            B a=b,c=b;int ka=k,kc=k;
            bool l=low(box,lo,a,ka,pivot,value),h=high(box,hi,c,kc,pivot,value);
            if((ka<kc) != ((options&1)!=0))return (h&&dfs(hi,c,kc))||(l&&dfs(lo,a,ka));
            return (l&&dfs(lo,a,ka))||(h&&dfs(hi,c,kc));
        }
        if((mode==1&&rt!=T)||(mode==0&&rt<0))return false;
        cout<<"survivor "<<k<<" length "<<rt<<" root "<<canonical_roots<<" D "<<D<<" nodes "<<nodes<<'\n';
        if(best_output.empty()){
            cout<<"ids";for(int i=0;i<int(ids.size());++i)if(b[i/64]&bit(i%64))cout<<' '<<ids[i]->id;
            cout<<'\n'<<flush;
            return true;
        }
        ofstream out(best_output);
        for(int i=0;i<int(ids.size());++i)if(b[i/64]&bit(i%64))out<<ids[i]->id<<'\n';
        if(!(out<<flush))exit(2);
        K=k+1;best_k=k;
        return false;
    }
    bool run(){
        Bounds box;
        for(int s=1;s<=q;++s)if(!(singleton&bit(s))){
            box.lo[s]=(D&bit(s))?1:2;box.hi[s]=(D&bit(s))?1:T+1;
        }
        box.lo[q]=T;
        if(mode==1)box.hi[q]=T;
        for(auto& f:maps){
            if(f.fibers&~D)continue;
            if(T>=3&&(D&bit(f.im[q])))continue;
            if(T>=4&&(D&bit(f.im[f.im[q]])))continue;
            if(T>=5&&(D&bit(f.im[f.im[f.im[q]]])))continue;
            if(T>=6&&(D&bit(f.im[f.im[f.im[f.im[q]]]])))continue;
            ids.push_back(&f);
        }
        int k=ids.size();if(k<K)return false;
        if(options&4){
            auto& r=required.emplace_back();
            for(int i=0;i<k;++i)if(popcount(unsigned(ids[i]->im[q]))<=n-2)add(r,i);
            if(r.empty())return false;
        }
        if(options&2){
            for(U a=D&~singleton;a;){
                const int s=take(a);
                if(D&(up[s]&~bit(s)))continue;
                auto& r=required.emplace_back();
                for(int i=0;i<k;++i)if(singleton&bit(ids[i]->im[s]))add(r,i);
                if(r.empty())return false;
            }
        }
        ++large;
        for(int i=0;i<k;++i){
            const auto& f=*ids[i];
            for(int s=1;s<=q;++s)if(!(singleton&bit(s))){int t=f.im[s];
                if(t==s)continue; // no geodesic uses a loop, nor can it violate a valid interval
                adj[s]|=bit(t);add(edge[s][t],i);
            }
        }
        B b((k+63)/64,~U(0));if(k%64)b.back()=bit(k%64)-1;
        return dfs(box,b,k);
    }
};
bool enumerate(U d,U rest){
    if(capped||reached_end)return false;
    if(!rest){
        ++raw_roots;if(!canonical(d))return false;
        ++canonical_roots;
        if(canonical_roots>unsigned(last_root)){reached_end=true;return false;}
        if(canonical_roots<unsigned(first_root)||(canonical_roots-1)%nshards!=unsigned(shard))return false;
        ++processed;
        if(processed%256==0)cerr<<"start root "<<canonical_roots<<" processed "<<processed<<" nodes "<<nodes<<" K "<<K<<'\n';
        const bool found=Search(d).run();
        if(!capped&&!found)completed=canonical_roots;
        return found;
    }
    int s=countr_zero(rest);
    return enumerate(d,rest&~up[s])||enumerate(d|down[s],rest&~down[s]);
}
int main(int argc,char**argv){
    if(argc!=8&&argc!=9&&argc!=11&&argc!=12)return 2;
    n=atoi(argv[1]);T=atoi(argv[2]);K=atoi(argv[3]);mode=atoi(argv[4]);shard=atoi(argv[5]);nshards=atoi(argv[6]);limit=strtoull(argv[7],nullptr,10);options=argc>=9?atoi(argv[8]):0;
    if(argc>=11){first_root=atoi(argv[9]);last_root=atoi(argv[10]);}
    if(argc==12)best_output=argv[11];
    initial_K=K;
    if(n<3||n>6||T<3||T>25||K<1||mode<0||mode>2||shard<0||shard>=nshards||options<0||options>7||first_root<1||last_root<first_root)return 2;
    q=(1<<n)-1;init();
    bool yes=enumerate(singleton,down[q]&~(singleton|bit(q)));
    cout<<(yes?"SURVIVOR":capped?"CAPPED":"EXHAUSTED")<<" n="<<n<<" T="<<T<<" K="<<initial_K<<" final_K="<<K<<" best="<<best_k<<" options="<<options<<" first="<<first_root<<" last="<<last_root<<" completed="<<completed<<" mode="<<mode<<" shard="<<shard<<'/'<<nshards<<" raw="<<raw_roots<<" canonical="<<canonical_roots<<" processed="<<processed<<" large="<<large<<" nodes="<<nodes<<'\n';
    return yes?1:capped?3:0;
}
