// Search the large-alphabet frontier, using no reset word of length <= 3.
// Arguments: state count (3..6), inclusive alphabet-size cutoff, node limit (0=unlimited).
// Output alphabet witness as base-n map IDs, state 0 least significant.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Mask=vector<U>;
constexpr int M=64;
int n,q,cut,power,idmap; U down[M],up[M];
long long nd,limit,profiles,canon,large,leaves,bestk;
bool capped;
const U one=1;
U bit(int i){return one<<i;}
int take(U& u){int s=countr_zero(u);u&=u-1;return s;}
using Tab=array<array<U,256>,8>;
vector<Tab> sym;
struct Map{array<uint8_t,M> im; U blocks;};
vector<Map> maps;
void init(){
    power=1; for(int j=0;j<n;++j){idmap+=j*power;power*=n;}
    maps.resize(power);
    for(int id=0;id<power;++id){
        array<int,6> f{},fiber{};
        for(int i=0,p=id;i<n;++i,p/=n){f[i]=p%n;fiber[f[i]]|=1<<i;}
        auto& z=maps[id];
        for(int s=1;s<=q;++s){int i=countr_zero(unsigned(s)); z.im[s]=z.im[s^(1<<i)]|(1<<f[i]);}
        for(int t:fiber) if(t)z.blocks|=bit(t);
    }
    for(int s=1;s<=q;++s) for(int t=1;t<=q;++t){
        if((s&t)==t)down[s]|=bit(t);
        if((s&t)==s)up[s]|=bit(t);
    }
    vector<int> p(n); iota(p.begin(),p.end(),0);
    while(next_permutation(p.begin(),p.end())){
        array<int,M> im{};
        for(int s=1;s<=q;++s){int i=countr_zero(unsigned(s));im[s]=im[s^(1<<i)]|(1<<p[i]);}
        sym.emplace_back(); auto& t=sym.back();
        for(int j=0;j<8;++j) for(int x=1;x<256;++x)
            t[j][x]=t[j][x&(x-1)]|bit(im[8*j+countr_zero(unsigned(x))]);
    }
}
bool canonical(U d){
    for(const auto& tab:sym){
        U j=0;
        for(int b=0;b<8;++b)j|=tab[b][(d>>(8*b))&255];
        if(j<d)return false;
    }
    return true;
}
struct Search{
    vector<int> ids;
    array<Mask,M> image,bad;
    array<array<Mask,M>,M> edge;
    U sources=0;
    int words;
    int popmeet(const Mask&a,const Mask&b)const{
        int r=0;
        for(int i=0;i<words;++i)r+=popcount(a[i]&b[i]);
        return r;
    }
    bool anymeet(const Mask&a,const Mask&b)const{
        for(int i=0;i<words;++i)if(a[i]&b[i])return true;
        return false;
    }
    void dfs(Mask a,int k,U todo){
        if(k<cut || capped)return;
        if(limit && nd==limit){capped=true;return;}
        ++nd;
        int split=0,ld=0,rd=0,score=-1;
        for(U u=todo;u;){
            int s=take(u);
            int ci=popmeet(a,image[s]);
            if(!ci){todo^=bit(s); continue;}
            int cb=popmeet(a,bad[s]);
            if(!cb){todo^=bit(s); continue;}
            int v=min(ci,cb); // Maximize deletion in the less-restrictive branch.
            if(v>score || (v==score && max(ci,cb)>max(ld,rd))){score=v; split=s;ld=ci;rd=cb;}
        }
        if(!split){
            U starts=0, ends=0;
            int startcnt[M]={}, endcnt[M]={};
            for(U u=sources;u;){int i=take(u); int x=popmeet(a,image[i]); if(x){starts|=bit(i);startcnt[i]=x;}}
            for(int j=1;j<=q;++j){int x=bad[j].empty()?0:popmeet(a,bad[j]);if(x){ends|=bit(j);endcnt[j]=x;}}
            int u0=0,v0=0,c0=0;
            for(U u=starts;u;){
                int i=take(u);
                for(U v=ends;v;){
                    int j=take(v);
                    if(edge[i][j].empty())continue;
                    int c=popmeet(a,edge[i][j]);
                    if(!c)continue;
                    int w=min({startcnt[i],endcnt[j],c});
                    if(w>score){score=w;u0=i;v0=j;c0=c;}
                }
            }
            if(u0){
                array<pair<int,const Mask*>,3> options{{{startcnt[u0],&image[u0]},{endcnt[v0],&bad[v0]},{c0,&edge[u0][v0]}}};
                sort(options.begin(),options.end(),[](auto x,auto y){return x.first<y.first;});
                for(const auto& [removed, mask]:options)if(k-removed>=cut){
                    Mask b=a;
                    for(int i=0;i<words;++i)b[i]&=~(*mask)[i];
                    dfs(move(b),k-removed,todo);
                }
                return;
            }
            ++leaves;
            assert(k>=cut);
            bestk=k;
            cut=k+1;
            cout<<"leaf "<<k<<" nodes "<<nd<<" roots "<<canon<<" cutoff "<<cut<<'\n';
            cout<<"alphabet";
            for(size_t i=0;i<ids.size();++i)if(a[i/64]&bit(i%64))cout<<' '<<ids[i];
            cout<<'\n'<<flush;
            return;
        }
        todo^=bit(split);
        auto branch=[&](const Mask &remove,int count){
            if(k-count<cut)return;
            Mask b=a;
            for(int i=0;i<words;++i)b[i]&=~remove[i];
            dfs(move(b),k-count,todo);
        };
        if(ld<=rd){branch(image[split],ld);branch(bad[split],rd);}
        else{branch(bad[split],rd);branch(image[split],ld);}
    }
    void process(U d){
        for(int id=0;id<power;++id){
            if(id==idmap)continue;
            const auto& f=maps[id];
            int r=f.im[q];
            if(!(f.blocks&~d) && !(d&(bit(r)|bit(f.im[r])))){
                ids.push_back(id); sources|=bit(r);
            }
        }
        if((int)ids.size()<cut)return;
        ++large;
        words=(ids.size()+63)/64;
        for(int s=1;s<=q;++s)if(!(d&bit(s))){
            if(sources&bit(s))image[s].assign(words,0);
            bad[s].assign(words,0);
        }
        for(size_t i=0;i<ids.size();++i){
            const auto& f=maps[ids[i]];
            U b=bit(i%64);
            image[f.im[q]][i/64]|=b;
            for(int s=1;s<=q;++s)if(!bad[s].empty() && (d&bit(f.im[s])))bad[s][i/64]|=b;
            for(U u=sources;u;){
                int s=take(u), t=f.im[s];
                if(d&bit(t) || t==s) continue;
                if(edge[s][t].empty())edge[s][t].assign(words,0);
                edge[s][t][i/64]|=b;
            }
        }
        Mask a(words,~U(0));
        if(ids.size()%64) a.back()=bit(ids.size()%64)-1;
        dfs(move(a),ids.size(),sources);
    }
};
void enumerate(U in, U open){
    if(capped)return;
    if(!open){
        ++profiles;
        if(canonical(in)){
            ++canon;
            Search().process(in);
        }
        return;
    }
    int s=countr_zero(open);
    enumerate(in,open&~up[s]);
    enumerate(in|down[s],open&~down[s]);
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    n=atoi(argv[1]);cut=atoi(argv[2]);limit=atoll(argv[3]);
    if(n<3||n>6||cut<1||limit<0)return 2;
    q=(1<<n)-1;
    init();
    U in=0; for(int i=0;i<n;++i)in|=bit(1<<i);
    U open=down[q]&~(in|bit(q));
    enumerate(in,open);
    cout<<"n="<<n<<" cutoff="<<cut<<" profiles="<<profiles<<" canonical="<<canon<<" large="<<large<<" nodes="<<nd<<" leaves="<<leaves<<" best="<<bestk<<" capped="<<capped<<'\n';
}
