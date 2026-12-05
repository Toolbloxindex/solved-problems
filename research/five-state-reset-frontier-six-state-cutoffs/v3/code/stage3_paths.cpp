// Search with the short-path support cuts for no reset word shorter than T.
// Arguments: n (3..6), inclusive cutoff, node limit (0=unlimited), T (5 or 6),
// mode (0 = any synchronizing threshold >= T, 1 = exactly T), branch order (0 or 1).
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
int n,q,cut,power,idmap,target,exact,order; U down[M],up[M];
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
    void dfs(Mask a,int k,U todo, vector<const Mask*> must={}){
        for(auto m:must)if(!anymeet(a,*m))return;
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
                sort(options.begin(),options.end(),[](auto x,auto y){return order ? x.first<y.first : x.first>y.first;});
                for(const auto& [removed, mask]:options){
                    if(k-removed>=cut && find(must.begin(),must.end(),mask)==must.end()){
                        Mask b=a; for(int i=0;i<words;++i)b[i]&=~(*mask)[i];
                        dfs(move(b),k-removed,todo,must);
                    }
                    must.push_back(mask);
                }
                return;
            }
            // No length <=4 reset remains. Search for a length-five obstruction.
            int u1=0,v1=0,w1=0,c1=0,c2=0;
            for(int j=1;target==6 && j<=q;++j){
                U in=0,out=0; int ain[M]={},aout[M]={};
                for(U u=starts;u;){int i=take(u); if(!edge[i][j].empty()){
                    int k=popmeet(a,edge[i][j]); if(k){in|=bit(i);ain[i]=k;}
                }}
                if(!in)continue;
                for(U v=ends;v;){int l=take(v); if(!edge[j][l].empty()){
                    int k=popmeet(a,edge[j][l]); if(k){out|=bit(l);aout[l]=k;}
                }}
                for(U u=in;u;){int i=take(u);for(U v=out;v;){int l=take(v);
                    int w=min({startcnt[i],endcnt[l],ain[i],aout[l]});
                    if(w>score){score=w;u1=i;v1=j;w1=l;c1=ain[i];c2=aout[l];}
                }}
            }
            if(target==6 && u1){
                array<pair<int,const Mask*>,4> options{{{startcnt[u1],&image[u1]},
                      {endcnt[w1],&bad[w1]},{c1,&edge[u1][v1]},{c2,&edge[v1][w1]}}};
                sort(options.begin(),options.end(),[](auto x,auto y){return order ? x.first<y.first : x.first>y.first;});
                for(const auto& [removed, mask]:options){
                    if(k-removed>=cut && find(must.begin(),must.end(),mask)==must.end()){
                        Mask b=a; for(int i=0;i<words;++i)b[i]&=~(*mask)[i];
                        dfs(move(b),k-removed,todo,must);
                    }
                    must.push_back(mask);
                }
                return;
            }
            // An avoiding superset that does not synchronize has no synchronizing subset.
            U unvisited=~bit(q), queue=bit(q); bool sync=false;
            for(int j=1;j<=(exact?target:q) && queue && !sync;++j){
                U next=0;
                while(queue){
                    int s=take(queue);
                    for(int w=0;w<words;++w)for(U b=a[w];b;){
                        int i=take(b)+64*w, t=maps[ids[i]].im[s];
                        if(has_single_bit(unsigned(t)))sync=true;
                        if(unvisited&bit(t)){unvisited&=~bit(t); next|=bit(t);}
                    }
                }
                queue=next;
            }
            if(!sync)return;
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
            if(k-count<cut || find(must.begin(),must.end(),&remove)!=must.end())return;
            Mask b=a;
            for(int i=0;i<words;++i)b[i]&=~remove[i];
            dfs(move(b),k-count,todo,must);
            must.push_back(&remove);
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
            for(int s=1;s<=q;++s)if(!(d&bit(s))){
                int t=f.im[s];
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
    if(argc!=7)return 2;
    n=atoi(argv[1]);cut=atoi(argv[2]);limit=atoll(argv[3]);
    target=atoi(argv[4]);exact=atoi(argv[5]);order=atoi(argv[6]);
    if(n<3||n>6||cut<1||limit<0||target<5||target>6||exact<0||exact>1||order<0||order>1)return 2;
    q=(1<<n)-1;
    init();
    U in=0; for(int i=0;i<n;++i)in|=bit(1<<i);
    U open=down[q]&~(in|bit(q));
    enumerate(in,open);
    cout<<"n="<<n<<" target="<<target<<" exact="<<exact<<" order="<<order<<" cutoff="<<cut<<" profiles="<<profiles<<" canonical="<<canon<<" large="<<large<<" nodes="<<nd<<" leaves="<<leaves<<" best="<<bestk<<" capped="<<capped<<'\n';
}
