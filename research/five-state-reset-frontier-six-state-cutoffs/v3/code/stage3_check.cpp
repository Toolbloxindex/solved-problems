// Independent cutoff replay for thresholds 3 and 4. Generate downsets by their
// maximal antichains, mark whole state-permutation orbits, and independently
// collapse maps of the same conflict type to a weighted vertex.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint64_t;
U b(int i){return U(1)<<i;}
int n,q,k,L;
long long roots,orbit_members,profiles,trees,visited;
std::vector<std::array<int,64>> permutations;
std::unordered_set<U> covered;
U under[64],comparable[64],by_rank[7],singles;
int fac[7]={1,1,2,6,24,120,720};
struct Map{U fibers;int r;std::array<int,64> edges;};
std::vector<Map> maps;
std::vector<std::pair<U,int>> kernels;
struct Type{U kill; int src,w;};
bool verify(const std::vector<Type>& v,int size){
    ++visited;
    std::array<int,64> I{},K{};
    U sources=0;
    for(const auto& a:v){I[a.src]+=a.w;sources|=b(a.src);}
    for(const auto& a:v)for(U x=a.kill&sources;x;x&=x-1)K[std::countr_zero(x)]+=a.w;
    int best=-1,s=-1;
    for(U x=sources;x;x&=x-1){
        int j=std::countr_zero(x);
        if(!K[j])continue;
        int score=2*std::min(I[j],K[j])+std::max(I[j],K[j])/4;
        if(score>best){best=score;s=j;}
    }
    if(s<0)return false;
    if(size-I[s]>=k){
        std::vector<Type> w;
        for(auto a:v)if(a.src!=s)w.push_back(a);
        if(!verify(w,size-I[s]))return false;
    }
    if(size-K[s]>=k){
        std::vector<Type> w;
        for(auto a:v)if(!(a.kill&b(s)))w.push_back(a);
        if(!verify(w,size-K[s]))return false;
    }
    return true;
}
// Dense support kernel for the larger case. Root/type generation and the
// branch score are independent of stage3_frontier. Bits represent copies of
// the weighted types, so popcount is the exact total multiplicity.
struct Dense {
    using Bits=std::vector<U>;
    std::array<Bits,64> I,K;
    int words;
    bool go(const Bits& a,int size,U todo) const {
        ++visited;
        int s=-1, score=-1, li=0, ri=0;
        for(U x=todo;x;x&=x-1){
            int i=std::countr_zero(x), l=0,r=0;
            for(int j=0;j<words;++j){l+=std::popcount(a[j]&I[i][j]);r+=std::popcount(a[j]&K[i][j]);}
            if(!l||!r){todo&=~b(i);continue;}
            int v=2*std::min(l,r)+std::max(l,r)/4;
            if(v>score){score=v;s=i;li=l;ri=r;}
        }
        if(s<0)return false;
        Bits z(words);
        if(size-li>=k){
            for(int j=0;j<words;++j)z[j]=a[j]&~I[s][j];
            if(!go(z,size-li,todo&~b(s)))return false;
        }
        if(size-ri>=k){
            for(int j=0;j<words;++j)z[j]=a[j]&~K[s][j];
            if(!go(z,size-ri,todo&~b(s)))return false;
        }
        return true;
    }
    bool start(const std::vector<Type>& v,int size,U todo){
        words=(size+63)/64;
        for(U x=todo;x;x&=x-1){int i=std::countr_zero(x);I[i].resize(words);K[i].resize(words);}
        int g=0;
        for(auto a:v)for(int c=0;c<a.w;++c,++g){
            U z=b(g%64);
            I[a.src][g/64]|=z;
            for(U x=a.kill;x;x&=x-1)K[std::countr_zero(x)][g/64]|=z;
        }
        Bits a(words,~U(0));if(size%64)a.back()=b(size%64)-1;
        return go(a,size,todo);
    }
};
bool check(U d){
    if(covered.contains(d))return true;
    ++roots;
    std::array<int,7> kr{};
    for(auto [fib,r]:kernels)if((fib&d)==fib)++kr[r];
    int upper=-1;
    for(int r=1;r<=n;++r)upper+=kr[r]*fac[r]*std::popcount(by_rank[r]&~d);
    if(upper>=k){
        if(L==3){std::cerr<<"upper fails at "<<d<<" count "<<upper<<'\n';return false;}
        std::vector<const Map*> eligible;
        U sources=0;
        for(const auto& f:maps)if((f.fibers&d)==f.fibers && !(d&(b(f.r)|b(f.edges[f.r])))){
            eligible.push_back(&f);sources|=b(f.r);
        }
        if((int)eligible.size()>=k){
            ++trees;
            std::array<std::unordered_map<U,int>,64> counts;
            for(auto f:eligible){
                U kill=0;
                for(U x=sources;x;x&=x-1){
                    int i=std::countr_zero(x);
                    if(d&b(f->edges[i]))kill|=b(i);
                }
                ++counts[f->r][kill];
            }
            std::vector<Type> v;
            for(int s=1;s<=q;++s)for(auto [kill,w]:counts[s])v.push_back({kill,s,w});
            if(!(n==6 ? Dense().start(v,eligible.size(),sources) : verify(v,eligible.size()))){std::cerr<<"upper fails at "<<d<<'\n';return false;}
        }
    }
    for(const auto& p:permutations){
        U x=0;
        for(U a=d;a;a&=a-1)x|=b(p[std::countr_zero(a)]);
        orbit_members+=covered.insert(x).second;
    }
    return true;
}
bool generate(U allowed,U down){
    ++profiles;
    if(!check(down))return false;
    while(allowed){
        int i=std::countr_zero(allowed);
        allowed^=b(i);
        if(!generate(allowed&~comparable[i], down|under[i]))return false;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    n=atoi(argv[1]);L=atoi(argv[2]);k=atoi(argv[3]);
    if(n<3||n>6||L<3||L>4||k<1)return 2;
    q=(1<<n)-1;
    for(int s=1;s<=q;++s){
        int r=std::popcount(unsigned(s));by_rank[r]|=b(s);
        if(r==1)singles|=b(s);
        for(int t=1;t<=q;++t){
            if((s|t)==s)under[s]|=b(t);
            if((s&t)==s || (s&t)==t)comparable[s]|=b(t);
        }
    }
    std::array<int,6> f{};
    int total=1;for(int i=0;i<n;++i)total*=n;
    for(int m=0;m<total;++m){
        unsigned v=m;
        bool id=true, norm=true;
        int j=0,seen=0; std::array<int,6> fibers{};
        for(int i=n-1;i>=0;--i){f[i]=v%n;v/=n;}
        for(int i=0;i<n;++i){
            id&=(f[i]==i);
            if(f[i]>j)norm=false;
            if(f[i]==j)++j;
            fibers[f[i]]|=1<<i;
            seen|=1<<f[i];
        }
        U fib=0;for(int s:fibers)if(s)fib|=b(s);
        if(norm)kernels.emplace_back(fib,std::popcount(unsigned(seen)));
        if(id||L==3)continue;
        Map a{fib,seen,{}};
        for(int s=1;s<=q;++s)
            for(int t=0;t<n;++t)if(s&(1<<t))a.edges[s]|=1<<f[t];
        maps.push_back(a);
    }
    std::iota(f.begin(),f.end(),0);
    do{
        std::array<int,64> a{};
        for(int s=1;s<=q;++s)
            for(int t=0;t<n;++t)if(s&(1<<t))a[s]|=1<<f[t];
        permutations.push_back(a);
    }while(std::next_permutation(f.begin(),f.begin()+n));
    if(n==6)covered.reserve(7785061);
    if(!generate(under[q]&~(singles|b(q)),singles))return 1;
    if(profiles!=orbit_members)return 1;
    std::cout<<"PASS n="<<n<<" L="<<L<<" upper="<<k-1<<" profiles="<<profiles<<" orbits="<<roots<<" marked="<<orbit_members<<" trees="<<trees<<" nodes="<<visited<<'\n';
}
