// Independent exact Stage 7 checker: forward/backward paths through ideals.
// No rank shuffles, integrals, author code, or author data are used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <compare>
#include <string>
#include <iostream>
#include <utility>
#include <vector>
// Unsigned base 2^64, least-significant limb last for lexicographic comparison.
// Every arithmetic operation checks representability; products use 6 limbs.
__extension__ using Wide = unsigned __int128;
struct Z {
    std::array<uint64_t,3> u{};
    Z(uint64_t x=0):u{0,0,x} {}
    auto operator<=>(const Z&) const = default;
    Z& operator+=(const Z& b) {
        Wide c=0;
        for(int i=2;i>=0;--i) { c+=Wide(u[i])+b.u[i]; u[i]=uint64_t(c); c>>=64; }
        assert(c==0);
        return *this;
    }
    friend Z operator*(const Z& a,const Z& b) {
        std::array<uint64_t,6> acc{};
        for(int i=0;i<3;++i) {
            Wide carry=0;
            for(int j=0;j<3;++j) {
                carry+=Wide(a.u[2-i])*b.u[2-j]+acc[i+j];
                acc[i+j]=uint64_t(carry); carry>>=64;
            }
            assert(acc[i+3]==0);
            acc[i+3]=uint64_t(carry);
        }
        assert(acc[3]==0 && acc[4]==0 && acc[5]==0);
        Z ans; ans.u={acc[2],acc[1],acc[0]}; return ans;
    }
    friend std::ostream& operator<<(std::ostream& out,Z a) {
        std::string s;
        do {
            Wide r=0;
            for(auto& limb:a.u) {
                r=(r<<64)+limb; limb=uint64_t(r/10); r%=10;
            }
            s.push_back(char('0'+r));
        } while(a!=0);
        return out << std::string(s.rbegin(),s.rend());
    }
};
constexpr int LANES = 6;
struct Vertex { int lane, rank; }; // rank is one-based
using Pair = std::pair<Vertex,Vertex>;
struct Diagram {
    std::array<int,LANES> len{};
    std::array<std::vector<std::array<int,LANES>>, LANES> need;
    std::array<std::vector<std::pair<int,Vertex>>, LANES> marks;
    std::vector<Pair> pairs;
    Vertex add(int lane) {
        need[lane].push_back({});
        marks[lane].emplace_back(-1,Vertex{});
        return {lane,++len[lane]};
    }
    void edge(Vertex p, Vertex q) {
        auto &v = need[q.lane][q.rank-1][p.lane];
        v = std::max(v,p.rank);
    }
    void comparison(Vertex p, Vertex q) {
        auto &v = marks[p.lane][p.rank-1];
        assert(v.first == -1);
        v = {int(pairs.size()),q};
        pairs.emplace_back(p,q);
    }
    std::pair<Z,std::vector<Z>> count() const {
        std::array<int,LANES> step{};
        int nstates = 1;
        for(int i=0;i<LANES;++i){ step[i]=nstates; nstates*=len[i]+1; }
        std::vector<Z> prefix(nstates), suffix(nstates), cmp(pairs.size());
        std::vector<unsigned char> arcs(nstates);
        std::array<int,LANES> size{};
        auto decode = [&](int id){
            for(int i=0;i<LANES;++i) { size[i]=id%(len[i]+1); id/=len[i]+1; }
        };
        prefix[0]=1;
        for(int id=0;id<nstates;++id) if(prefix[id]!=0) {
            decode(id);
            for(int i=0;i<LANES;++i) if(size[i]<len[i]) {
                const auto &req=need[i][size[i]];
                bool ok=true;
                for(int j=0;j<LANES;++j) if(req[j]>size[j]) { ok=false; break; }
                if(ok) { arcs[id]|=1<<i; prefix[id+step[i]]+=prefix[id]; }
            }
        }
        suffix.back()=1;
        for(int id=nstates-2;id>=0;--id) if(arcs[id]) {
            decode(id);
            for(int i=0;i<LANES;++i) if(arcs[id]&(1<<i)) {
                const auto &tail=suffix[id+step[i]];
                suffix[id]+=tail;
                const auto &[m,q]=marks[i][size[i]];
                if(m>=0 && size[q.lane]<q.rank) cmp[m]+=prefix[id]*tail;
            }
        }
        assert(prefix.back()==suffix[0] && suffix[0]>0);
        return {prefix.back(),cmp};
    }
};

static Diagram build(int ell,int l,int f,int a,int d,int e,int b) {
    Diagram p;
    // Chains of lane 0 and lane 3 encode their covers by their ordering.
    for(int i=0;i<a;++i) p.add(0);
    auto s=p.add(0);
    auto x=ell==2?p.add(0):s;
    auto v=p.add(0);
    for(int i=0;i<e;++i) p.add(0);
    for(int i=0;i<b;++i) p.add(3);
    auto u=p.add(3);
    auto y=p.add(3);
    auto t=p.add(3);
    for(int i=0;i<d;++i) p.add(3);
    p.edge(s,t);
    if(l==1) {
        auto w=p.add(1);
        p.edge(w,v); p.comparison(w,s);
    } else {
        p.add(1); auto zp=p.add(1); auto z=p.add(1); auto side=p.add(2);
        p.edge(side,z); p.edge(z,v); p.comparison(x,z); p.comparison(zp,x);
    }
    if(f==1) {
        auto w=p.add(4);
        p.edge(u,w); p.comparison(t,w);
    } else {
        auto z=p.add(4); auto zp=p.add(4); p.add(4); auto side=p.add(5);
        p.edge(z,side); p.edge(u,z); p.comparison(z,y); p.comparison(y,zp);
    }
    return p;
}
// Return whether the necessary moment bound can hold for this outer size.
// A,B are respectively the inner graft sizes on this side and the other side.
static bool not_excluded(int arm,int terminal,int A,int B,int outer) {
    const int m=terminal+A+arm+1;
    if(terminal==1)
        return 2*(2*A+2-arm)*(m+outer+1)<=3*(A+1)*(B+1)*m;
    return 5*A*(m+outer+1)<=6*(A+1)*(B+1)*m;
}
static bool passes(const Z& n,const std::vector<Z>& v,int i,int terminal) {
    if(terminal==1) return 3*v[i]==n;
    return 3*v[i]>=2*n && 3*v[i+1]>=2*n;
}
static void print_counts(const Z& n,const std::vector<Z>& v) {
    std::cout << " total=" << n << " comparison_counts=";
    for(const Z &x:v) std::cout << ' ' << x;
    std::cout << '\n';
}
int main(int argc,char**) {
    const bool raw=argc==2;
    int all=0, all_pass=0;
    for(int ell:{1,2}) for(int l:{1,4}) for(int f:{1,4}) {
        if((ell==1 && l!=1) || (ell==2 && l>f)) continue;
        int grids=0, left=0, both=0, max_size=0;
        for(int a=(ell==1?0:1);a<=(ell==1?0:3);++a) for(int d=1;d<=3;++d)
        for(int e=0;not_excluded(ell,l,a,d,e);++e) for(int b=0;not_excluded(2,f,d,a,b);++b){
            auto p=build(ell,l,f,a,d,e,b);
            auto [n,v]=p.count();
            auto lp=passes(n,v,0,l), rp=passes(n,v,l==1?1:2,f);
            ++grids; left+=lp; both+=(lp && rp);
            max_size=std::max(max_size,l+f+ell+4+a+d+e+b);
            if(raw) {
                std::cout<<ell<<','<<l<<','<<f<<','<<a<<','<<d<<','<<e<<','<<b<<','<<n;
                for(const auto &c:v) std::cout<<','<<c;
                std::cout<<'\n';
            } else if(lp) {
                std::cout<<"left survivor a,d,e,b="<<a<<','<<d<<','<<e<<','<<b;
                print_counts(n,v);
                assert(!rp && n<3*v[2] && 3*v[2]<2*n);
            }
        }
        if(!raw) std::cout<<"ell,l,f="<<ell<<','<<l<<','<<f<<" grid="<<grids
                         <<" left="<<left<<" both="<<both<<" max_order="<<max_size<<'\n';
        all+=grids; all_pass+=both;
    }
    assert(all_pass==0);
    if(!raw) {
        std::cout<<"total grid="<<all<<'\n';
        for(auto aa:std::vector<std::array<int,4>>{{1,1,0,0},{4,3,0,0},{1,4,0,0},{1,3,68,0}}) {
            auto [a,d,e,b]=aa;
            auto [n,v]=build(2,4,4,a,d,e,b).count();
            assert(!(passes(n,v,0,4) && passes(n,v,2,4)));
            std::cout<<"control a,d,e,b="<<a<<','<<d<<','<<e<<','<<b;
            print_counts(n,v);
        }
    }
}
