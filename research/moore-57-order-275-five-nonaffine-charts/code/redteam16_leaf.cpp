// SPDX-License-Identifier: Apache-2.0
// Independent two-bin exact-cover search, with no sum-discrepancy filter.
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

using Word = std::array<int,5>;
using Coef = std::array<int,4>;
using Mask = unsigned;
using Endpoints = std::array<std::array<Mask,5>,2>;
constexpr Mask full = (1u << 11) - 1;
int m(int x) { return (x % 11 + 11) % 11; }
int cub5(int x) { return  x*x*x % 5; } // cubic on the five phases
Mask bit(int u) { return 1u << m(u); }
unsigned key(Mask x, Mask y) { return x | (y << 11); }
struct Record { Endpoints ep{}; Coef coeff{}; int anchor = 0; };
using Ledger = std::unordered_map<unsigned,std::vector<Record>>;
using Projection = std::unordered_map<unsigned,std::vector<const Record*>>;
Word values(int n) {
    Word b{}; // enumerate ordinary first differences, with closure determining the fifth
    for (int i = 1; i <= 4; ++i) { b[i] = m(b[i-1] + n%11); n/=11; }
    return b;
}
Coef coeff(Word b, Word p) {
    Coef c{};
    for (int e=1;e<5;++e) for(int s=0;s<5;++s) c[e-1]=m(c[e-1]+9*b[s]*p[(25-e*s)%5]);
    return c;
}
int value(Word b, Word p, int h, int s) { return m(p[(5-s)%5]*(b[(s+h)%5]-b[s])); }
std::vector<Record> cubic(Word p, int a) {
    std::vector<Record> d;
    for (int n=0;n<14641;++n) {
        Word b=values(n); Record r; r.coeff=coeff(b,p);
        int nz=1; while(nz<4&&!r.coeff[nz]) ++nz;
        if(nz==4 || (a==1&&(r.coeff[0]||r.coeff[nz]!=1))) continue;
        bool ok=true;
        for(int h=1;h<=2;++h) for(int s=0;s<5;++s) {
            unsigned d0=(100+a*(cub5((s+h)%5)-cub5(s))*(h==1?1:3))%5;
            assert(d0);
            Mask x=bit(value(b,p,h,s)); Mask& dst=r.ep[h-1][d0];
            if(dst&x) ok=false;
            dst|=x;
        }
        if(ok) d.push_back(r);
    }
    return d;
}
Ledger singleton(Word p) {
    Ledger d;
    for (int n=0;n<14641;++n) {
        Word b=values(n); Mask a=0,z=0;
        for(int s=0;s<5;++s) { a|=bit(value(b,p,1,s)); z|=bit(value(b,p,2,s)); }
        if(std::popcount(a)!=5||std::popcount(z)!=5) continue;
        for(int k=0;k<11;++k) {
            Mask h1=bit((p[1]-1)*k),h2=bit((p[2]-1)*k);
            if((a&h1)||(z&h2)) continue;
            Record r; r.anchor=k; r.coeff=coeff(b,p);
            d[key(full^(a|h1),full^(z|h2))].push_back(r);
        }
    }
    return d;
}
int main(int argc, char** argv) {
    if(argc!=2) return 2;
    int mu=std::atoi(argv[1]); if(mu!=3&&mu!=4&&mu!=5&&mu!=9) return 2;
    Word p{1}; for(int i=1;i<5;++i) p[i]=m(p[i-1]*mu);
    const auto d=singleton(p);
    // For each pair of 3-subsets, index exact residual pairs of 2-subsets.
    std::unordered_map<unsigned,std::vector<std::array<Mask,2>>> completion;
    for(const auto& [k,_]:d) {
        Mask x=k&full,y=k>>11;
        for(Mask a=(x-1)&x;a;a=(a-1)&x) if(std::popcount(a)==3)
            for(Mask b=(y-1)&y;b;b=(b-1)&y) if(std::popcount(b)==3)
                completion[key(a,b)].push_back({x^a,y^b});
    }
    auto a1=cubic(p,1),a2=cubic(p,2),a3=cubic(p,3),a4=cubic(p,4);
    Projection q2,q3;
    for(const Record& b:a2) { assert(!b.ep[0][1]&&!b.ep[1][4]); q2[key(b.ep[1][1],b.ep[0][4])].push_back(&b); }
    for(const Record& c:a3) { assert(!c.ep[1][1]&&!c.ep[0][4]); q3[key(c.ep[0][1],c.ep[1][4])].push_back(&c); }
    unsigned long long n_outer=0,n_inner=0,n_wins=0;
    for(const Record& a:a1) for(const Record& z:a4) {
        Endpoints u{}; bool ok=true;
        for(int h=0;h<2;++h) for(int t=1;t<5;++t) {
            if(a.ep[h][t]&z.ep[h][t]) ok=false;
            u[h][t]=a.ep[h][t]|z.ep[h][t];
        }
        if(!ok) continue;
        auto t1=completion.find(key(u[0][1],u[1][1]));
        auto t4=completion.find(key(u[0][4],u[1][4]));
        if(t1==completion.end()||t4==completion.end()) continue;
        ++n_outer;
        for(auto x:t1->second) for(auto y:t4->second) {
            auto p2=q2.find(key(x[1],y[0])); auto p3=q3.find(key(x[0],y[1]));
            if(p2==q2.end()||p3==q3.end()) continue;
            for(const Record* b:p2->second) for(const Record* c:p3->second) {
                ++n_inner;
                std::array<const std::vector<Record>*,5> options{};
                ok=true;
                for(int t=1;t<5 && ok;++t) {
                    Mask w[2]{};
                    for(int h=0;h<2;++h) {
                        Mask x0=u[h][t], x1=b->ep[h][t], x2=c->ep[h][t];
                        if((x0&x1)||(x0&x2)||(x1&x2)) ok=false;
                        w[h]=x0|x1|x2;
                    }
                    auto p0=d.find(key(w[0],w[1]));
                    if(p0==d.end()) ok=false; else options[t]=&p0->second;
                }
                if(!ok) continue;
                ++n_wins;
                std::cout << "solution " << mu;
                for (const Record* r:{&a,b,c,&z}) for(int x0:r->coeff) std::cout << ' ' << x0;
                for(int t=1;t<5;++t) {
                    std::cout << ' ' << options[t]->size();
                    for(const Record& r:*options[t]) {
                        std::cout << ' ' << r.anchor;
                        for (int x0:r.coeff) std::cout << ' ' << x0;
                    }
                }
                std::cout << '\n';
            }
        }
    }
    std::cout << "coverage " << mu << ' ' << a1.size() << ' ' << a2.size() << ' ' << d.size()
              << ' ' << n_outer << ' ' << n_inner << ' ' << n_wins << '\n';
}
