// Exact fixed-prefix continuant join for q=7^m, target 7^n, n<=45.
// Reproduction and witness verification do not trust this searcher.
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
using U = __uint128_t;
using u64 = uint64_t;
static U pow7(unsigned n) { U x=1; while(n--) x*=7; return x; }
static std::string dec(U x) { std::string s; do {s=char('0'+x%10)+s; x/=10;}while(x); return s; }
static u64 arg(const char* s) { return std::stoull(s); }
struct Word { unsigned len, first, last; U prevq; };
static Word cf(U d, U b) {
    Word w{};
    if (b==0 || b>=d) return w;
    U q=1, prev=0;
    while (b) {
        auto a=d/b;
        if (a>5) return {};
        if (!w.len++) w.first=(unsigned)a;
        w.last=(unsigned)a;
        U r=d%b; d=b; b=r;
        U newq=a*q+prev; prev=q; q=newq;
    }
    if(d!=1) return {};
    w.prevq=prev;
    return w;
}
struct Stats { u64 parents=0, tested=0, good=0; };
static bool search(unsigned m, unsigned n, U b, Word parent, u64 cap, u64 limit, Stats &stats) {
    U q=pow7(m), z=pow7(n-2*m), p=parent.prevq;
    // t >=1, q*z > t*(q+p), q*z < t*(6*q+p), t coprime to 7.
    U low=(q*z)/(6*q+p)+1, high=(q*z-1)/(q+p);
    auto before=stats.tested;
    ++stats.parents;
    for (U t=low; t<=high; ++t) {
        if (t%7==0) continue;
        if(cap && stats.tested-before>=cap) break;
        ++stats.tested;
        const auto tail=cf(q*z-p*t, q*t);
        if (!tail.len || tail.last<2 || tail.last>4) continue;
        U a=z*q*b;
        a=(parent.len%2 ? a-t : a+t);
        ++stats.good;
        std::cout << "hit n=" << n << " m=" << m << " b=" << dec(b) << " p=" << dec(p)
                  << " t=" << dec(t) << " a=" << dec(a) << " prefix_len=" << parent.len
                  << " tail_len=" << tail.len << " first=" << parent.first << " last=" << tail.last
                  << " trial=" << stats.tested << '\n' << std::flush;
        if(limit && stats.good>=limit) return true;
    }
    return false;
}
int main(int argc, char** argv) try {
    if(argc<7) throw std::runtime_error("usage: twisted n m cap-per-parent hit-limit fixed a ... | ... random seed draws");
    auto n=arg(argv[1]), m=arg(argv[2]);
    if(n>45 || m<1 || m>22 || n<=2*m) throw std::runtime_error("bad exponents");
    const auto cap=arg(argv[3]), limit=arg(argv[4]);
    const U q=pow7(m);
    Stats stats;
    const auto start=std::chrono::steady_clock::now();
    u64 draws=0;
    auto run=[&](U b, bool strict) {
        ++draws;
        const auto w=cf(q,b);
        if (w.len<2 || w.first<2 || w.first>4) {
            if(strict) throw std::runtime_error("invalid fixed parent");
            return false;
        }
        return search(m,n,b,w,cap,limit,stats);
    };
    if (std::string(argv[5])=="fixed") {
        for(int i=6;i<argc;++i) if(run(arg(argv[i]),true)) break;
    } else if (std::string(argv[5])=="random" && argc==8) {
        std::mt19937_64 rng(arg(argv[6]));
        const auto maxdraw=arg(argv[7]);
        for(u64 i=0;i<maxdraw;++i) {
            U lo=q/5+1, span=(q-1)/2-lo+1;
            // Tiny modulo bias immaterial: this is discovery, not uniform sampling.
            U b=lo+(U(rng())%span);
            if(b%7==0) {++draws; continue;}
            if(run(b,false)) break;
        }
    } else throw std::runtime_error("bad mode");
    std::cout << "summary n=" << n << " m=" << m << " draws=" << draws << " parents=" << stats.parents
              << " tested=" << stats.tested << " hits=" << stats.good << " seconds="
              << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
} catch (const std::exception &e) { std::cerr << e.what() << '\n'; return 1; }
