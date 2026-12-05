// Independent exhaustion: target SPF table; Fermat/order certificates for q,
// with complete trial division as fallback. Emit least p as LE uint16.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
constexpr unsigned end = 100000001, cap = 1049;
constexpr std::array<unsigned,11> small{2,3,5,7,11,13,17,19,23,29,31};

U power(U a, U e, U n) {
    U x = 1;
    while (e) {
        if (e & 1) x = (__uint128_t(x)*a)%n;
        a = (__uint128_t(a)*a)%n;
        e >>= 1;
    }
    return x;
}

bool trial(U q, const std::vector<unsigned>& pp) {
    for (U r : pp) {
        if (r*r > q) return true;
        if (q%r == 0) return false;
    }
    throw std::logic_error("insufficient trial prime list");
}

bool prime_q(unsigned t, unsigned p, const std::vector<std::uint16_t>& spf,
             const std::vector<unsigned>& pp, U& fallback, U& max_q) {
    const U q = 1+U(p)*(t-p);
    max_q = std::max(q,max_q);
    for (unsigned r : small) if (q%r == 0) return q == r;
    if (power(2,q-1,q) != 1) return false;
    std::array<unsigned,16> factors{};
    unsigned len=0, v=t-p;
    factors.at(len++)=2;
    factors.at(len++)=p;
    while (!(v&1)) v>>=1;
    while (v>1) {
        unsigned r=spf.at(v/2);
        if (!r) r=v;
        if (r!=p) factors.at(len++)=r;
        do { v/=r; } while (v%r==0);
    }
    // Each successful base supplies the full r-part of q-1 in its order.
    // Thus all successes imply q-1 divides phi(q) and q is prime.
    for (unsigned a : small) {
        if (a!=2 && power(a,q-1,q)!=1) return false;
        for (unsigned k=0;k<len;) {
            if (power(a,(q-1)/factors[k],q)!=1) factors[k]=factors[--len];
            else ++k;
        }
        if (!len) return true;
    }
    ++fallback;
    return trial(q,pp);
}

int main() {
    std::vector<std::uint16_t> spf(end/2+1);
    for (unsigned r=3; r<=end/r; r+=2) if (!spf[r/2]) {
        for (unsigned v=r*r; v<=end; v+=2*r) if (!spf[v/2]) spf[v/2]=r;
    }
    std::vector<unsigned> ps, pp{2};
    constexpr unsigned trial_end = 325000;
    static_assert(U(trial_end-1)*(trial_end-1)>1+U(end)*cap);
    for (unsigned r=3; r<=trial_end; r+=2) if (!spf[r/2]) {
        pp.push_back(r);
        if (r<=cap) ps.push_back(r);
    }
    std::ios::sync_with_stdio(false);
    unsigned count=0, prior=0, last=0, last_prior=0, maxp=0, over1021=0;
    U fallback=0,max_q=0;
    for (unsigned t=5; t<=end; t+=2) if (!spf[t/2]) {
        ++count;
        last=t;
        if (t<10000001) { ++prior; last_prior=t; }
        unsigned hit=0;
        for (unsigned p : ps) {
            if (p>=t) break;
            if (prime_q(t,p,spf,pp,fallback,max_q)) { hit=p; break; }
        }
        if (hit==0) { std::cerr<<"MISS t="<<t<<'\n'; return 1; }
        if (hit>1021) {
            ++over1021;
            std::cerr<<"cap1021 miss t="<<t<<" least p="<<hit<<" q="<<1+U(hit)*(t-hit)<<'\n';
        }
        maxp=std::max(maxp,hit);
        const char bytes[2]={char(hit&255),char(hit>>8)};
        std::cout.write(bytes,2);
    }
    std::cerr<<"targets="<<count<<" missing=0 max_min_p="<<maxp<<" misses_cap1021="<<over1021
             <<" last_prime="<<last<<" BM_strip_targets="<<prior<<" BM_last_prime="<<last_prior
             <<" trial_fallbacks="<<fallback<<" max_q_tested="<<max_q<<'\n';
    std::cout.flush();
    return std::cout ? 0 : 2;
}
