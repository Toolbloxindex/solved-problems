// Independent Stage 9 finite check: direct row-moment recursion and
// meet-in-the-middle on six exact additive column constraints.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using Row = std::array<int,10>;
using Block = std::array<Row,4>;
using Matrix = std::array<Row,10>; // indexed by column
using Signature = std::array<int,6>;
using Domain = std::vector<Row>;
using Domains = std::array<Domain,10>;

static void require(bool b) { if (!b) std::abort(); }
static int dot(const Row& a, const Row& b) {
    return std::inner_product(a.begin(), a.end(), b.begin(), 0);
}
static std::string key(const Block& v) {
    std::array<int,4> r{0,1,2,3};
    std::string best;
    do {
        std::array<std::array<int,4>,10> cols{};
        for (int i=0;i<10;++i) for (int j=0;j<4;++j) cols[i][j]=v[r[j]][i];
        std::sort(cols.begin(), cols.end());
        std::string code;
        for (int j=0;j<4;++j) for (const auto& c : cols) code+=char('0'+c[j]);
        if (best.empty() || code<best) best=code;
    } while (std::next_permutation(r.begin(),r.end()));
    return best;
}
static int raw_count=0;
static std::set<std::string> blocks;
static void rows(Block& v, int r, int j, int sum, int squares, std::array<int,4> dots) {
    if (j==10) {
        if (sum || squares || std::any_of(dots.begin(), dots.begin()+r, [](int n){return n;})) return;
        if (r==3) { ++raw_count; blocks.insert(key(v)); }
        else rows(v, r+1, 0, 10, 20, {10,10,10,10});
        return;
    }
    int cap=6, min=0;
    bool tied=j>0;
    for (int i=0;i<r;++i) {
        cap-=v[i][j];
        if (j) tied &= v[i][j]==v[i][j-1];
    }
    if (tied) min=v[r][j-1];
    for (int a=min; a<=cap && a<=sum && a*a<=squares; ++a) {
        auto next=dots;
        bool ok=true;
        for (int i=0;i<r;++i) {next[i]-=a*v[i][j]; ok &= next[i]>=0;}
        if (!ok) continue;
        v[r][j]=a;
        rows(v,r,j+1,sum-a,squares-a*a,next);
    }
}

struct HashSig {
    std::size_t operator()(const Signature& s) const {
        std::size_t h=0;
        for (int x : s) h=(h ^ unsigned(x))*0x9e3779b1U + (h>>12);
        return h;
    }
};
struct Term {int n; Signature sig;};
static Domain domain(const Block& v, const Row& sums, int j) {
    // A rows are 1, v[0]-1, ..., v[3]-1.  A*A' = 10*I.
    // Let b=A*c and p=A'*b.  Then p.c=b.b and p.p=10*b.b.
    // Thus the diagonal constraint is exactly
    // sum_i ((10*c_i-p_i)^2 + [i=j]*100*c_i) = 100*target-10*b.b.
    Signature wanted{};
    wanted[0]=52-sums[j];
    int target=306;
    for (int r=0;r<4;++r) {
        wanted[r+1]=sums[j]-2-3*v[r][j];
        target-=5*v[r][j]*v[r][j];
    }
    wanted[5]=100*target;
    for (int r=0;r<5;++r) wanted[5]-=10*wanted[r]*wanted[r];
    if (wanted[5]<0) return {};
    std::array<std::vector<Term>,10> terms;
    for (int i=0;i<10;++i) {
        int p=wanted[0];
        for (int r=0;r<4;++r) p+=(v[r][i]-1)*wanted[r+1];
        for (int n=0;n*n<=target;++n) {
            Signature f{};
            f[0]=n;
            for (int r=0;r<4;++r) f[r+1]=(v[r][i]-1)*n;
            f[5]=(10*n-p)*(10*n-p)+(i==j ? 100*n : 0);
            if (f[5]<=wanted[5]) terms[i].push_back({n,f});
        }
        if (terms[i].empty()) return {};
    }
    std::unordered_multimap<Signature,std::array<int,5>,HashSig> table;
    std::array<int,5> left{};
    const auto add=[&](auto&& self,int i,Signature s)->void {
        if (i==5) { table.emplace(s,left); return; }
        for (auto [n,f]:terms[i]) if (s[5]+f[5]<=wanted[5]) {
            Signature q=s; for (int k=0;k<6;++k) q[k]+=f[k];
            left[i]=n; self(self,i+1,q);
        }
    };
    add(add,0,{});
    Domain out;
    Row c{};
    const auto match=[&](auto&& self,int i,Signature remain)->void {
        if (i==10) {
            auto [lo,hi]=table.equal_range(remain);
            for (;lo!=hi;++lo) {
                std::copy(lo->second.begin(), lo->second.end(), c.begin());
                require(std::accumulate(c.begin(),c.end(),0)==52-sums[j]);
                require(dot(c,c)+c[j]==target);
                for (int r=0;r<4;++r) require(dot(v[r],c)+3*v[r][j]==50);
                out.push_back(c);
            }
            return;
        }
        for (auto [n,f]:terms[i]) if (f[5]<=remain[5]) {
            Signature q=remain; for (int k=0;k<6;++k) q[k]-=f[k];
            c[i]=n; self(self,i+1,q);
        }
    };
    match(match,5,wanted);
    std::sort(out.begin(),out.end());
    require(std::adjacent_find(out.begin(),out.end())==out.end());
    return out;
}
static bool extend(const Domains& d, const Matrix& target, unsigned mask, Matrix& c) {
    if (!mask) return true;
    int i=-1;
    for (int k=0;k<10;++k) if ((mask>>k)&1U) {
        if (d[k].empty()) return false;
        if (i<0 || d[k].size()<d[i].size()) i=k;
    }
    mask^=(1U<<i);
    for (const auto& a:d[i]) {
        Domains next;
        bool ok=true;
        for (int j=0;j<10 && ok;++j) if ((mask>>j)&1U) {
            for (const auto& b:d[j]) if (a[j]==b[i] && dot(a,b)+a[j]==target[i][j]) next[j].push_back(b);
            if (next[j].empty()) ok=false;
        }
        if (ok) {
            c[i]=a;
            if (extend(next,target,mask,c)) return true;
        }
    }
    return false;
}
int main() {
    Block v{};
    rows(v,0,0,10,20,{10,10,10,10});
    int nlow=0, satlow=0, sat=0, empty=0, columns=0, low_columns=0;
    for (const auto& code:blocks) {
        Row sums{};
        for (int r=0;r<4;++r) for (int j=0;j<10;++j) sums[j]+=(v[r][j]=code[10*r+j]-'0');
        for (int i=0;i<4;++i) {
            require(std::accumulate(v[i].begin(),v[i].end(),0)==10);
            for (int j=0;j<4;++j) require(dot(v[i],v[j])==10+10*(i==j));
        }
        require(*std::max_element(sums.begin(),sums.end())<=6);
        const bool low=std::any_of(sums.begin(),sums.end(),[](int s){return s==1 || s==2;});
        nlow+=low;
        Domains d;
        Matrix c{}, target{};
        for (int i=0;i<10;++i) {
            d[i]=domain(v,sums,i);
            columns+=d[i].size();
            if (low) low_columns+=d[i].size();
            for (int j=0;j<10;++j) {
                target[i][j]=250+56*(i==j);
                for (int r=0;r<4;++r) target[i][j]-=5*v[r][i]*v[r][j];
            }
        }
        empty+=std::any_of(d.begin(),d.end(),[](const Domain& opts){return opts.empty();});
        const bool ok=extend(d,target,(1U<<10)-1,c);
        sat+=ok;
        satlow+=(ok && low);
        std::cout<<code<<(low?" LOW":" OTHER")<<(ok?" SAT":" UNSAT");
        if (ok) for (int i=0;i<10;++i) for (int j=0;j<10;++j) {
            require(c[i][j]==c[j][i] && dot(c[i],c[j])+c[i][j]==target[i][j]);
            std::cout<<' '<<c[i][j];
        }
        std::cout<<'\n';
    }
    std::cerr<<"row recursion outputs="<<raw_count<<" canonical="<<blocks.size()
             <<" low="<<nlow<<" satlow="<<satlow<<" sat="<<sat<<" empty="<<empty
             <<" columns="<<columns<<" low_columns="<<low_columns<<'\n';
    require(blocks.size()==159 && nlow==146 && satlow==0 && sat==13);
}
