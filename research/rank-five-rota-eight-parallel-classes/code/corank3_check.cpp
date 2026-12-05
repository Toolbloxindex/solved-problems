// Replay the positive-witness certificate, with independent orbit coverage.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Tuple = array<int,4>;
using Perm = array<int,5>;

void need(bool ok, const string &why) { if (!ok) throw runtime_error(why); }
uint64_t choose(int n, int k) {
    if (n < k) return 0;
    uint64_t v=1;
    for(int i=1;i<=k;++i) v=v*(n-i+1)/i;
    return v;
}
uint64_t index(const Tuple &q) {
    uint64_t j=0;
    for(int i=0;i<4;++i) j+=choose(q[i]+i,i+1);
    return j;
}
struct Host {
    int n, m, full;
    vector<int> bases;
    vector<Perm> bits;
    vector<vector<int>> autos, generators;
    array<int,256> rk{}, cl{}, bid{};
    explicit Host(int n_, vector<int> bs): n(n_),m(int(bs.size())),full((1<<n)-1),bases(bs) {
        bid.fill(-1);
        for(int i=0;i<m;++i) {
            const int x=bases[i];
            need(x>0 && x<=full && popcount(unsigned(x))==5 && (i==0 || x>bases[i-1]),"basis list");
            bid[x]=i;
            // Obtain independence by taking the downward closure of the basis list.
            for(int s=x;s;s=(s-1)&x) rk[s]=popcount(unsigned(s));
            Perm v{}; int k=0;
            for(int j=0;j<n;++j) if(x & (1<<j)) v[k++]=1<<j;
            bits.push_back(v);
        }
        // Basis exchange axiom, checked separately from the host generator.
        for(int x:bases) for(int y:bases) for(int d=x&~y;d;d&=d-1) {
            const int a=d&-d;
            bool ok=false;
            for(int t=y&~x;t;t&=t-1) if(bid[(x^a)|(t&-t)]>=0) {ok=true;break;}
            need(ok,"basis-exchange failure");
        }
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j)
            need(rk[(1<<i)|(1<<j)]==2,"host not simple");
        // For each nonempty mask, nonbases inherit rank from one-element deletions.
        for(int s=1;s<=full;++s) for(int x=s;x;x&=x-1)
            rk[s]=max(rk[s],rk[s^(x&-x)]);
        for(int s=0;s<=full;++s) for(int j=0;j<n;++j)
            if(rk[s]==rk[s|(1<<j)]) cl[s]|=1<<j;
        vector<int> p(n);
        iota(p.begin(),p.end(),0);
        do {
            vector<int> a;
            for(const auto &v:bits) {
                int s=0; for(int x:v) s+=1<<p[countr_zero(unsigned(x))];
                if(bid[s]<0) break;
                a.push_back(bid[s]);
            }
            if(int(a.size())==m) autos.push_back(a);
        } while(next_permutation(p.begin(),p.end()));
        sort(autos.begin(),autos.end());
        autos.erase(unique(autos.begin(),autos.end()),autos.end());
        // Find generators in the image on the bases, not the point group.
        vector<uint8_t> used(autos.size());
        vector<size_t> orbit{0}; used[0]=1;
        vector<int> image(m);
        for(size_t i=1;i<autos.size();++i) if(!used[i]) {
            generators.push_back(autos[i]);
            for(size_t j=0;j<orbit.size();++j) for(const auto &g:generators) {
                const auto &old=autos[orbit[j]];
                for(int k=0;k<m;++k) image[k]=g[old[k]];
                size_t h=lower_bound(autos.begin(),autos.end(),image)-autos.begin();
                need(h<autos.size() && autos[h]==image,"automorphism composition");
                if(!used[h]) {used[h]=1;orbit.push_back(h);}
            }
        }
    }
    uint64_t burnside() const {
        uint64_t sum=0;
        for(const auto &a:autos) {
            vector<uint8_t> marked(m);
            array<uint64_t,5> f{1,0,0,0,0};
            for(int j=0;j<m;++j) if(!marked[j]) {
                int d=0,k=j; do {marked[k]=1;k=a[k];++d;} while(k!=j);
                for(int i=d;i<=4;++i) f[i]+=f[i-d];
            }
            sum+=f[4];
        }
        need(sum%autos.size()==0,"Burnside divisibility");
        return sum/autos.size();
    }
    bool witness(const Tuple &q, const array<Perm,3> &p) const {
        array<int,5> h{};
        for(int j=0;j<5;++j) {
            const int r=bits[q[0]][j]|bits[q[1]][p[0][j]]|bits[q[2]][p[1][j]]|bits[q[3]][p[2][j]];
            if(rk[r] != 4) return false;
            h[j]=cl[r];
        }
        for(int k=0;k<5;++k) if(rk[h[k]]!=4) return false;
        for(int s=3;s<32;++s) {
            const int card=popcount(unsigned(s));
            if(card<2) continue;
            int meet=full;
            for(int j=0;j<5;++j) if(s & (1<<j)) meet &= h[j];
            if(rk[meet]>5-card) return false;
        }
        return true;
    }
    // Compute orbit minima by connected components of the labelled graph.
    // Edges are relabellings by generators; no orbit information comes from the stream.
    void mark_orbit(vector<uint8_t> &seen, const Tuple &q, vector<Tuple> &work) const {
        seen[index(q)]=1; work.assign(1,q);
        for(size_t j=0;j<work.size();++j) for(const auto &g:generators) {
            const auto &v=work[j];
            Tuple t{g[v[0]],g[v[1]],g[v[2]],g[v[3]]};
            sort(t.begin(),t.end());
            const auto k=index(t);
            if(!seen[k]) {seen[k]=1;work.push_back(t);}
        }
    }
};

int main(int argc,char **argv) try {
    need(argc==3,"usage: corank3_check HOSTS CERTIFICATE");
    ifstream hosts(argv[1]), cert(argv[2],ios::binary);
    need(bool(hosts) && bool(cert),"cannot open inputs");
    string tag; getline(cert,tag);
    need(tag=="ROTA-CORANK3-v1","magic");
    vector<Perm> perms;
    Perm p{0,1,2,3,4}; do {perms.push_back(p);} while(next_permutation(p.begin(),p.end()));
    int n,h,m, nh=0; uint64_t total=0, labelled=0;
    array<int,9> sizes{};
    while(hosts>>h) {
        need(bool(hosts>>n>>m),"partial host header");
        need(h==nh && n>=5 && n<=8 && m>=1 && uint64_t(m)<=choose(n,5),"host header");
        vector<int> b(m); for(int &x:b) need(bool(hosts>>x),"host truncation");
        ++sizes[n]; ++nh;
        Host mat(n,b);
        const uint64_t count=mat.burnside(), bound=choose(m+3,4);
        vector<Tuple> work;
        vector<uint8_t> seen(bound);
        uint64_t checked=0, weight=0;
        for(int l=0;l<m;++l) for(int k=0;k<=l;++k) for(int j=0;j<=k;++j) for(int i=0;i<=j;++i) {
            const Tuple q{i,j,k,l};
            if(seen[index(q)]) continue;
            mat.mark_orbit(seen,q,work);
            weight+=work.size();
            array<Perm,3> t{};
            for(Perm &a:t) {const int x=cert.get(); need(x>=0 && x<120,"permutation byte"); a=perms[x];}
            if (!mat.witness(q,t)) throw runtime_error("bad grid in host "+to_string(h)+" at record "+to_string(checked));
            ++checked;
        }
        need(checked==count && weight==bound,"orbit coverage");
        cout<<h<<'\t'<<n<<'\t'<<m<<'\t'<<mat.autos.size()<<'\t'<<bound<<'\t'<<checked<<'\n';
        total+=checked; labelled+=weight;
    }
    need(hosts.eof() && sizes[5]==1 && sizes[6]==4 && sizes[7]==22 && sizes[8]==217,"host coverage");
    need(cert.get()==EOF && cert.eof(),"extra certificate payload");
    cout<<"total\t"<<labelled<<'\t'<<total<<'\n';
} catch (const exception &e) { cerr<<e.what()<<'\n'; return 1; }
