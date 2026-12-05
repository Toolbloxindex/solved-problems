// Produce witnesses for rank-five matroids on at most eight support points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using P = array<int, 5>;
using Q = array<int, 4>;
using G = array<int, 8>;
struct Choice { array<int,4> u; int h; };

struct Host {
    int n, m, full;
    vector<int> bs;
    vector<P> rows, perm;
    vector<vector<int>> gen;
    array<int,256> rank{}, flat{}, id{};
    int comb[61][5]{};
    vector<uint8_t> seen;
    vector<Q> queue;
    explicit Host(int nn, vector<int> b): n(nn), m(int(b.size())), full((1 << n)-1), bs(b) {
        id.fill(-1);
        for (int i=0;i<m;++i) {
            int mask=bs[i]; id[mask]=i;
            P p{}; int k=0;
            for (int j=0;j<n;++j) if (mask>>j&1) p[k++]=1<<j;
            rows.push_back(p);
        }
        for (int s=0;s<=full;++s) {
            for (int x: bs) rank[s]=max(rank[s],popcount(unsigned(s&x)));
        }
        for (int s=0;s<=full;++s) for (int j=0;j<n;++j)
            if (rank[s | (1<<j)]==rank[s]) flat[s]|=1<<j;
        P p{0,1,2,3,4}; do { perm.push_back(p); } while(next_permutation(p.begin(),p.end()));
        G g{}; iota(g.begin(),g.end(),0);
        set<G> group{g}; vector<G> members{g}, gens;
        do {
            if (group.count(g)) continue;
            vector<int> a;
            for (const P &row: rows) {
                int q=0;
                for (int x:row) q|=1<<g[countr_zero(unsigned(x))];
                if (id[q]<0) break;
                a.push_back(id[q]);
            }
            if (int(a.size())!=m) continue;
            gen.push_back(a); gens.push_back(g);
            for (size_t z=0;z<members.size();++z) for (const G &h:gens) {
                G w{};
                for (int j=0;j<8;++j) w[j]=h[members[z][j]];
                if (group.insert(w).second) members.push_back(w);
            }
        } while (next_permutation(g.begin(),g.begin()+n));
        for (int i=0;i<61;++i) {
            comb[i][0]=1;
            if(i) for(int j=1;j<5;++j) comb[i][j]=comb[i-1][j]+comb[i-1][j-1];
        }
        seen.resize(comb[m+3][4]);
    }
    int key(const Q &q) const { return comb[q[0]][1]+comb[q[1]+1][2]+comb[q[2]+2][3]+comb[q[3]+3][4]; }
    void mark(const Q &q) {
        queue.assign(1,q); seen[key(q)]=1;
        for(size_t i=0;i<queue.size();++i) for(const auto &a:gen) {
            Q w{}; for(int j=0;j<4;++j) w[j]=a[queue[i][j]];
            sort(w.begin(),w.end());
            int k=key(w);
            if(!seen[k]) { seen[k]=1; queue.push_back(w); }
        }
    }

    array<vector<Choice>,5> opts;
    array<P,3> grid{};
    array<int,32> meet{};
    bool search(int k, int u, int v, int w) {
        if (k==5) return true;
        const int bit=1<<k;
        for (const Choice &c:opts[k]) {
            if ((u & c.u[1]) || (v & c.u[2]) || (w & c.u[3])) continue;
            bool pass=true;
            for(int s=1;s<bit;++s) {
                const int z=meet[s]&c.h;
                if(rank[z]>4-popcount(unsigned(s))) { pass=false; break; }
                meet[s|bit]=z;
            }
            if (!pass) continue;
            meet[bit]=c.h;
            if (search(k+1,u|c.u[1],v|c.u[2],w|c.u[3])) {
                for(int r=1;r<4;++r) grid[r-1][k]=countr_zero(unsigned(c.u[r]));
                return true;
            }
        }
        return false;
    }
    bool witness(const Q &q, ostream &out) {
        for (int i=0;i<5;++i) {
            auto &cs=opts[i]; cs.clear();
            auto try_col=[&](int j,int k,int l) {
                int s=rows[q[0]][i] | rows[q[1]][j] | rows[q[2]][k] | rows[q[3]][l];
                if (rank[s]==4) cs.push_back({{1<<i,1<<j,1<<k,1<<l},flat[s]});
            };
            // Prefer a cyclic arrangement when rows look similar.
            for(int a=0;a<5;++a) for(int b=0;b<5;++b) for(int c=0;c<5;++c)
                try_col((i+1+a)%5,(i+2+b)%5,(i+3+c)%5);
        }
        if (!search(0,0,0,0)) return false;
        for(const P &p:grid) out.put(char(lower_bound(perm.begin(),perm.end(),p)-perm.begin()));
        return true;
    }
};

int main(int argc, char**argv) try {
    if (argc!=3) throw runtime_error("usage: corank3_generate HOSTS OUTPUT");
    ifstream in(argv[1]); ofstream out(argv[2],ios::binary);
    if(!in || !out) throw runtime_error("cannot open files");
    out << "ROTA-CORANK3-v1\n";
    uint64_t total=0, raw=0;
    int h,n,m;
    while(in>>h>>n>>m) {
        vector<int> b(m); for(int &x:b) if(!(in>>x)) throw runtime_error("truncated hosts");
        Host H(n,b);
        int count=0;
        for(int d=0;d<m;++d) for(int c=0;c<=d;++c) for(int j=0;j<=c;++j) for(int i=0;i<=j;++i) {
            const Q q{i,j,c,d};
            if(H.seen[H.key(q)]) continue;
            H.mark(q);
            if(!H.witness(q,out)) {
                cerr<<"no universal witness host="<<h<<" bases="<<b[i]<<','<<b[j]<<','<<b[c]<<','<<b[d]<<'\n';
                return 2;
            }
            ++count;
        }
        total+=count; raw+=H.seen.size();
        cout<<h<<'\t'<<n<<'\t'<<m<<'\t'<<H.gen.size()<<'\t'<<H.seen.size()<<'\t'<<count<<'\n'<<flush;
    }
    if(!out) throw runtime_error("write error");
    cout<<"total\t"<<raw<<'\t'<<total<<'\n';
} catch (const exception &e) { cerr<<e.what()<<'\n'; return 1; }
