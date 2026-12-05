// Exact PSL_2(q) local enumeration. No nonstandard runtime dependencies.
// Input q (odd prime power, 3 <= q <= 257).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Mat = array<int,4>;
using Sub = vector<Mat>;  // sorted subset
int part2(int n) { return n & -n; }
struct Field {
    int q, p, e;
    vector<int> f, plus, times, neg, inv;
    Field(int n): q(n), p(n), e(0), plus(n*n), times(n*n), neg(n), inv(n) {
        for (int i=2;i*i<=q;++i) if (q%i==0) {p=i;break;}
        int z=q; while (z%p==0) {z/=p;++e;} if (z!=1) throw runtime_error("not a prime power");
        if (e>1) {
            for (int k=1;k<q;++k) {
                f=digits(k,e); f.push_back(1); if (!f[0]) continue;
                bool good=true;
                for (int d=1, base=p;d<=e/2 && good;++d,base*=p)
                    for (int a=0;a<base && good;++a) {
                        auto g=digits(a,d); g.push_back(1);
                        auto r=f; reduce(r,g);
                        if (all_of(r.begin(),r.end(),[](int v){return v==0;})) good=false;
                    }
                if (good) break;
                f.clear();
            }
            assert(!f.empty());
        }
        for (int a=0;a<q;++a) for (int b=0;b<q;++b) {
            auto A=digits(a,e), B=digits(b,e);
            vector<int> C(e), D(2*e-1);
            for (int i=0;i<e;++i) {C[i]=(A[i]+B[i])%p; for (int j=0;j<e;++j) D[i+j]=(D[i+j]+A[i]*B[j])%p;}
            if (e>1) reduce(D,f);
            plus[a*q+b]=encode(C); times[a*q+b]=encode(D);
            if (!plus[a*q+b]) neg[a]=b;
            if (times[a*q+b]==1) inv[a]=b;
        }
        for (int a=1;a<q;++a) assert(inv[a]);
    }
    vector<int> digits(int a,int d) const { vector<int> v(d); for(auto &x:v) {x=a%p;a/=p;} return v; }
    int encode(const vector<int>& v) const {int a=0;for(auto i=v.rbegin();i!=v.rend();++i) a=a*p+*i;return a;}
    void reduce(vector<int>& r,const vector<int>& g) const {
        int d=int(g.size())-1;
        for(int i=int(r.size())-1;i>=d;--i) {int a=r[i];for(int j=0;j<=d;++j) r[i-d+j]=(r[i-d+j]+(p-a)*g[j])%p;}
        r.resize(d);
    }
    int add(int a,int b) const{return plus[a*q+b];}
    int mul(int a,int b) const{return times[a*q+b];}
    int sub(int a,int b) const{return add(a,neg[b]);}
};
struct Group {
    Field F;
    const Mat id{1,0,0,1};
    Sub all;
    explicit Group(int q):F(q){
        size_t card=size_t(q)*(q*q-1)/2; all.reserve(card);
        for(int a=0;a<q;++a) for(int c=0;c<q;++c) {
            if((!a && !c) || pair(a,c)>pair(F.neg[a],F.neg[c])) continue;
            for(int x=0;x<q;++x) {
                int d=c?x:F.inv[a], b=c?F.mul(F.sub(F.mul(a,d),1),F.inv[c]):x;
                assert(F.sub(F.mul(a,d),F.mul(b,c))==1);
                all.push_back(canon({a,b,c,d}));
            }
        }
        assert(all.size()==card);
    }
    Mat canon(Mat a) const { Mat b{F.neg[a[0]],F.neg[a[1]],F.neg[a[2]],F.neg[a[3]]};return min(a,b); }
    Mat inv(Mat a) const {return canon({a[3],F.neg[a[1]],F.neg[a[2]],a[0]});}
    Mat mul(const Mat& x,const Mat& y) const {
        Mat z;
        for(int i=0;i<2;++i) for(int j=0;j<2;++j)
           z[2*i+j]=F.add(F.mul(x[2*i],y[j]),F.mul(x[2*i+1],y[2+j]));
        return canon(z);
    }
    bool has(const Sub& s,const Mat& g) const{return binary_search(s.begin(),s.end(),g);}
    bool conjugates(const Sub& x,const Mat& g,const Mat& gi,const Sub& y) const {
        if(x.size()!=y.size())return false;
        for(auto &u:x) if(!has(y,mul(mul(g,u),gi)))return false;
        return true;
    }
    Sub generate(const Sub& s,const Mat& g) const {
        set<Mat> seen(s.begin(),s.end()); Sub todo=s;
        for(size_t i=0;i<todo.size();++i) {
            auto h=todo[i];
            auto step=[&](const Mat& x){auto u=mul(h,x);if(seen.insert(u).second)todo.push_back(u);};
            step(g); for(const auto& x:s) step(x);
        }
        return Sub(seen.begin(),seen.end());
    }
    Sub sylow() const {
        Sub s{id}; const size_t target=part2(int(all.size()));
        while(s.size()!=target) {
            bool ok=false;
            for(const auto& g:all) if(!has(s,g) && has(s,mul(g,g)) && conjugates(s,g,inv(g),s)) {
                auto larger=generate(s,g); assert(larger.size()==2*s.size()); s=larger;ok=true;break;
            }
            assert(ok);
        }
        return s;
    }
    set<Sub> subgroups(const Sub& s) const {
        set<Sub> seen{Sub{id}}; vector<Sub> todo{Sub{id}};
        for(size_t i=0;i<todo.size();++i) {
            auto h=todo[i];
            for(const auto& g:s) if(!has(h,g)) {auto whole=generate(h,g);if(seen.insert(whole).second) todo.push_back(whole);}
        }
        return seen;
    }
    void run() const {
        auto s=sylow(); auto subs=subgroups(s); vector<Sub> reps; vector<int> weights;
        cout<<"q="<<F.q<<" |G|="<<all.size()<<" |S|="<<s.size()<<" subgroups_of_S="<<subs.size()<<'\n';
        for(const auto& h:subs) {
            bool duplicate=false;
            for(const auto& r:reps) if(r.size()==h.size()) {
                for(const auto& g:all) if(conjugates(h,g,inv(g),r)) {duplicate=true;break;}
                if(duplicate) break;
            }
            if(duplicate) continue;
            reps.push_back(h); Sub c,n; int z=0;
            auto centralizes=[&](const Mat& g){for(const auto& x:h)if(mul(g,x)!=mul(x,g))return false;return true;};
            for(const auto& x:h) if(centralizes(x))++z;
            for(const auto& g:all) {
                if(centralizes(g)) {c.push_back(g);n.push_back(g);}
                else if(conjugates(h,g,inv(g),h))n.push_back(g);
            }
            assert(z>0 && c.size()%z==0 && n.size()%(h.size()*c.size()/z)==0);
            const int kernel=int(c.size()/z), outer=int(n.size()/(h.size()*kernel));
            vector<int> d;
            if(kernel%2) {
                if(outer==1) d={1};
                else if(outer==3) d={1,1,1};
                else if(outer==6) {
                    // Check nonabelian: [g,u] outside PC for some g,u in N. In order 6 this certifies S3.
                    set<Mat> pc; for(auto &v:h)for(auto &w:c)pc.insert(mul(v,w));
                    bool nonab=false;
                    for(auto &g:n) {for(auto &u:n) if(!pc.count(mul(mul(mul(g,u),inv(g)),inv(u)))) {nonab=true;break;}if(nonab)break;}
                    assert(nonab); d={2};
                } else if(part2(outer)!=outer) throw runtime_error("unexpected centric quotient");
            }
            cout<<" P="<<h.size()<<" Z="<<z<<" C="<<c.size()<<" N="<<n.size()<<" K="<<kernel<<" Out="<<outer<<" W=";
            for(int a:d) {cout<<a<<',';weights.push_back(a);}cout<<" generatorset=";
            for(auto &g:h)cout<<'['<<g[0]<<','<<g[1]<<','<<g[2]<<','<<g[3]<<']';
            cout<<'\n';
        }
        sort(weights.begin(),weights.end());
        cout<<" reps="<<reps.size()<<" sorted_W=";for(int a:weights)cout<<a<<',';cout<<'\n';
    }
};
int main(int argc,char** argv){
    for(int i=1;i<argc;++i) {int q=stoi(argv[i]);if(q<3||q>257||q%2==0)throw runtime_error("q out of range");Group(q).run();}
}
