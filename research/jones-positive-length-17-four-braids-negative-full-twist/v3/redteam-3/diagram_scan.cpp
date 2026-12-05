// Independent Stage 3 check: full planar pairings rather than character blocks.
// Jobs partition just BEFORE the first factor taking accumulated length >= 21.
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;
template<int N> using Pairing=array<int,N>;
using Perm=array<int,4>;
using D=Pairing<8>;
struct Wire {
    int p[12];
    Wire(){ for(int i=0;i<12;++i)p[i]=i; }
    int root(int a){ while(a!=p[a])a=p[a]; return a; }
    void link(int a,int b){ p[root(a)]=root(b); }
};
vector<D> diagrams;
map<D,int> diagramId;
void pairings(D d){
    auto it=find(d.begin(),d.end(),-1);
    if(it==d.end()){
        // Boundary order along the rectangle: top left to right, bottom right to left.
        int order[]={0,1,2,3,7,6,5,4}, pos[8];
        for(int i=0;i<8;++i)pos[order[i]]=i;
        for(int a=0;a<8;++a)for(int b=a+1;b<8;++b)
            if(a<pos[d[order[a]]] && b<pos[d[order[b]]] && b<pos[d[order[a]]] && pos[d[order[a]]]<pos[d[order[b]]])return;
        diagramId[d]=int(diagrams.size()); diagrams.push_back(d); return;
    }
    int a=int(it-d.begin());
    for(int b=a+1;b<8;++b)if(d[b]<0){d[a]=b;d[b]=a;pairings(d);d[b]=-1;}
}
pair<int,int> stack_diagrams(const D& a,const D& b){
    Wire w;
    for(int i=0;i<8;++i){w.link(i,a[i]);w.link(i+4,b[i]+4);}
    bool outer[12]={}; D end{};
    for(int i=0;i<8;++i){
        int x=i<4?i:i+4; outer[w.root(x)]=true;
        int n=0;
        for(int j=0;j<8;++j)if(j!=i && w.root(x)==w.root(j<4?j:j+4)){++n;end[i]=j;}
        assert(n==1);
    }
    int loops=0; for(int i=4;i<8;++i) if(w.root(i)==i && !outer[i])++loops;
    return {diagramId.at(end),loops};
}
int cl(const D& d){
    Wire w;
    for(int i=0;i<8;++i)w.link(i,d[i]);
    for(int i=0;i<4;++i)w.link(i,i+4);
    int result=0;for(int i=0;i<8;++i)if(w.root(i)==i)++result;
    return result;
}
int idD, clos[14], gram[14][14]; pair<int,int> rightE[3][14];
void setup_planar(){
    D d; d.fill(-1); pairings(d); assert(diagrams.size()==14);
    for(int i=0;i<8;++i)d[i]=i^4;
    idD=diagramId.at(d);
    for(int i=0;i<14;++i){
        clos[i]=cl(diagrams[i]);
        for(int j=0;j<14;++j){auto [k,l]=stack_diagrams(diagrams[i],diagrams[j]);gram[i][j]=l+cl(diagrams[k]);assert(gram[i][j]<=4);}
        for(int g=0;g<3;++g){auto e=d;e[g]=g+1;e[g+1]=g;e[g+4]=g+5;e[g+5]=g+4;rightE[g][i]=stack_diagrams(diagrams[i],e);}
    }
}
constexpr int P=8191,Q=1000000007, A1=11,A2=13,CUT=21,TILE=128;
using V=array<uint32_t,14>;
template<unsigned M> struct Bracket {
    unsigned a,b,delta,p[5],coeff[2][2];
    unsigned power(unsigned x,int n){
        if(n<0){x=power(x,int(M)-2);n=-n;}
        unsigned r=1;while(n){if(n&1)r=u64(r)*x%M;x=u64(x)*x%M;n>>=1;}return r;
    }
    explicit Bracket(unsigned A){
        a=A;b=power(a,-1);delta=M-(u64(a)*a+u64(b)*b)%M;
        assert(delta>0 && delta<M);
        p[0]=1;for(int i=1;i<5;++i)p[i]=u64(p[i-1])*delta%M;
        coeff[0][0]=b;coeff[0][1]=u64(b)*delta%M;
        coeff[1][0]=a;coeff[1][1]=u64(a)*delta%M;
    }
    V apply(V x,const string& w){
        for(char c:w){
            bool neg=c>='a'; int g=neg?c-'a':c-'1'; V y{};
            for(int i=0;i<14;++i)y[i]=u64(x[i])*(neg?b:a)%M;
            for(int i=0;i<14;++i){
                auto [k,l]=rightE[g][i];
                assert(l==0 || l==1);
                y[k]+=u64(x[i])*coeff[neg][l]%M;
                if(y[k]>=M)y[k]-=M;
            }
            x=y;
        }
        return x;
    }
    V dual(const V& x){
        V r{};for(int i=0;i<14;++i){
            unsigned sums[5]={};
            for(int j=0;j<14;++j){auto& v=sums[gram[i][j]];v+=x[j];if(v>=M)v-=M;}
            u64 u=0;for(int j=1;j<5;++j)u+=u64(sums[j])*p[j];r[i]=u%M;
        }
        return r;
    }
    unsigned target(int w){return u64(delta)*power(M-power(a,3),w)%M;}
    unsigned eval(const string& w){
        V z{};z[idD]=1; V r=apply(z,w); u64 a0=0;
        for(int i=0;i<14;++i)a0+=u64(r[i])*p[clos[i]];
        int wr=0;for(char c:w)wr+=c>='a'?-1:1;
        return (a0%M)*power(target(wr),-1)%M;
    }
};
map<Perm,int> ids;
vector<Perm> per;
vector<string> simple_spellings[24];
string spell[24];
int length[24], mult[24][24], flip[24], upper[24][24], FULL, ONE;
bool four[24], greedy[24][24];
Perm trace(const string& w){Perm p{0,1,2,3}; for(char c:w){int i=c-'1';swap(p[i],p[i+1]);} return p;}
bool simple(const string& w){
    Perm p{0,1,2,3};bool met[4][4]={};
    for(char c:w){int i=c-'1',a=min(p[i],p[i+1]),b=max(p[i],p[i+1]);if(met[a][b])return false;met[a][b]=true;swap(p[i],p[i+1]);}
    return true;
}
void words(string w){
    if(!simple(w))return;
    simple_spellings[ids.at(trace(w))].push_back(w);
    for(char c:string("123"))words(w+c);
}
int score(int s){return 24*length[s]+s;}
void setup_braids(){
    Perm p{0,1,2,3};do{ids[p]=int(per.size());per.push_back(p);}while(next_permutation(p.begin(),p.end()));
    ONE=ids.at(trace(""));FULL=ids.at(trace("123121"));assert(ONE==0 && FULL==23);
    words("");
    for(int i=0;i<24;++i){
        auto& w=simple_spellings[i];assert(!w.empty());spell[i]=w[0];length[i]=int(w[0].size());
        for(auto& v:w)assert(v.size()==w[0].size());
        auto t=spell[i];for(char& c:t)c=char('1'+'3'-c);flip[i]=ids.at(trace(t));
        int steps=1;for(int a=per[i][0];a!=0;a=per[i][a])++steps;four[i]=steps==4;
    }
    for(int i=0;i<24;++i)for(int j=0;j<24;++j){
        mult[i][j]=ids.at(trace(spell[i]+spell[j]));
        unsigned starts=0,finishes=0;
        for(auto& w:simple_spellings[i])if(!w.empty())finishes|=1U<<(w.back()-'1');
        for(auto& w:simple_spellings[j])if(!w.empty())starts|=1U<<(w.front()-'1');
        greedy[i][j]=!(starts&~finishes);
        array<bool,24> ends{},begins{};
        // Use every literal simple spelling, not a Coxeter length-additivity table.
        for(auto& w:simple_spellings[i])for(size_t l=0;l<=w.size();++l)ends[ids.at(trace(w.substr(l)))]=true;
        for(auto& w:simple_spellings[j])for(size_t l=0;l<=w.size();++l)begins[ids.at(trace(w.substr(0,l)))]=true;
        for(int a=0;a<24;++a)if(ends[a])for(int b=0;b<24;++b)if(begins[b] && simple(spell[a]+spell[b])){
            int x=mult[a][b];upper[i][j]=max({upper[i][j],score(x),score(flip[x])});
        }
    }
}
struct State{V a,b;};
struct Row {array<uint16_t,14> p;V q;};
using Buckets=array<vector<Row>,24>;
struct Counters{u64 count=0,knot=0,pass1=0,pass2=0;};
struct Scan {
    Bracket<P> small{A1};Bracket<Q> large{A2};
    array<Buckets,24> before;
    Buckets after;
    int n,m,s,h,k,w,left,right;
    int t1,t2;
    bool ok[24][24]={}, seam[24]={};
    Counters totals;
    Scan(int N,int K,int M,int S,int H):n(N),m(M),s(S),h(H),k(K),w(N-12*K){
        for(int i=1;i<23;++i){
            seam[i]=upper[i][m?flip[s]:s]<=score(s);
            for(int j=1;j<23;++j)ok[i][j]=greedy[i][j] && upper[i][j]<=score(s);
        }
        t1=small.target(w);t2=large.target(w);
    }
    State append(const State& x,const string& f){return {small.apply(x.a,f),large.apply(x.b,f)};}
    void walk(bool prefix, int last,int perm,int rest,const State& x){
        if(rest==0){
            if(prefix && !ok[last][h])return;
            if(!prefix && !seam[last])return;
            Row r;
            if(prefix){copy(x.a.begin(),x.a.end(),r.p.begin());r.q=x.b;before[last][perm].push_back(r);}
            else {auto a=small.dual(x.a);copy(a.begin(),a.end(),r.p.begin());r.q=large.dual(x.b);after[perm].push_back(r);}
            return;
        }
        for(int j=1;j<23;++j)if(ok[last][j] && length[j]<=rest)
            walk(prefix,j,mult[perm][j],rest-length[j],append(x,spell[j]));
    }
    void pairing(bool scalar){
        alignas(32) int block[7][TILE];
        const auto mask=_mm256_set1_epi32(P), bias=_mm256_set1_epi32(P-t1);
        for(int j=0;j<24;++j){
            auto& v=after[j];
            for(int g=1;g<23;++g)if(ok[g][h])for(int i=0;i<24;++i){
                u64 nn=u64(before[g][i].size())*v.size();totals.count+=nn;
                if(four[mult[i][j]])totals.knot+=nn;
            }
            for(size_t off=0;off<v.size();off+=TILE){
                size_t len=min<size_t>(TILE,v.size()-off),rnd=(len+7)&~size_t(7);
                auto a=v.data()+off;
                if(!scalar){
                    for(size_t z=0;z<len;++z)for(int i=0;i<7;++i)block[i][z]=a[z].p[i]+(uint32_t(a[z].p[i+7])<<16);
                    for(int i=0;i<7;++i)fill(block[i]+len,block[i]+rnd,0);
                }
                for(int g=1;g<23;++g)if(ok[g][h])for(int i=0;i<24;++i)if(four[mult[i][j]])for(auto& x:before[g][i]){
                    auto hit=[&](size_t pos){
                        ++totals.pass1;u64 val=0;
                        for(int q=0;q<14;++q)val+=u64(x.q[q])*a[pos].q[q];
                        if(val%Q==unsigned(t2))++totals.pass2;
                    };
                    if(scalar){
                        for(size_t z=0;z<len;++z){unsigned val=0;for(int q=0;q<14;++q)val+=unsigned(x.p[q])*a[z].p[q];if(val%P==unsigned(t1))hit(z);}
                        continue;
                    }
                    __m256i broadcast[7];
                    for(int u=0;u<7;++u)broadcast[u]=_mm256_set1_epi32(x.p[u]+(uint32_t(x.p[u+7])<<16));
                    // Independent fold expression: reduce three times, then compare to P.
                    for(size_t z=0;z<rnd;z+=8){
                        auto r=bias;
                        for(int t=0;t<7;++t)r=_mm256_add_epi32(r,_mm256_madd_epi16(broadcast[t],_mm256_load_si256(reinterpret_cast<const __m256i*>(block[t]+z))));
                        for(int t=0;t<3;++t)r=_mm256_add_epi32(_mm256_srli_epi32(r,13),_mm256_and_si256(r,mask));
                        unsigned bits=_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(r,mask)));
                        while(bits){auto pos=z+__builtin_ctz(bits);if(pos<len)hit(pos);bits&=bits-1;}
                    }
                }
            }
        }
    }
    Counters run(int cut,bool scalar){
        assert(n<=41 && m>=0 && m<=1 && 2*k>=m && s>0 && s<23 && h>0 && h<23 && cut>5);
        if(score(flip[s])>score(s) || score(h)>score(s))return totals;
        State unit{};unit.a[idD]=unit.b[idD]=1;
        string tw;for(int i=0;i<2*k-m;++i)tw+="abacba";
        auto start=append(unit,tw+spell[s]);
        auto tail=append(unit,spell[h]);
        int residual=n-6*m;
        for(left=cut-length[h];left<cut;++left){
            right=residual-left;
            if(left<length[s] || right<length[h])continue;
            walk(true,s,mult[m?FULL:ONE][s],left-length[s],start);
            walk(false,h,h,right-length[h],tail);
            pairing(scalar);
            for(auto& gg:before)for(auto& bucket:gg)bucket.clear();
            for(auto& bucket:after)bucket.clear();
        }
        return totals;
    }
};
int main(int argc,char** argv){
    setup_planar();
    if(argc==2 && string(argv[1])=="eval"){
        Bracket<P> b1(A1);Bracket<Q> b2(A2);string w;
        while(getline(cin,w))cout<<b1.eval(w)<<' '<<b2.eval(w)<<'\n';
        return 0;
    }
    assert(argc==6 || argc==7 || argc==8);
    setup_braids();
    int n=atoi(argv[1]),k=atoi(argv[2]),m=atoi(argv[3]),s=atoi(argv[4]),h=atoi(argv[5]),cut=argc>=7?atoi(argv[6]):CUT;
    auto r=Scan(n,k,m,s,h).run(cut,argc==8);
    cout<<n<<' '<<k<<' '<<m<<' '<<s<<' '<<h<<' '<<cut<<' '<<r.count<<' '<<r.knot<<' '<<r.pass1<<' '<<r.pass2<<'\n';
}
