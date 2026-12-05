// Read-only join of two halves of left (or right) greedy normal forms.
// Usage: stage3_join n k split factor side; factor 1..23 in S4 lex order;
// side 0: left form and split anchored on its head; 1: right form, on its tail.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <immintrin.h>
using namespace std;
using Perm = array<int,4>;
using Mat = array<int,13>;
constexpr int P=8191, Q=1000000007;
constexpr int TILE=256;
int paramP=3, paramQ=2;
int side;
int leading=-1, selected=0, twistPerm=0, best[24][24], tau[24], rank_simple[24];
bool local(int x,int y){return leading<0 || (x!=23 && y!=23 && best[x][y]<=rank_simple[selected]);}

template<int M> int mul(int a, int b) { return int(int64_t(a)*b % M); }
template<int M> int add(int a, int b) { return a+b>=M ? a+b-M:a+b; }
template<int M> int powm(int a, int n) {
    if (n<0) { a=powm<M>(a,M-2); n=-n; }
    int b=1;
    for (;n;n>>=1,a=mul<M>(a,a)) if(n&1) b=mul<M>(a,b);
    return b;
}
Mat ident() { Mat x{}; for(int i:{0,4,8,9,12}) x[i]=1; return x; }

template<int M> struct Ring {
    using Key=typename conditional<M==P,uint16_t,uint32_t>::type;
    int a, b, c, delta, d2, d4;
    Ring(int A):a(A),b(powm<M>(a,-1)),c(M-powm<M>(a,3)),
        delta(M-add<M>(mul<M>(a,a),mul<M>(b,b))),d2(add<M>(mul<M>(delta,delta),M-1)),
        d4(add<M>(mul<M>(d2,d2),M-mul<M>(delta,delta))) {
        assert(delta%M && d2%M);
    }
    Mat gen(const Mat& x,int g,bool inv,bool prepend) const {
        const int base=inv?b:a, off=inv?a:b;
        const int diag=add<M>(base,mul<M>(off,delta));
        Mat y{};
        for(int i=0;i<3;++i) for(int j=0;j<3;++j) y[3*i+j]=mul<M>(base,x[3*i+j]);
        for(int i=0;i<2;++i) for(int j=0;j<2;++j) y[9+2*i+j]=mul<M>(base,x[9+2*i+j]);
        const int h=g==1;
        if(prepend){
            for(int j=0;j<3;++j){
                int sum=0;
                if(g) sum=x[3*(g-1)+j];
                if(g<2) sum=add<M>(sum,x[3*(g+1)+j]);
                y[3*g+j]=add<M>(mul<M>(diag,x[3*g+j]),mul<M>(off,sum));
            }
            for(int j=0;j<2;++j) y[9+2*h+j]=add<M>(mul<M>(diag,x[9+2*h+j]),mul<M>(off,x[9+2*(1-h)+j]));
        }else{
            for(int i=0;i<3;++i){
                int z=mul<M>(off,x[3*i+g]);
                if(g) y[3*i+g-1]=add<M>(y[3*i+g-1],z);
                if(g<2) y[3*i+g+1]=add<M>(y[3*i+g+1],z);
                y[3*i+g]=mul<M>(diag,x[3*i+g]);
            }
            for(int i=0;i<2;++i){
                y[9+2*i+h]=mul<M>(diag,x[9+2*i+h]);
                y[9+2*i+1-h]=add<M>(y[9+2*i+1-h],mul<M>(off,x[9+2*i+h]));
            }
        }
        return y;
    }
    Mat word(Mat x,const string& w,bool prepend) const {
        for(unsigned i=0;i<w.size();++i){
            char s=w[prepend?w.size()-1-i:i];
            x=gen(x,s>='a'?s-'a':s-'1',s>='a',prepend);
        }
        return x;
    }
    int target(int w) const { return add<M>(mul<M>(delta,powm<M>(c,w)), M-mul<M>(d4,powm<M>(a,w))); }
    array<Key,14> key(const Mat& x,bool dual) const {
        array<Key,14> y{};
        for(int i=0;i<3;++i) for(int j=0;j<3;++j) y[3*i+j]=dual?mul<M>(d2,x[3*j+i]):x[3*i+j];
        for(int i=0;i<2;++i) for(int j=0;j<2;++j) y[9+2*i+j]=x[9+2*(dual?j:i)+(dual?i:j)];
        return y;
    }
    int eval(const string& w,int wr) const {
        auto x=word(ident(),w,false);
        int ans=mul<M>(d4,powm<M>(a,wr));
        for(int i:{0,4,8}) ans=add<M>(ans,mul<M>(d2,x[i]));
        for(int i:{9,12}) ans=add<M>(ans,x[i]);
        return mul<M>(ans,mul<M>(powm<M>(delta,-1),powm<M>(c,-wr)));
    }
};
struct Simple { string w; int st=0,fn=0; };
vector<Perm> perms;
Simple S[24];
int prod[24][24];
bool knot[24];
vector<int> prior[24], nextf[24];
void setup(){
    Perm p{0,1,2,3};
    do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<24;++i){
        auto& s=S[i]; auto q=perms[i];
        for(int j=0;j<3;++j){
            if(q[j]>q[j+1]) s.fn|=1<<j;
            if(find(q.begin(),q.end(),j)>find(q.begin(),q.end(),j+1)) s.st|=1<<j;
        }
        while(!is_sorted(q.begin(),q.end())) for(int j=0;j<3;++j) if(q[j]>q[j+1]){
            swap(q[j],q[j+1]); s.w+=char('1'+j); break;
        }
        reverse(s.w.begin(),s.w.end());
        int j=perms[i][0], cycle=1;
        while(j){ j=perms[i][j]; ++cycle; }
        knot[i]=cycle==4;
    }
    for(int i=0;i<24;++i) for(int j=0;j<24;++j){
        Perm q{};
        for(int z=0;z<4;++z) q[z]=perms[i][perms[j][z]];
        prod[i][j]=int(find(perms.begin(),perms.end(),q)-perms.begin());
        bool ok=(!side || leading>=0) ? !(S[j].st & ~S[i].fn) : !(S[i].fn & ~S[j].st);
        if(i && j && ok){ nextf[i].push_back(j); prior[j].push_back(i); }
    }

    for(int i=0;i<24;++i){
        auto q=perms[i];
        int rank=0;
        for(int j=0;j<24;++j) if(S[j].w.size()<S[i].w.size() ||
            (S[j].w.size()==S[i].w.size() && (side?j>i:j<i))) ++rank;
        rank_simple[i]=rank;
        for(int j=0;j<4;++j) q[j]=3-perms[i][3-j];
        tau[i]=int(find(perms.begin(),perms.end(),q)-perms.begin());
    }
    for(int x=0;x<24;++x) for(int y=0;y<24;++y){
        for(int z=0;z<24;++z) for(int u=0;u<24;++u){
            if(prod[z][u]!=x || S[z].w.size()+S[u].w.size()!=S[x].w.size()) continue;
            for(int v=0;v<24;++v) for(int w=0;w<24;++w){
                if(prod[v][w]!=y || S[v].w.size()+S[w].w.size()!=S[y].w.size()) continue;
                int d=prod[u][v];
                if(S[d].w.size()!=S[u].w.size()+S[v].w.size()) continue;
                best[x][y]=max({best[x][y],rank_simple[d],rank_simple[tau[d]]});
            }
        }
    }
}
struct Row {
    array<uint16_t,14> p;
    array<uint32_t,14> q;
    uint64_t word;
};
using Bucket=array<vector<Row>,24>;
// Least significant base-three digit is the first letter. Length supplied on exit.
uint64_t powers[42];
uint64_t simple_id[24];
string decode(uint64_t z,int n){
    string w;
    while(n--){ w+=char('1'+z%3); z/=3; }
    assert(z==0);
    return w;
}
struct Search {
    Ring<P> rp{paramP}; Ring<Q> rq{paramQ};
    Bucket groups[2];
    int splitL[2];
    bool can[24][42]{};
    string correction;
    // group 0 is the anchored side (head of left form, tail of right form).
    void visit(int set,int f,int perm,int n,Mat a,Mat b,uint64_t word){
        bool prepend=(set==0) != (side==1 && leading<0);
        if(leading>=0 && set==0 && !can[f][splitL[0]-n]) return;
        if(n==splitL[set]){
            if(leading>=0 && set==0){
                assert(f==selected);
                a=rp.word(a,correction,true); b=rq.word(b,correction,true);
                perm=prod[twistPerm][perm];
            }
            if(leading>=0 && set==1 && !local(f,leading?tau[selected]:selected)) return;
            groups[set][perm].push_back({rp.key(a,set==1),rq.key(b,set==1),word});
            return;
        }
        for(int g:prepend?prior[f]:nextf[f]){
            int len=int(S[g].w.size());
            if(n+len<=splitL[set] && local(prepend?g:f,prepend?f:g)) visit(set,g,prepend?prod[g][perm]:prod[perm][g],n+len,
                rp.word(a,S[g].w,prepend),rq.word(b,S[g].w,prepend),
                prepend ? simple_id[g]+powers[len]*word:word+powers[n]*simple_id[g]);
        }
    }
    void build(int f,int m,int n,int k){
        splitL[0]=m; splitL[1]=n-m;
        string twist;
        for(int i=0;i<2*k;++i) twist+="abacba";
        if(leading>=0){
            assert(2*k>=leading);
            correction=twist.substr(0,twist.size()-6*leading);
            twist.clear();
            can[selected][0]=true;
            for(int l=1;l<=m;++l) for(int x=1;x<23;++x) for(int g:prior[x]){
                int len=int(S[g].w.size());
                if(len<=l && local(g,x) && can[g][l-len]) can[x][l]=true;
            }
        }
        // Append/prepend the symmetric central correction at the anchored exterior.
        const bool isright=side && leading<0;
        visit(0,f,f,int(S[f].w.size()),rp.word(rp.word(ident(),twist,false),S[f].w,isright),
                 rq.word(rq.word(ident(),twist,false),S[f].w,isright),simple_id[f]);
        if(!splitL[1]) visit(1,f,0,0,ident(),ident(),0);
        else for(int g:isright?prior[f]:nextf[f]) if(int(S[g].w.size())<=splitL[1] && local(f,g))
            visit(1,g,g,int(S[g].w.size()),rp.word(ident(),S[g].w,false),
                     rq.word(ident(),S[g].w,false),simple_id[g]);
    }
};
struct Tot { uint64_t pairs=0,knots=0,hitP=0,hitPQ=0; };
struct alignas(32) Tile {
    uint32_t v[7][TILE];
    void pack(const Row* b,size_t l){
        for(size_t j=0;j<l;++j) for(int i=0;i<7;++i)
            v[i][j]=uint32_t(b[j].p[2*i])+(uint32_t(b[j].p[2*i+1])<<16);
        size_t end=(l+7)&~size_t(7);
        for(size_t j=l;j<end;++j) for(int i=0;i<7;++i) v[i][j]=0;
    }
};

// x < 2^30. Two folds modulo 8191 reduce a positive x to [1,8206],
// so the divisibility test is equality to 8191. We add P before subtracting tp.
void join(const Search& s,int tp,int tq,Tot& res,bool scalar){
    __m256i mask13=_mm256_set1_epi32(P), offset=_mm256_set1_epi32(P-tp);
    for(int i=0;i<24;++i) for(int j=0;j<24;++j){
        const auto& a=s.groups[0][i]; const auto& b=s.groups[1][j];
        res.pairs+=uint64_t(a.size())*b.size();
        if(!knot[prod[i][j]]) continue; // BA is conjugate to AB on right forms.
        res.knots+=uint64_t(a.size())*b.size();
        for(size_t from=0;from<b.size();from+=TILE){
            size_t len=min(size_t(TILE),b.size()-from);
            const Row* bb=b.data()+from;
            Tile tile;
            if(!scalar) tile.pack(bb,len);
            for(const Row& h:a){
                auto hit=[&](const Row& tail){
                    ++res.hitP;
                    uint64_t val=0;
                    for(int z=0;z<13;++z) val+=uint64_t(h.q[z])*tail.q[z];
                    if(val%Q!=unsigned(tq)) return;
                    ++res.hitPQ;
                    string sa=decode(h.word,s.splitL[0]), sb=decode(tail.word,s.splitL[1]);
                    cout<<"hit "<<((side && leading<0)?sb+sa:(leading==1?"123121":"")+sa+sb)<<endl;
                };
                if(scalar){
                    for(size_t l=0;l<len;++l){
                        unsigned v=0;
                        for(int z=0;z<13;++z) v+=unsigned(h.p[z])*bb[l].p[z];
                        if(v%P==unsigned(tp)) hit(bb[l]);
                    }
                    continue;
                }
                __m256i hh[7];
                for(int z=0;z<7;++z) hh[z]=_mm256_set1_epi32(int(unsigned(h.p[2*z])+(unsigned(h.p[2*z+1])<<16)));
                for(size_t l=0;l<len;l+=8){
                    __m256i z[7];
                    for(int u=0;u<7;++u) z[u]=_mm256_madd_epi16(hh[u],_mm256_load_si256((const __m256i*)(tile.v[u]+l)));
                    __m256i v=_mm256_add_epi32(_mm256_add_epi32(_mm256_add_epi32(z[0],z[1]),_mm256_add_epi32(z[2],z[3])),
                              _mm256_add_epi32(_mm256_add_epi32(z[4],z[5]),_mm256_add_epi32(z[6],offset)));
                    v=_mm256_add_epi32(_mm256_and_si256(v,mask13),_mm256_srli_epi32(v,13));
                    v=_mm256_add_epi32(_mm256_and_si256(v,mask13),_mm256_srli_epi32(v,13));
                    unsigned bits=unsigned(_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(v,mask13))));
                    for(;bits;bits&=bits-1){
                        size_t index=l+__builtin_ctz(bits);
                        if(index<len) hit(bb[index]);
                    }
                }
            }
        }
    }
}
int main(int argc,char** argv){
    if(argc==3 && string(argv[1])=="eval"){
        string w;
        while(getline(cin,w)){
            int wr=0;for(char c:w){if(c>='1'&&c<='3')++wr;else if(c>='a'&&c<='c')--wr;else return 2;}
            int a=stoi(argv[2]);
            cout<<Ring<P>(a).eval(w,wr)<<' '<<Ring<Q>(a).eval(w,wr)<<'\n';
        }
        return 0;
    }
    if(argc!=6 && argc!=7 && argc!=8 && argc!=9) return 2;
    int n=stoi(argv[1]), k=stoi(argv[2]), split=stoi(argv[3]), f=stoi(argv[4]);
    side=stoi(argv[5]); bool scalar=argc==7 && string(argv[6])=="scalar";
    if(side==1){ paramP=5; paramQ=7; }
    if(argc>=8){
        leading=stoi(argv[6]); selected=stoi(argv[7]); twistPerm=leading==1?23:0;
        scalar=argc==9 && string(argv[8])=="scalar";
        if(leading<0 || leading>1 || selected<1 || selected>22 || f>=23) return 2;
    }
    if(n<1 || n>41 || k<0 || k>10 || split<1 || split>n || f<1 || f>=24 || (side!=0 && side!=1)) return 2;
    setup();
    powers[0]=1;for(int i=1;i<=40;++i)powers[i]=3*powers[i-1];
    for(int i=1;i<24;++i)for(unsigned j=0;j<S[i].w.size();++j)simple_id[i]+=unsigned(S[i].w[j]-'1')*powers[j];
    Tot tot;
    const int w=n-12*k;
    if(leading>=0) n-=6*leading;
    bool skip=leading>=0 && (rank_simple[tau[selected]]>rank_simple[selected] || rank_simple[f]>rank_simple[selected]);
    for(int m=split;!skip && m<=n && m<split+int(S[f].w.size());++m){
        if(m<int(S[f].w.size())) continue;
        Search s;
        s.build(f,m,n,k);
        join(s,s.rp.target(w),s.rq.target(w),tot,scalar);
    }
    cout<<"join n="<<w+12*k<<" k="<<k<<" split="<<split<<" f="<<f<<" side="<<side<<" Ap="<<paramP<<" Aq="<<paramQ
        <<(leading>=0 ? " m="+to_string(leading)+" head="+to_string(selected) : "")
        <<" forms="<<tot.pairs<<" knots="<<tot.knots<<" hitP="<<tot.hitP<<" hitPQ="<<tot.hitPQ<<'\n';
}
