// Exhaustive word scan, via planar TL_4 matchings over F_P. C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int P=1000000007, N=4, D=14;
using Match=array<int,2*N>; using Vec=array<int,D>; using Perm=array<int,N>;
int add(int a,int b){int c=a+b; return c>=P?c-P:c;}
int mul(int a,int b){return int(int64_t(a)*b%P);}
int pw(int a,int n){int r=1; for(;n;n/=2,a=mul(a,a)) if(n%2) r=mul(r,a); return r;}
const int A=2, ai=pw(A,P-2), delta=P-add(mul(A,A),mul(ai,ai));
struct DSU{
    array<int,3*N> p{}; DSU(){iota(p.begin(),p.end(),0);}
    int root(int i){return p[i]==i?i:p[i]=root(p[i]);}
    void join(int i,int j){p[root(i)]=root(j);}
};
Match id(){Match t{}; for(int i=0;i<2*N;i++) t[i]=(i+N)%(2*N); return t;}
Match e(int i){Match t=id(); t[i]=i+1; t[i+1]=i; t[N+i]=N+i+1; t[N+i+1]=N+i; return t;}
pair<Match,int> stack(const Match& a,const Match& b){
    DSU d; for(int i=0;i<2*N;i++){d.join(i,a[i]); d.join(N+i,N+b[i]);}
    constexpr array<int,2*N> out={0,1,2,3,8,9,10,11};
    Match r{}; array<bool,3*N> seen{};
    for(int i=0;i<2*N;i++){
        seen[d.root(out[i])]=true;
        int count=0;
        for(int j=0;j<2*N;j++) if(i!=j && d.root(out[i])==d.root(out[j])) {r[i]=j;count++;}
        assert(count==1);
    }
    int loops=0; for(int i=N;i<2*N;i++){int j=d.root(i); if(!seen[j]){seen[j]=true; loops++;}}
    return {r,loops};
}
vector<Match> basis{id()}; vector<Perm> perms;
int nextd[3][D], nextp[24][3], loop[3][D], trace[D]; bool knot[24];
void init(){
    for(size_t i=0;i<basis.size();i++) for(int j=0;j<3;j++){
        auto [m,l]=stack(basis[i],e(j)); auto it=find(basis.begin(),basis.end(),m);
        int idx=int(it-basis.begin()); if(it==basis.end()) basis.push_back(m);
        assert(i<D && l<=1); nextd[j][i]=idx; loop[j][i]=l;
    }
    assert(basis.size()==D);
    for(int j=0;j<D;j++){
        DSU d; for(int i=0;i<2*N;i++) d.join(i,basis[j][i]);
        for(int i=0;i<N;i++) d.join(i,N+i);
        int c=0; for(int i=0;i<2*N;i++) if(d.root(i)==i)c++;
        trace[j]=pw(delta,c-1);
    }
    Perm p{0,1,2,3}; do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<24;i++){
        p=perms[i]; int v=p[0], orbit=1; while(v!=0) {v=p[v];orbit++;} knot[i]=orbit==N;
        for(int j=0;j<3;j++){
            p=perms[i]; swap(p[j],p[j+1]); nextp[i][j]=int(find(perms.begin(),perms.end(),p)-perms.begin());
        }
    }
}
Vec append(const Vec& v, int g, bool pos){
    Vec r{}; int a=pos?A:ai,b=pos?ai:A;
    // For positive generator A=2 and a_i=(P+1)/2: multiply by 2 / divide by 2 cheaply.
    for(int i=0;i<D;i++) r[i]=(a==2?add(v[i],v[i]):(v[i]+((v[i]&1)?P:0))/2);
    for(int i=0;i<D;i++){
        int val=loop[g][i]?mul(v[i],mul(b,delta)):
            (b==2?add(v[i],v[i]):(v[i]+((v[i]&1)?P:0))/2);
        int j=nextd[g][i]; r[j]=add(r[j],val);
    }
    return r;
}
int close(const Vec& v){int ans=0; for(int i=0;i<D;i++) ans=add(ans,mul(v[i],trace[i])); return ans;}
Vec identity(){Vec v{}; v[0]=1; return v;}
constexpr array<int,6> half{0,1,2,0,1,0}; // 123121, the standard half twist.
Vec untwist(Vec v,int k){for(int i=0;i<2*k;i++) for(auto j=half.rbegin();j!=half.rend();j++) v=append(v,*j,false); return v;}
uint64_t leaves=0, knots=0, survivors=0;
void visit(const Vec& v,int perm,int n,uint64_t code,int target){
    if(!n){
        ++leaves;
        if(knot[perm]){
            ++knots;
            if(close(v)==target){
                ++survivors;
                cout<<"hit "<<code<<"\n"; // base 3, digits 0,1,2 -> generators 1,2,3; left-pad to length
            }
        }
        return;
    }
    for(int g=0;g<3;g++) visit(append(v,g,true),nextp[perm][g],n-1,3*code+g,target);
}
// FKM prefix recursion: enumerate lexicographically least cyclic rotations.
// Forbid cyclic 31 (commute each run of {1,3} between letters 2).
array<int,30> digits{};
void necklace(const Vec& v,int perm,int t,int period,int n,uint64_t code,int target,const string& prefix){
    if(t==n+1){
        if(n%period==0 && !(digits[n]==2 && digits[1]==0)) visit(v,perm,0,code,target);
        return;
    }
    int start=digits[t-period];
    for(int g=start;g<3;g++){
        if(t<=int(prefix.size()) && prefix[t-1]-'1'!=g) continue;
        if(t>1 && digits[t-1]==2 && g==0) continue;
        digits[t]=g;
        necklace(append(v,g,true),nextp[perm][g],t+1,g==start?period:t,n,3*code+g,target,prefix);
    }
}
int main(int argc,char** argv){
    if(argc==2 && string(argv[1])=="eval"){
        init(); string word;
        while(getline(cin,word)){
            auto v=identity(); int w=0;
            for(char c:word){bool pos=c>='1'&&c<='3'; int g=pos?c-'1':c-'a';
                if(g<0||g>2)return 2;
                v=append(v,g,pos); w+=pos?1:-1;
            }
            cout<<mul(close(v),pw(w<=0?P-8:P-pw(8,P-2),abs(w)))<<"\n";
        }
        return 0;
    }
    if(argc>=4 && argc<=5 && string(argv[1])=="neck"){
        init(); int n=stoi(argv[2]),k=stoi(argv[3]),w=n-12*k;
        string prefix=argc==5?argv[4]:"";
        if(n<1||n>29||k<0||k>3||prefix.size()>size_t(n)||prefix.find_first_not_of("123")!=string::npos) return 2;
        int target=pw(w>=0?P-8:P-pw(8,P-2),abs(w));
        necklace(untwist(identity(),k),0,1,1,n,0,target,prefix);
        cout<<"neck n="<<n<<" k="<<k<<" prefix="<<prefix<<" W="<<w<<" representatives="<<leaves
            <<" knot_words="<<knots<<" hits="<<survivors<<"\n";
        return 0;
    }
    if(argc<3 || argc>4) return 2;
    int n=atoi(argv[1]),k=atoi(argv[2]);
    if(n<0 || n>19 || k<0 || k>3) return 2;
    init(); auto v=untwist(identity(),k); int perm=0, w=n-12*k;
    // Sanity: 123 closes to unknot and positive inverse half twist cancels.
    auto z=identity(); for(int j=0;j<3;j++) z=append(z,j,true);
    assert(close(z)==pw(P-8,3));
    z=untwist(identity(),1); for(int i=0;i<2;i++) for(int j:half) z=append(z,j,true);
    assert(z==identity());
    int target=pw(w>=0?P-8:P-pw(8,P-2),abs(w));
    if(argc==4){int j=atoi(argv[3])-1; if(j<0||j>2||n==0)return 2; v=append(v,j,true);perm=nextp[perm][j]; visit(v,perm,n-1,j,target);}
    else visit(v,perm,n,0,target);
    cout<<"n="<<n<<" k="<<k<<" W="<<w<<" A="<<A<<" P="<<P<<" bracket_target="<<target
        <<" words="<<leaves<<" knots="<<knots<<" hits="<<survivors<<"\n";
}
