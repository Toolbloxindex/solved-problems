// Exhaustive projective extension search with explicit linear isomorphisms.
// All sets of column positions are nonnegative bit masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using List = vector<int>;
int countbits(int a) { return __builtin_popcount(a); }
int indexbit(int a) { assert(a); return __builtin_ctz(a); }
int low(int a) { return a & -a; }
constexpr int V=1024, N=18;
int q,r,order,addv[V][V],mulv[6][V],normv[V],coord[V][N],unitvec[N];
List points,planes[V];
int plusf(int a,int b) {return q==4 ? a^b : (a+b)%q;}
int timesf(int a,int b) {
    const int table[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    return q==4 ? table[a][b] : a*b%q;
}
void setup() {
    order=1;
    for(int j=0;j<r;j++) {unitvec[j]=order; order*=q;}
    assert(order<=V && 3*r<=N && 3<=q && q<=5);
    for(int a=0;a<order;a++){
        int pivot=0;
        for(int j=0;j<r;j++){
            int t=coord[a][j]=(a/unitvec[j])%q;
            if(!pivot) pivot=t;
            for(int k=0;k<q;k++) mulv[k][a]+=timesf(k,t)*unitvec[j];
        }
        if(a){
            for(int k=1;k<q;k++) if(timesf(k,pivot)==1) normv[a]=mulv[k][a];
            if(pivot==1) points.push_back(a);
        }
    }
    for(int a=0;a<order;a++) for(int b=0;b<order;b++)
        for(int j=0;j<r;j++) addv[a][b]+=plusf(coord[a][j],coord[b][j])*unitvec[j];
    for(int a:points) for(int b:points){
        int dot=0;
        for(int j=0;j<r;j++) dot=plusf(dot,timesf(coord[a][j],coord[b][j]));
        if(!dot) planes[a].push_back(b);
    }
}
// Invariant for indexing only. Hash collisions may cost time but cannot prune.
struct Key {
    List cols;
    array<U,N> color{};
    U hash=0;
    explicit Key(List a):cols(move(a)){
        int masks[V]={};
        for(int i=0;i<int(cols.size());i++) for(int h:planes[cols[i]]) masks[h]|=1<<i;
        for(int h:points){
            int x=masks[h];
            U t=U(1) << (4*countbits(x)%64);
            for(;x;x^=low(x)) color[indexbit(x)]+=t;
        }
        for(int i=0;i<int(cols.size());i++){
            U t=color[i]*U(1099511628211);
            t^=t>>31;
            hash+=t*t;
        }
    }
};
// Choose a basis in the first system. Record the coefficients of each other
// point. Test maps taking the basis to scaled columns of the second.
struct Rep {
    Key k;
    int pos[N]={},code[N]={};
    explicit Rep(const Key &key):k(key){
        int n=k.cols.size(), sizes[N]={}, seq[N]={};
        for(int i=0;i<n;i++){
            seq[i]=i;
            for(int j=0;j<n;j++) sizes[i]+=k.color[i]==k.color[j];
        }
        sort(seq,seq+n,[&](int i,int j){return sizes[i]<sizes[j];});
        int span[V]={}, rev[V]={}, m=1, b=0, z=r;
        for(int j=0;j<n;j++){
            int i=seq[j], v=k.cols[i];
            if(rev[v]){
                pos[z]=i;
                code[z]=rev[v];
                ++z;
            }else{
                assert(b<r);
                pos[b]=i;
                ++b;
                for(int s=1;s<q;s++) for(int t=0;t<m;t++){
                    int u=addv[span[t]][mulv[s][v]];
                    rev[u]=s*m+t;
                    span[s*m+t]=u;
                }
                m*=q;
            }
        }
        assert(b==r && m==order && z==n);
    }
    bool matches(const Key &to) const {
        int n=to.cols.size(), masks[N]={},img[N]={},target[V]={};
        for(int i=0;i<n;i++){
            target[to.cols[i]]=1<<i;
            for(int j=0;j<n;j++) if(to.color[j]==k.color[pos[i]]) masks[i]|=1<<j;
            if(!masks[i]) return false;
        }
        auto go=[&](auto &self,int b,int used)->bool{
            if(b<r){
                for(int a=masks[b]&~used;a;a^=low(a)){
                    int v=to.cols[indexbit(a)];
                    for(int t=1;t<(b?q:2);t++){
                        img[b]=mulv[t][v];
                        if(self(self,b+1,used|low(a))) return true;
                    }
                }
                return false;
            }
            for(int i=r;i<n;i++){
                int y=0;
                for(int j=0;j<r;j++) y=addv[y][mulv[coord[code[i]][j]][img[j]]];
                int p=target[normv[y]];
                if(!(p&masks[i]) || (p&used)) return false;
                used|=p;
            }
            // The target spans by construction, so surjectivity implies
            // invertibility of this linear map.
            return true;
        };
        return go(go,0,0);
    }
};
constexpr int S=1<<N;
int ranktab[S],basis[S],tight[S];
int full,n;
List flats,rows;
void ranks(const List &cols){
    // Greedy bases grown along the subset recursion using projective planes.
    // The span of X is the intersection of all hyperplanes containing X.
    int masks[V]={};
    for(int i=0;i<n;i++) for(int h:planes[cols[i]]) masks[h]|=1<<i;
    static int cl[S];
    fill(cl,cl+full+1,full);
    for(int h:points) cl[masks[h]]=masks[h];
    for(int i=1;i<=full;i*=2)
        for(int b=0;b<=full;b+=2*i)
            for(int j=b;j<b+i;j++) cl[j]&=cl[j+i];
    flats.clear();
    for(int x=1;x<=full;x++){
        int i=low(x), y=x^i;
        basis[x]=basis[y] | (i&~cl[y]);
        ranktab[x]=countbits(basis[x]);
        if(cl[x]==x && x<full) flats.push_back(x);
    }
    assert(ranktab[full]==r);
}
bool connected(int x,int contract=0){
    int b=basis[contract];
    for(int a=x;a;a^=low(a)) if(ranktab[b|low(a)]>ranktab[b]) b|=low(a);
    int parts[N]={},k=0;
    for(int a=b&x;a;a^=low(a)) parts[k++]=low(a);
    for(int a=x&~b;a;a^=low(a)){
        int i=low(a), c=i;
        for(int u=b&x;u;u^=low(u)) if(ranktab[(b^low(u))|i]==ranktab[b]) c|=low(u);
        int h=0;
        for(int j=0;j<k;j++){
            if(parts[j]&c) c|=parts[j];
            else parts[h++]=parts[j];
        }
        parts[h]=c;
        k=h+1;
    }
    return k==1;
}
int separation(){
    int sep=0;
    for(int a=1;a<=full/2;a++){
        int t=ranktab[a]+ranktab[full^a]-r;
        if(!t) return a;
        if(t==1 && countbits(a)>=2 && countbits(full^a)>=2) sep=a;
    }
    return sep;
}
int support,score;
void derive(){
    rows.clear();
    fill(tight,tight+full+1,0);
    for(int a:flats) if(countbits(a)>ranktab[a] && countbits(full^a)>=2 &&
             connected(a) && connected(full^a,a)){
        rows.push_back(a);
        tight[a]=1;
    }
    support=score=0;
    for(int i=0;i<int(rows.size());i++){
        int x=rows[i];
        if(ranktab[x]==1) support|=x;
        for(int j=0;j<i;j++){
            int y=rows[j],z=x&y;
            if(z && !tight[z] && (x|y)<full &&
                ranktab[x]+ranktab[y]==ranktab[z]+ranktab[x|y]){
                tight[z]=1;
                rows.push_back(z);
            }
        }
    }
    for(int x:rows) if(ranktab[x]==2 && !(x&~support)) score+=2*countbits(x)-3;
}
// Obstructions use witnesses of whole lines. A spanning extension may
// add points to a line, but cannot change the ranks of the old vertices.
bool forbidden(){
    int adj[N]={};
    for(int x:rows) if(ranktab[x]==2)
        for(int a=x;a;a^=low(a)) adj[indexbit(a)]|=x^low(a);
    for(int i=0;i<n;i++) for(int j=0;j<i;j++){
        int common=adj[i]&adj[j],end=(1<<i)|(1<<j);
        bool has=false;
        for(int a=common;a;a^=low(a)){
            if((adj[i]&(1<<j)) && ranktab[end|low(a)]==3){
                if(has) return true;
                has=true;
            }
            for(int b=a^low(a);b;b^=low(b))
                if(r>4 && ranktab[end|low(a)|low(b)]==4) return true;
        }
    }
    return false;
}
struct Counts {
    long long seen=0,total=0,three=0,stop=0,tested=0,fail=0;
} stats[N+1];

bool pairs(int x,int fixed,int chosen){
    // chosen counts pairs already formed, in increasing order of the
    // left endpoints. Each leaf checks the full cube independently.
    static int p[N],a[N];
    if(!x){
        for(int mask=0;mask<(1<<chosen);mask++){
            int t=fixed;
            for(int j=0;j<chosen;j++) t|=mask&(1<<j)?p[j]:a[j];
            if(ranktab[t]!=r) return false;
        }
        return true;
    }
    int i=low(x);
    p[chosen]=i;
    for(int y=x^i;y;y^=low(y)){
        a[chosen]=low(y);
        if(pairs(x^i^low(y),fixed,chosen+1)) return true;
    }
    return false;
}
void test(const List &cols){
    List bases;
    for(int b=1;b<=full;b++) if(countbits(b)==r && ranktab[b]==r) bases.push_back(b);
    for(int d=0;d<=full;d++){
        if(countbits(d)!=3*r-n || 3*score>7*countbits(support)-2*countbits(support&d)) continue;
        bool ok=true;
        for(int f:flats) if(countbits(f)+countbits(f&d)>=3*ranktab[f]){
            ok=false;
            break;
        }
        if(!ok) continue;
        stats[n].tested++;
        int yes=0,no=0;
        for(int b:bases){
            if(!(b&~yes) && !((full^b)&~no)) continue;
            if(pairs((full^d)^b,d&~b,0)){
                yes|=b;
                no|=full^b;
                if((yes&no)==full) break;
            }
        }
        if((yes&no)!=full){
            stats[n].fail++;
            if(stats[n].fail<10){
                cout<<"unsolved ";
                for(int v:cols) cout<<v<<' ';
                cout<<"double "<<d<<" missing "<<(full^yes)<<" "<<(full^no)<<endl;
            }
        }
    }
}
int main(int argc,char **argv){
    assert(argc==3);
    q=stoi(argv[1]);r=stoi(argv[2]);
    setup();
    vector<Rep> current;
    current.emplace_back(Key(List(unitvec,unitvec+r)));
    cout<<"GF("<<q<<") rank "<<r<<" with "<<points.size()<<" projective points"<<endl;
    cout<<"size candidates representatives three_connected pruned tested unresolved"<<endl;
    for(int j=r;j<=3*r && !current.empty();j++){
        n=j;full=(1<<n)-1;
        vector<Rep> next;
        unordered_map<U,List> buckets;
        Counts &c=stats[n];
        c.total=current.size();
        for(const Rep &rep:current){
            const List &cols=rep.k.cols;
            ranks(cols);
            int sep=separation();
            if(!sep) c.three++;
            if(!sep || ranktab[sep]+ranktab[full^sep]>r){
                derive();
                if(forbidden() || 3*score>7*countbits(support)){
                    c.stop++;
                    continue;
                }
                if(!sep) test(cols);
            }
            if(j==3*r) continue;
            bool ban[V]={};
            for(int v:cols) ban[v]=true;
            // A 3-connected extension must bridge this separation.
            if(sep){
                for(int x:{sep,full^sep}){
                    int span[V]={},s=1;
                    for(int t=basis[x];t;t^=low(t)){
                        int v=cols[indexbit(t)];
                        for(int k=1;k<q;k++) for(int l=0;l<s;l++){
                            int y=addv[span[l]][mulv[k][v]];
                            span[k*s+l]=y;
                            ban[normv[y]]=true;
                        }
                        s*=q;
                    }
                }
            }
            for(int v:points) if(!ban[v]){
                List a=cols;
                a.push_back(v);
                stats[n+1].seen++;
                Key key(a);
                auto &ids=buckets[key.hash];
                bool found=false;
                for(int id:ids) if(next[id].matches(key)){
                    found=true;
                    break;
                }
                if(!found){
                    ids.push_back(next.size());
                    next.emplace_back(key);
                }
            }
        }
        cout<<j<<" "<<c.seen<<" "<<c.total<<" "<<c.three<<" "<<c.stop<<" "<<c.tested<<" "<<c.fail<<endl;
        assert(c.fail==0);
        current=move(next);
    }
}
