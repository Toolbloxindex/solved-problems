// Exact orbit-matrix feasibility search for the pointwise-on-F branch.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,10>;
using Small=array<int,5>;
using Mat=array<Row,10>;
const int n=10;
array<Row,4> v;
array<Row,5> a;
Mat P,M,vd;
Row s,lo,hi,b,x;
int j0, vv;
vector<Row> cols[10];
uint64_t ncols;
struct Pivot{Small pi,fr;array<Small,5> adj; int det;};
vector<Pivot> pivots;
int det(const array<Small,5>& m,int mask=(1<<5)-1,int h=0){
    if(h==5)return mask==0;
    if(mask==0)return 0;
    int r=0,sgn=1;
    for(int j=0;j<5;j++)if(mask>>j&1){if(m[h][j])r+=sgn*m[h][j]*det(m,mask^(1<<j),h+1);sgn=-sgn;}
    return r;
}
void init(){
    for(int j=0;j<n;j++){
        s[j]=0;a[0][j]=1;
        for(int k=0;k<4;k++){a[k+1][j]=v[k][j]-1;s[j]+=v[k][j];}
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        P[i][j]=10*(i==j)-1; M[i][j]=52-s[i]; vd[i][j]=0;
        for(int k=0;k<4;k++){
            P[i][j]-=a[k+1][i]*a[k+1][j];
            M[i][j]+=(s[i]-2-3*v[k][i])*a[k+1][j];
            vd[i][j]+=v[k][i]*v[k][j];
        }
    }
    pivots.clear();
    for(int mask=0;mask<(1<<n);mask++)if(popcount((unsigned)mask)==5){
        Pivot p; int q=0,r=0; array<Small,5> m;
        for(int i=0;i<n;i++)if(mask>>i&1)p.pi[q++]=i;else p.fr[r++]=i;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)m[i][j]=a[i][p.pi[j]];
        p.det=det(m);if(!p.det)continue;
        // By Cramer's rule adj[j][i] is the determinant with column j replaced by e_i.
        for(int j=0;j<5;j++){auto m2=m;for(int i=0;i<5;i++)m2[i][j]=0;
            for(int i=0;i<5;i++){m2[i][j]=1;p.adj[j][i]=det(m2);m2[i][j]=0;}}
        pivots.push_back(p);
    }
}
int lb(int i){return i==j0?2:1;}
void enumcol(const Pivot& p,int k,Small r,int sq){
    if(k==5){
        for(int j=0;j<5;j++){
            int d=0;for(int i=0;i<5;i++)d+=p.adj[j][i]*r[i];
            if(d%p.det)return;
            d/=p.det;int i=p.pi[j];
            if(d<lo[i]||d>hi[i]||(i==j0&&d%2))return;
            sq+=d*d+(i==j0?d:0);if(sq>vv)return;
            x[i]=d;
        }
        if(sq==vv)cols[j0].push_back(x);
        return;
    }
    int i=p.fr[k];
    for(int d=lo[i];d<=hi[i];d+=lb(i)){
        int val=sq+d*d+(i==j0?d:0); if(val>vv)break;
        x[i]=d;Small q=r;for(int j=0;j<5;j++)q[j]-=d*a[j][i];
        enumcol(p,k+1,q,val);
    }
}
void makecol(int j){
    j0=j;vv=306-5*vd[j][j];
    Small r; r[0]=52-s[j];for(int k=0;k<4;k++)r[k+1]=s[j]-2-3*v[k][j];
    for(int i=0;i<n;i++){
        lo[i]=100;hi[i]=-1;
        for(int d=0;d<=(i==j?10:52);d+=lb(i)){
            int w=20*d-2*M[i][j]+P[i][j];
            if(w*w<=225*P[i][i]*P[j][j]){lo[i]=min(lo[i],d);hi[i]=max(hi[i],d);}
        }
        if(lo[i]>hi[i])return;
    }
    int bst=1<<30;const Pivot* best=nullptr;
    for(const auto& p:pivots){
        int size=1;for(int i:p.fr)size*=1+(hi[i]-lo[i])/lb(i);
        if(size<bst){bst=size;best=&p;}
    }
    enumcol(*best,0,r,0);ncols+=cols[j].size();
}
Mat C;
uint64_t solutions=0;
bool all=false;
string current;
bool compat(const Row& a,const Row& b,int i,int j){
    if(a[j]!=b[i])return false;
    int dot=0;for(int k=0;k<n;k++)dot+=a[k]*b[k];
    return dot+a[j]+5*vd[i][j]==250;
}
// Search one witness, choosing a minimum remaining column domain.
bool clique(int available,const array<vector<int>,10>& domains,int tr,int needA,int needB){
    if(!available){
        if(tr!=30 || !needA || !needB || popcount((unsigned)(needA|needB))<2)return false;
        solutions++;
        if(all){cout<<current<<" MATRIX";for(auto r:C)for(int d:r)cout<<' '<<d;cout<<'\n';}
        return true;
    }
    bool found=false;
    int min_tr=tr,max_tr=tr,j=-1;
    for(int i=0;i<n;i++)if(available>>i&1){
        if(domains[i].empty())return false;
        int lo=20,hi=-1;bool diag2=false;
        for(int a:domains[i]){int d=cols[i][a][i];lo=min(lo,d);hi=max(hi,d);diag2|=d==2;}
        min_tr+=lo;max_tr+=hi;
        if(!diag2)needA&=~(1<<i),needB&=~(1<<i);
        if(j<0||domains[i].size()<domains[j].size())j=i;
    }
    if(!needA||!needB||popcount((unsigned)(needA|needB))<2||min_tr>30||max_tr<30)return false;
    available^=1<<j;
    for(int a:domains[j]){
        const auto& row=cols[j][a];int t=tr+row[j];if(t>30)continue;
        int A=needA,B=needB;
        if(row[j]!=2)A&=~(1<<j),B&=~(1<<j);
        if(!A||!B||popcount((unsigned)(A|B))<2)continue;
        array<vector<int>,10> next;bool ok=true;
        for(int i=0;i<n&&ok;i++)if(available>>i&1){
            for(int b:domains[i])if(compat(row,cols[i][b],j,i))next[i].push_back(b);
            if(next[i].empty())ok=false;
        }
        C[j]=row;
        if(ok&&clique(available,next,t,A,B)){found=true;if(!all)return true;}
    }
    return found;
}
string key(string x){
    array<int,4> p={0,1,2,3};string ans=x;
    do{array<string,10> columns;for(int j=0;j<n;j++)for(int i:p)columns[j]+=x[10*i+j];
        sort(columns.begin(),columns.end());string y;for(int i=0;i<4;i++)for(auto c:columns)y+=c[i];ans=min(ans,y);
    }while(next_permutation(p.begin(),p.end()));return ans;
}
int main(int argc,char** argv){
    bool colorOn=argc>1; all=argc>2&&string(argv[2])=="all";
    set<string> sv; string line;int inputs=0,colorSkipped=0,empty=0,count=0,witness=0;
    while(cin>>line){inputs++;sv.insert(key(line));}
    for(const string& x:sv){
        count++;current=x;for(int i=0;i<4;i++)for(int j=0;j<n;j++)v[i][j]=x[10*i+j]-'0';
        int pairs[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
        int AA[3]={},BB[3]={};bool any=false;
        for(int p=0;p<3;p++)for(int j=0;j<n;j++){
            if(v[pairs[p][0]][j]==0&&v[pairs[p][1]][j]==0)AA[p]|=1<<j;
            if(v[pairs[p][2]][j]==0&&v[pairs[p][3]][j]==0)BB[p]|=1<<j;
        }
        if(!colorOn)AA[0]=BB[0]=(1<<n)-1;
        for(int p=0;p<3;p++)any|=AA[p]&&BB[p]&&popcount((unsigned)(AA[p]|BB[p]))>=2;
        if(!any){colorSkipped++;cout<<x<<" COLOR\n";continue;}
        init();bool ok=true;array<vector<int>,10> dm;
        for(int j=0;j<n;j++)cols[j].clear();
        for(int j=0;j<n&&ok;j++){makecol(j);if(cols[j].empty())ok=false;else for(unsigned a=0;a<cols[j].size();a++)dm[j].push_back(a);}
        if(!ok){empty++;cout<<x<<" EMPTY\n";continue;}
        bool found=false;
        for(int p=0;p<3&&(all||!found);p++)if(AA[p]&&BB[p])found|=clique((1<<n)-1,dm,0,AA[p],BB[p]);
        cout<<x<<' '<<(found?"SAT":"UNSAT");
        if(found){witness++;for(auto r:C)for(int v:r)cout<<' '<<v;}
        cout<<'\n';
    }
    cerr<<"inputs "<<inputs<<" canonical "<<count<<" skipped_color "<<colorSkipped<<" empty_column "<<empty<<" full "<<witness<<" total_columns "<<ncols<<" solution_visits "<<solutions<<'\n';
}
