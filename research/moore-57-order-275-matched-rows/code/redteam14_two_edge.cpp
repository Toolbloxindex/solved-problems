// Independent full enumeration of the two-edge compressed matrix domain.
// Generate V by whole-row permutations; generate C by solving dependent coordinates.
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,10>;
using VMat=array<Row,4>;
using CMat=array<Row,10>;
using Mat4=array<array<int,4>,4>;
int dot(const Row& a,const Row& b){return inner_product(a.begin(),a.end(),b.begin(),0);}
int sum(const Row& a){return accumulate(a.begin(),a.end(),0);}
int det(Mat4 a){
 array<int,4> p={0,1,2,3}; int d=0;
 do {int t=1,inv=0;for(int i=0;i<4;i++){
  t*=a[i][p[i]];for(int j=0;j<i;j++)inv+=p[j]>p[i];
 }d+=(inv%2?-t:t);} while(next_permutation(p.begin(),p.end()));
 return d;
}
Mat4 adj(const Mat4& a){
 Mat4 q{};
 for(int j=0;j<4;j++)for(int i=0;i<4;i++){
  auto b=a;for(int h=0;h<4;h++)b[h][j]=h==i; q[j][i]=det(b);
 }return q;
}
bool color(int x,int y){return x%2==y%2;}
bool edge(int x,int y){return x!=y&&x/2==y/2;}
string canonical(const VMat& v){
 array<int,4> p={0,1,2,3}; string best(40,'9');
 do {
  bool ok=true;
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)
   ok&=(color(i,j)==color(p[i],p[j])&&edge(i,j)==edge(p[i],p[j]));
  if(!ok)continue;
  array<array<int,4>,10> columns{};
  for(int j=0;j<10;j++)for(int i=0;i<4;i++)columns[j][i]=v[p[i]][j];
  sort(columns.begin(),columns.end());string key;
  for(int i=0;i<4;i++)for(auto c:columns)key+=char('0'+c[i]);
  best=min(best,key);
 }while(next_permutation(p.begin(),p.end()));
 return best;
}
set<string> keys(){
 vector<Row> sorted_rows, all_rows;
 Row r{};
 for(int n3=0;n3<=3;n3++)for(int n2=0;n2<=4;n2++){
  int n1=9-3*n3-2*n2,n0=10-n1-n2-n3;
  if(n1<0||n0<0||9*n3+4*n2+n1!=15)continue;
  fill_n(r.begin(),n0,0);fill_n(r.begin()+n0,n1,1);
  fill_n(r.begin()+n0+n1,n2,2);fill_n(r.begin()+n0+n1+n2,n3,3);
  sorted_rows.push_back(r);
  do {all_rows.push_back(r);}while(next_permutation(r.begin(),r.end()));
 }
 set<string> result;
 for(auto a:sorted_rows)for(auto b:all_rows)if(dot(a,b)==5){
  bool ok=true;for(int j=1;j<10;j++)if(a[j-1]==a[j]&&b[j-1]>b[j])ok=false;
  if(!ok)continue;
  for(auto c:all_rows)if(dot(a,c)==10&&dot(b,c)==10){
   Row d{};ok=true;
   for(int j=0;j<10;j++){
    d[j]=a[j]+b[j]-c[j];if(d[j]<0||d[j]>3)ok=false;
    if(j&&a[j-1]==a[j]&&b[j-1]==b[j]&&c[j-1]>c[j])ok=false;
   }
   if(ok&&sum(d)==9&&dot(d,d)==15&&dot(a,d)==10&&dot(b,d)==10&&dot(c,d)==5)
    result.insert(canonical({a,b,c,d}));
  }
 }
 return result;
}
void solve(const string& key){
 VMat v{};for(int i=0;i<4;i++)for(int j=0;j<10;j++)v[i][j]=key[10*i+j]-'0';
 int am=0,bm=0;
 for(int j=0;j<10;j++){
  if(v[0][j]==0&&v[2][j]==0)am|=1<<j;
  if(v[1][j]==0&&v[3][j]==0)bm|=1<<j;
 }
 if(!am||!bm||(am==bm&&(am&(am-1))==0))return;
 VMat L{};L[0].fill(1);for(int i=0;i<3;i++)L[i+1]=v[i];
 Mat4 gram{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)gram[i][j]=dot(L[i],L[j]);
 int g=det(gram);assert(g>0);auto gi=adj(gram);
 vector<array<int,4>> subs;
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)for(int k=j+1;k<10;k++)for(int h=k+1;h<10;h++)subs.push_back({i,j,k,h});
 CMat target{};
 for(int j=0;j<10;j++)for(int k=0;k<10;k++){
  target[j][k]=250+56*(j==k);for(int i=0;i<4;i++)target[j][k]-=5*v[i][j]*v[i][k];
 }
 array<vector<Row>,10> dom;
 for(int j=0;j<10;j++){
  array<int,4> rhs={52-v[0][j]-v[1][j]-v[2][j]-v[3][j],50-3*v[0][j]-5*v[1][j],50-3*v[1][j]-5*v[0][j],50-3*v[2][j]-5*v[3][j]};
  array<vector<int>,10> vals;
  for(int i=0;i<10;i++){
   auto q=[&](int x,int y){int s=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)s+=L[a][x]*gi[a][b]*L[b][y];return (x==y)*g-s;};
   int z=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)z+=L[a][i]*gi[a][b]*rhs[b];
   for(int x=0;x*x<=target[j][j];x++){
    if(i==j&&(x%2||x>10))continue;
    long long t=2LL*g*x-2LL*z+q(i,j);
    if(t*t<=225LL*q(i,i)*q(j,j))vals[i].push_back(x);
   }
   if(vals[i].empty())return;
  }
  array<int,4> dep{};array<int,6> free{};Mat4 inverse{};int div=0;
  long long best=1LL<<60;
  for(auto s:subs){
   Mat4 block{}; int ix=0;array<int,6> rest{};long long cost=1;
   for(int i=0;i<4;i++)for(int h=0;h<4;h++)block[i][h]=L[i][s[h]];
   for(int i=0;i<10;i++)if(find(s.begin(),s.end(),i)==s.end()){
    rest[ix++]=i;cost*=vals[i].size();
   }
   if(cost<best&&det(block)!=0){best=cost;dep=s;free=rest;div=det(block);inverse=adj(block);}
  }
  assert(div); Row r{};
  auto walk=[&](auto&& self,int k,array<int,4> rem,int norm)->void{
   if(k==6){
    for(int h=0;h<4;h++){
     int y=inner_product(inverse[h].begin(),inverse[h].end(),rem.begin(),0);
     if(y%div)return;
     int i=dep[h],x=y/div;
     if(!binary_search(vals[i].begin(),vals[i].end(),x))return;
     r[i]=x;norm-=x*x+(i==j?x:0);
    }
    if(!norm)dom[j].push_back(r);
    return;
   }
   int i=free[k];for(int x:vals[i]){
    int n=norm-x*x-(i==j?x:0);if(n<0)break;
    auto b=rem;for(int h=0;h<4;h++)b[h]-=x*L[h][i];
    if(*min_element(b.begin(),b.end())<0)continue;
    r[i]=x;self(self,k+1,b,n);
   }
  };
  walk(walk,0,rhs,target[j][j]);if(dom[j].empty())return;
 }
 array<int,10> order{};iota(order.begin(),order.end(),0);
 sort(order.begin(),order.end(),[&](int a,int b){return dom[a].size()<dom[b].size();});
 CMat C{};
 auto join=[&](auto&& self,int depth,int diag,int pos,int a,int b)->void{
  if(depth==10){
   if(diag!=30||pos<7||!a||!b||(a==b&&(a&(a-1))==0))return;
   cout<<"2 "<<key;for(auto row:C)for(int x:row)cout<<' '<<x;cout<<'\n';return;
  }
  int j=order[depth];for(auto r:dom[j]){
   if(diag+r[j]>30)continue;
   bool ok=true;
   for(int h=0;h<depth;h++){
    int i=order[h];if(r[i]!=C[i][j]||dot(C[i],r)+r[i]!=target[i][j]){ok=false;break;}
   }
   if(!ok)continue;
   C[j]=r;int mask=r[j]==2?-1:~(1<<j);
   self(self,depth+1,diag+r[j],pos+(r[j]>0),a&mask,b&mask);
  }
 };
 join(join,0,0,0,am,bm);
}
int main(){auto all=keys();cerr<<"Canonical mixed keys: "<<all.size()<<'\n';assert(all.size()==21);for(auto& k:all)solve(k);}
