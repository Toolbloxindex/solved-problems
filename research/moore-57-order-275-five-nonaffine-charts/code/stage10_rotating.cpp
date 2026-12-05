// SPDX-License-Identifier: Apache-2.0
// Exact search for the compressed rotating-branch system; no graph lifts tested.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int n=10;
using Row=array<int,n>;
using Block=array<Row,4>;
using Mat=array<Row,n>;
using Small=array<int,5>;
using Domain=array<vector<Row>,n>;
int m,rank0,scale;
Block V;
array<Row,5> L;
Mat P,center,targets,C;
Row s;
int gInv[3][5][5]={
 {{5,-1,-1,-1,-1},{-1,1,0,0,0},{-1,0,1,0,0},{-1,0,0,1,0},{-1,0,0,0,1}},
 {{200,-70,-70,-20,-20},{-70,67,33,-10,-10},{-70,33,67,-10,-10},{-20,-10,-10,36,2},{-20,-10,-10,2,36}},
 {{100,-45,-45,0},{-45,44,25,-19},{-45,25,44,-19},{0,-19,-19,38}}};
int dig[3]={10,340,190};
set<string> keys;
vector<array<int,4>> perms;
uint64_t leaves,extended,valid_color,ncols,nonempty;
static void require(bool b){if(!b)abort();}
int deg(int i){return i/2<m;}
int X(int i,int j){return i!=j&&i/2==j/2&&deg(i);}
int sum(const Row& a){return accumulate(a.begin(),a.end(),0);}
int dot(const Row& a,const Row& b){return inner_product(a.begin(),a.end(),b.begin(),0);}
string canon(){
 string best;
 for(auto p:perms){
  array<array<int,4>,n> cols{};
  for(int j=0;j<n;j++)for(int i=0;i<4;i++)cols[j][i]=V[p[i]][j];
  sort(cols.begin(),cols.end());string y;
  for(int i=0;i<4;i++)for(auto c:cols)y+=char('0'+c[i]);
  if(best.empty()||y<best)best=y;
 }
 return best;
}
// Recursion fixes columns in lexicographic order and uses only residual exact row moments.
void rows(int i,int j,int rem,int sq,Small cross){
 if(rem<0||sq<rem||sq>rem*rem)return;
 if(j==n){
  if(rem||sq||any_of(cross.begin(),cross.begin()+i,[](int x){return x!=0;}))return;
  if(i==3){++leaves;keys.insert(canon());return;}
  for(int h=0;h<=i;h++)cross[h]=10-5*X(h,i+1);
  rows(i+1,0,10-deg(i+1),20-5*deg(i+1),cross);return;
 }
 bool tied=j>0;
 for(int h=0;h<i&&tied;h++)tied=V[h][j-1]==V[h][j];
 int lo=tied?V[i][j-1]:0;
 for(int a=lo;a<=rem&&a*a<=sq;a++){
  Small q=cross;bool good=true;
  for(int h=0;h<i;h++)if((q[h]-=a*V[h][j])<0||q[h]>(rem-a)*3){good=false;break;}
  if(!good)continue;
  V[i][j]=a;rows(i,j+1,rem-a,sq-a*a,q);
 }
}

struct HashSig{
 size_t operator()(const Small& s)const{
  size_t h=0;for(int x:s)h=h*0x9e3779b1U+unsigned(x);return h^(h>>16);
 }
};
struct Term{int val;Small r;};
void column(int j, vector<Row>& out, bool norm_only){
 // All row and mixed linear equations, diagonal quadratic equation,
 // and an exact integer spectral coordinate bound (no rounding).
 Small b{};b[0]=52-s[j];
 for(int i=0;i<rank0-1;i++)b[i+1]=50-3*V[i][j]-5*deg(i)*V[i^1][j];
 const int target=targets[j][j];
 int64_t radius=int64_t(target)*scale*scale;
 for(int i=0;i<n;i++)radius-=int64_t(center[i][j])*center[i][j];
 array<vector<Term>,n> d;
 for(int i=0;i<n;i++){
  for(int a=0;a*a<=target;a++){
   if(i==j&&(a>10||a%2))continue;
   int64_t w=2*scale*a-2*center[i][j]+P[i][j];
   if(norm_only){
    int64_t u=scale*a-center[i][j];
    if(radius<0 || scale*u*u>radius*P[i][i])continue;
   } else if(w*w>225LL*P[i][i]*P[j][j])continue;
   Term t{a,{}};for(int h=0;h<rank0;h++)t.r[h]=a*L[h][i];
   d[i].push_back(t);
  }
  if(d[i].empty())return;
 }
 array<int,n> order{};iota(order.begin(),order.end(),0);
 sort(order.begin(),order.end(),[&](int u,int v){return d[u].size()<d[v].size();});
 // Balance by assigning alternating domain sizes to the two MITM sides.
 array<int,n> split=order;for(int i=0;i<n;i++)order[i/2+(i%2)*5]=split[i];
 struct Half{array<int,5> a;int norm;};
 unordered_multimap<Small,Half,HashSig> table;
 array<int,5> left{};
 auto add=[&](auto&& self,int k,Small r,int h)->void{
  if(k==5){table.emplace(r,Half{left,h});return;}
  auto i=order[k];for(auto t:d[i]){
   int norm=h+t.val*t.val+(i==j?t.val:0);if(norm>target)continue;
   left[k]=t.val;auto q=r;for(int k2=0;k2<rank0;k2++)q[k2]+=t.r[k2];
   self(self,k+1,q,norm);
  }
 };
 add(add,0,{},0);
 Row r{};
 auto match=[&](auto&& self,int k,Small rem,int h)->void{
  if(k==n){
   auto [lo,hi]=table.equal_range(rem);
   for(;lo!=hi;++lo)if(lo->second.norm==h){
    for(int i=0;i<5;i++)r[order[i]]=lo->second.a[i];
    require(sum(r)==52-s[j]&&dot(r,r)+r[j]==target);
    for(int i=0;i<4;i++)require(dot(V[i],r)+3*V[i][j]+5*deg(i)*V[i^1][j]==50);
    out.push_back(r);
   }
   return;
  }
  auto i=order[k];for(auto t:d[i]){
   int norm=h-t.val*t.val-(i==j?t.val:0);if(norm<0)continue;
   auto q=rem;for(int k2=0;k2<rank0;k2++)q[k2]-=t.r[k2];r[i]=t.val;
   self(self,k+1,q,norm);
  }
 };
 match(match,5,b,target);sort(out.begin(),out.end());
 require(adjacent_find(out.begin(),out.end())==out.end());
}
static void init(){
 for(int j=0;j<n;j++){
  L[0][j]=1;s[j]=0;
  for(int h=0;h<4;h++){L[h+1][j]=V[h][j];s[j]+=V[h][j];}
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  P[i][j]=scale*(i==j);center[i][j]=0;targets[i][j]=250+56*(i==j);
  for(int h=0;h<4;h++)targets[i][j]-=5*V[h][i]*V[h][j];
  for(int h=0;h<rank0;h++)for(int k=0;k<rank0;k++){
   int t=L[h][i]*gInv[m][h][k];
   P[i][j]-=t*L[k][j];
   center[i][j]+=t*(k==0?52-s[j]:50-3*V[k-1][j]-5*deg(k-1)*V[(k-1)^1][j]);
  }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  require(P[i][j]==P[j][i]&&center[i][j]==center[j][i]);
  int di=dot(P[i],P[j]);require(di==scale*P[i][j]);
 }
}
bool extend(int mask,const Domain& d,int trace,int positive,int A,int B){
 if(!mask){
  if(trace!=30||positive<7||!A||!B||popcount(unsigned(A|B))<2)return false;
  return true;
 }
 int i=-1,lo=trace,hi=trace,maxpositive=positive;
 for(int j=0;j<n;j++)if(mask>>j&1){
  if(d[j].empty())return false;
  auto [low,high]=minmax_element(d[j].begin(),d[j].end(),[&](auto u,auto v){return u[j]<v[j];});
  lo+=(*low)[j];hi+=(*high)[j];maxpositive+=((*high)[j]>0);
  if(none_of(d[j].begin(),d[j].end(),[&](auto r){return r[j]==2;})){A&=~(1<<j);B&=~(1<<j);}
  if(i<0||d[j].size()<d[i].size())i=j;
 }
 if(lo>30||hi<30||maxpositive<7||!A||!B||popcount(unsigned(A|B))<2)return false;
 mask^=1<<i;
 for(auto a:d[i]){
  C[i]=a;
  Domain next;bool good=true;
  for(int j=0;j<n&&good;j++)if(mask>>j&1){
   for(auto b:d[j])if(a[j]==b[i]&&dot(a,b)+a[j]==targets[i][j])next[j].push_back(b);
   good=!next[j].empty();
  }
  int keep=a[i]==2?1023:~(1<<i);
  if(good&&extend(mask,next,trace+a[i],positive+(a[i]>0),A&keep,B&keep))return true;
 }
 return false;
}
int main(int argc,char** argv){
 if(argc<2)return 2;
 m=atoi(argv[1]);require(0<=m&&m<=2);rank0=m==2?4:5;scale=dig[m];
 array<int,4> p{0,1,2,3};
 do{
  bool good=true;for(int i=0;i<4;i++)for(int j=0;j<4;j++)good&=X(i,j)==X(p[i],p[j])&&((i%2==j%2)==(p[i]%2==p[j]%2));
  if(good)perms.push_back(p);
 }while(next_permutation(p.begin(),p.end()));
 rows(0,0,10-deg(0),20-5*deg(0),{});
 cerr<<"m="<<m<<" canonical="<<keys.size()<<" column-sorted leaves="<<leaves<<"\n";
 for(const auto& code:keys){
  for(int i=0;i<4;i++)for(int j=0;j<n;j++)V[i][j]=code[10*i+j]-'0';
  for(int i=0;i<4;i++){
   require(sum(V[i])==10-deg(i));
   for(int j=0;j<4;j++)require(dot(V[i],V[j])==(i==j?20-5*deg(i):10-5*X(i,j)));
  }
  int A=0,B=0;
  for(int j=0;j<n;j++){
   if(!V[0][j]&&!V[2][j])A|=1<<j;
   if(!V[1][j]&&!V[3][j])B|=1<<j;
  }
  if(!A||!B||popcount(unsigned(A|B))<2)continue;
  ++valid_color;init();Domain d;bool good=true;
  for(int j=0;j<n;j++){
   column(j,d[j],argc>2&&string(argv[2])=="norm");ncols+=d[j].size();
   if(d[j].empty()){good=false;break;}
  }
  if(!good)continue;
  ++nonempty;
  if(!extend(1023,d,0,0,A,B))continue;
  ++extended;
  cout<<m<<' '<<code; for(auto row:C)for(int x:row)cout<<' '<<x;cout<<'\n';
 }
 cerr<<"m="<<m<<" color="<<valid_color<<" columns="<<ncols<<" nonempty="<<nonempty<<" with witness="<<extended<<'\n';
}
