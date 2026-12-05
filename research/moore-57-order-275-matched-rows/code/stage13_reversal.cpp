// SPDX-License-Identifier: Apache-2.0
// Exact symmetric phase lift search in Z[tau], tau^2+tau=1.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
constexpr int N=10;
struct R {
 int u=0,v=0;
 auto operator<=>(const R&) const = default;
 R operator+(const R &o) const {return {u+o.u,v+o.v};}
 R operator-(const R &o) const {return {u-o.u,v-o.v};}
 R operator*(const R &o) const {return {u*o.u+v*o.v,u*o.v+v*o.u-v*o.v};}
};
using Row=array<R,N>;
using Mat=array<Row,N>;
using Dom=array<vector<Row>,N>;
using Options=array<array<vector<R>,N>,N>;
Options A;
Mat E;
uint64_t nodes;
R dot(const Row &a,const Row &b){R s;for(int k=0;k<N;k++)s=s+a[k]*b[k];return s;}
vector<Row> rows(int i){
 array<int,N-1> pos{};int h=0;
 for(int j=0;j<N;j++)if(j!=i)pos[h++]=j;
 // Balance the numbers of enumerated tuples on the two sides.
 sort(pos.begin(),pos.end(),[&](int a,int b){return A[i][a].size()>A[i][b].size();});
 array<int,5> l{}; array<int,4> r{};for(int t=0;t<9;t++) {
  if(t%2)r[t/2]=pos[t]; else l[t/2]=pos[t];
 }
 vector<Row> out;
 for(R d:A[i][i]){
  R target=R{56,0}-d-d*d;if(target.u<0)continue;
  multimap<R,array<R,4>> small;
  array<R,4> qq;
  auto put=[&](auto &&self,int k,R acc)->void{
   if(k==4){small.emplace(acc,qq);return;}
   for(R x:A[i][r[k]]){R z=acc+x*x;if(z.u<=target.u){qq[k]=x;self(self,k+1,z);}}
  };
  put(put,0,{});
  Row a{};a[i]=d;
  auto get=[&](auto &&self,int k,R acc)->void{
   if(k==5){auto [lo,hi]=small.equal_range(target-acc);
    for(;lo!=hi;++lo){for(int q=0;q<4;q++)a[r[q]]=lo->second[q];out.push_back(a);}return;}
   for(R x:A[i][l[k]]){R z=acc+x*x;if(z.u<=target.u){a[l[k]]=x;self(self,k+1,z);}}
  };
  get(get,0,{});
 }
 return out;
}
array<int,3> decode(int n,R x){
 // p=(a,b,c,c,b), n=a+2b+2c, x=(a-c)+(b-c)tau.
 if((n-x.u-2*x.v)%5)abort();
 int c=(n-x.u-2*x.v)/5;
 return {x.u+c,x.v+c,c};
}
// For each case, test all diagonal triples supplied individually; they all meet
// the exact global diagonal constraints only if the summed budgets reach 14,4,4.
array<array<int,N>,N> C;
int mm;
array<array<int,N>,4> V;
bool go(int mask,const Dom &D,array<int,3> rem,int a0,int a1){
 ++nodes;
 if(!mask) return rem==array<int,3>{0,0,0}&&a0&&a1&&((a0|a1)&((a0|a1)-1));
 if(!a0||!a1||!((a0|a1)&((a0|a1)-1)))return false;
 int i=-1;
 for(int j=0;j<N;j++)if(mask>>j&1){
  if(D[j].empty())return false;
  if(i<0||D[j].size()<D[i].size())i=j;
 }
 mask^=1<<i;
 for(const Row &a:D[i]){
  auto t=decode(C[i][i],a[i]); array<int,3> budget=rem;
  bool ok=true;for(int p=0;p<3;p++){budget[p]-=t[p];ok&=budget[p]>=0;}
  if(!ok)continue;
  int keep=t==array<int,3>{2,0,0}?1023:~(1<<i);
  int k0=a0&keep,k1=a1&keep;
  if(!k0||!k1||!((k0|k1)&((k0|k1)-1)))continue;
  Dom next;
  for(int j=0;j<N&&ok;j++)if(mask>>j&1){
   for(const auto &b:D[j])if(a[j]==b[i]&&dot(a,b)+a[j]==R{})next[j].push_back(b);
   ok=!next[j].empty();
  }
  if(ok){E[i]=a;if(go(mask,next,budget,k0,k1))return true;}
 }
 return false;
}
int main(int argc,char **argv){
 if(argc>2)return 2;
 int k=0,chosen=(argc==2?atoi(argv[1]):0);
 string key;
 while(cin>>mm>>key){
  ++k;for(auto &r:C)for(int &x:r)cin>>x;
  int skip;cin>>skip;if(skip||(chosen&&k!=chosen))continue;
  for(int i=0;i<4;i++)for(int j=0;j<N;j++)V[i][j]=key[10*i+j]-'0';
  int m0=0,m1=0;for(int j=0;j<N;j++)if(C[j][j]==2){
   if(!V[0][j]&&!V[2][j])m0|=1<<j;
   if(!V[1][j]&&!V[3][j])m1|=1<<j;
  }
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){
   auto &dest=A[i][j];dest.clear();
   for(int b=0;b<=7;b++)for(int c=0;c<=7;c++){
    int a=C[i][j]-2*b-2*c;if(a<0||a>7||(i==j&&(a!=0&&a!=2)))continue;
    if(i==j&&(b>4||c>4))continue;
    dest.push_back({a-c,b-c});
   }
  }
  Dom d;for(int i=0;i<N;i++)d[i]=rows(i);
  nodes=0;
  bool ok=go(1023,d,{14,4,4},m0,m1);
  cout<<mm<<' '<<k<<' '<<ok<<' '<<nodes;for(auto &a:d)cout<<' '<<a.size();
  if(ok){for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int x:decode(C[i][j],E[i][j]))cout<<' '<<x;}
  cout<<endl;
 }
}
