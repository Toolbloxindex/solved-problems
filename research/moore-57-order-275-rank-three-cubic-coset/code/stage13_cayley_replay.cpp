// SPDX-License-Identifier: Apache-2.0
// Independent Cayley shape replay. Check each selected subset by walking the
// Cayley graph from the identity, without incremental product occupancy.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
using namespace std;
using Shape=array<int,4>;
struct El {int k,c,r;};
int id(El g){return 25*g.k+5*g.c+g.r;}
El tp(int x){return {x/25,(x/5)%5,x%5};}
array<array<int,275>,275> M;
array<int,275> inv;
array<int,18> labels;
map<Shape,uint64_t> seen;
array<array<int,11>,4> B;
Shape lim;
int prod(El x,El y,int mu){
 int j=y.k;for(int r=0;r<x.r;++r)j=(j*mu)%11;
 return id({(x.k+j)%11,(x.c+y.c)%5,(x.r+y.r)%5});
}
void run(int j0,int u0,int n,Shape s){
 // Direct neighbors, then all length-two walks other than immediate reversals.
 array<bool,275> Q{}; Q[0]=true;
 for(int i=0;i<n;++i){int x=labels[i];if(Q[x])return;Q[x]=true;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(j!=(i^1)){
  int z=M[labels[i]][labels[j]];if(Q[z])return;Q[z]=true;
 }
 ++seen[s];
 for(int j=j0;j<4;++j)if(s[j]<lim[j])for(int u=(j==j0?u0:0);u<11;++u){
  if(s==Shape{}&&u)break;
  auto next=s;++next[j];int a=B[j][u];labels[n]=a;labels[n+1]=inv[a];
  run(j,u+1,n+2,next);
 }
}
int main(){
 const array<El,6> hh={El{0,0,0},El{0,1,0},El{0,2,0},El{1,0,0},El{1,1,0},El{1,2,0}};
 for(int mu:{3,4,5,9}){
  for(int i=0;i<275;++i)for(int j=0;j<275;++j){
   int x=prod(tp(i),tp(j),mu);M[i][j]=x;if(!x)inv[i]=j;
  }
  for(int j=0;j<4;++j)for(int u=0;u<11;++u)B[j][u]=id({u,(j%2)*(1+j/2),1+j/2});
  for(int p=0;p<2;++p){
   lim=(p?Shape{1,3,1,3}:Shape{4,0,4,0});
   for(int h=0;h<6;++h){
    seen.clear();int a=id(hh[h]);labels[0]=a;labels[1]=inv[a];
    run(0,0,h?2:0,{});
    for(auto [s,w]:seen){cout<<mu<<' '<<p<<' '<<h;for(int a:s)cout<<' '<<a;cout<<' '<<w<<'\n';}
   }
  }
 }
}
