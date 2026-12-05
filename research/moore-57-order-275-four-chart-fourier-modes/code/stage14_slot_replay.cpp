// SPDX-License-Identifier: Apache-2.0
// Replay the three placement cuts via complete kernel enumeration and explicit image spans.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using W=array<int,10>;
using F=array<int,4>;
constexpr int N=10;
int f(int i){return (i%5+5)%5;}
W add(W x,const W &y,int z){for(int i=0;i<N;i++)x[i]=f(x[i]+z*y[i]);return x;}
int code(W x){int n=0;for(int i:x)n=5*n+f(i);return n;}
int dot(const W &a,const W &b){int x=0;for(int i=0;i<N;i++)x+=a[i]*b[i];return f(x);}
int main(){
 int m,l;string v;
 while(cin>>m>>l>>v){
  array<W,N>B;for(auto &r:B)for(int &x:r)cin>>x;
  assert(cin&&v.size()==40);
  array<W,4>V;for(int i=0;i<4;i++)for(int j=0;j<N;j++)V[i][j]=v[10*i+j]-'0';
  array<W,N>T=B;
  vector<int>pivot,free;
  for(int j=0;j<N;j++){
   int r=int(pivot.size());int k=r;while(k<N&&!T[k][j])++k;
   if(k==N){free.push_back(j);continue;}
   swap(T[k],T[r]);int u=1;while(f(u*T[r][j])!=1)++u;
   for(int &x:T[r])x=f(x*u);
   for(int i=0;i<N;i++)if(i!=r)T[i]=add(T[i],T[r],-T[i][j]);
   pivot.push_back(j);
  }
  assert(pivot.size()==3||pivot.size()==4);
  unordered_set<int> image;vector<W>span{W{}};
  for(size_t i=0;i<pivot.size();i++){
   size_t sz=span.size();
   for(size_t j=0;j<sz;j++)for(int c=1;c<5;c++)span.push_back(add(span[j],T[i],c));
  }
  for(W w:span)image.insert(code(w));
  assert(image.size()==span.size());
  vector<W> short_kernel;W a{};
  auto go=[&](auto &&rec,int h,int mask)->void{
   if(h<int(free.size())){
    for(int c=0;c<5;c++)if(!c||!(mask>>c&1)){
     a[free[h]]=c;rec(rec,h+1,mask|(c?1<<c:0));
    }
    return;
   }
   for(int u:pivot)a[u]=0;
   for(size_t j=0;j<pivot.size();j++){
    int p=pivot[j];a[p]=f(-dot(T[j],a));
    if(a[p]&&mask>>a[p]&1)return;
    if(a[p])mask|=1<<a[p];
   }
   if(mask==30){for(W r:B)assert(dot(r,a)==0);short_kernel.push_back(a);}
  };
  go(go,0,0);
  int one=0,two=0,three=0;
  for(F ix:{F{1,2,4,3},F{1,3,4,2}})for(int d=0;d<5;d++){
   W t{};int k=-1;
   for(int j=0;j<4;j++){
    t=add(t,V[j],ix[j]-d);
    if(ix[j]==d)k=j;
   }
   for(W u:short_kernel){
    bool ok=true;for(int h=0;h<4;h++)if(h!=k&&dot(u,V[h]))ok=false;
    if(!ok||!image.contains(code(add(u,t,-1))))continue;
    ++one;
    for(int x=0;x<N;x++)if(!u[x]) for(int y=x+1;y<N;y++)if(!u[y]){
     ok=true;
     for(int j=0;j<N;j++)if(f(B[j][x]+B[j][y]+(k<0?0:V[k][j]))) ok=false;
     if(!ok)continue;
     ++two;
     if(k<0||f(V[k][x]+V[k][y])==0)++three;
    }
   }
  }
  cout<<m<<' '<<l<<' '<<pivot.size()<<' '<<one<<' '<<two<<' '<<three<<endl;
 }
}
