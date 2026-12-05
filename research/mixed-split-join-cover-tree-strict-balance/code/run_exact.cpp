// All-pairs extension counting in the lattice of ideals, n <= 20.
// Input path mode: path N (all orientations), pairs N (all count vectors).
// Input batch mode: one line 'n x0 y0 x1 y1 ...' per directed diagram, 0-based.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using u64=uint64_t;
using msk=uint32_t;
using Edge=pair<int,int>;
struct R {u64 e=0,b=0,ideals=0; int x=-1,y=-1; vector<u64> p;};
R run(int n,const vector<Edge>& es,bool all) {
  if(n<1 || n>20) throw runtime_error("n outside [1,20]");
  vector<msk> pre(n),inc(n);
  for(auto [x,y]:es){
    if(x<0 || x>=n || y<0 || y>=n || x==y) throw runtime_error("bad edge");
    pre[y]|=1u<<x;
  }
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(pre[j]>>i&1u) pre[j]|=pre[i];
  msk full=(1u<<n)-1;
  for(int i=0;i<n;i++) {
    if(pre[i]>>i&1u) throw runtime_error("cycle");
    for(int j=i+1;j<n;j++) if(!(pre[i]>>j&1u) && !(pre[j]>>i&1u)) inc[i]|=1u<<j;
  }
  // List two half-subset tables, then combine their availability masks in O(1).
  int h=n/2;
  msk low=(1u<<h)-1;
  vector<msk> avail_lo(low+1),avail_hi(1u<<(n-h));
  for(msk S=0;S<avail_lo.size();S++) for(int x=0;x<n;x++)
    if(!(pre[x] & low & ~S)) avail_lo[S]|=1u<<x;
  for(msk S=0;S<avail_hi.size();S++) for(int x=0;x<n;x++)
    if(!((pre[x]>>h)&~S)) avail_hi[S]|=1u<<x;
  auto available=[&](msk S) {return avail_lo[S&low]&avail_hi[S>>h]&~S;};
  vector<u64> f(full+1), g(full+1);
  f[0]=1;
  R r; r.p.resize(n*n);
  for(msk S=0;S<full;S++) if(f[S]){
    r.ideals++;
    for(msk a=available(S);a;a&=a-1){msk v=a&-a; f[S|v]+=f[S];}
  }
  r.ideals++;
  r.e=f[full]; g[full]=1;
  for(msk S=full;S-->0;) if(f[S]) {
    for(msk a=available(S);a;a&=a-1){
      msk v=a&-a; int x=__builtin_ctz(v);
      const u64 tail=g[S|v]; g[S]+=tail;
      const u64 w=f[S]*tail;
      for(msk b=inc[x]&~S;b;b&=b-1) r.p[x*n+__builtin_ctz(b)]+=w;
    }
  }
  if(g[0]!=r.e) throw runtime_error("extension count mismatch");
  for(int x=0;x<n;x++) for(int y=x+1;y<n;y++){
    auto &p=r.p[x*n+y];
    if(inc[x]>>y&1u){
      u64 b=min(p,r.e-p);
      if(b>r.b){r.b=b;r.x=x;r.y=y;}
    } else if(all && (pre[y]>>x&1u)) p=r.e;
  }
  return r;
}
int main(int argc,char**argv){
  if(argc==3 && (string(argv[1])=="path" || string(argv[1])=="pairs")){
    bool all=string(argv[1])=="pairs";
    int n=stoi(argv[2]);
    if(n<1||n>20) return 1;
    u64 hist[4]={}, I=0, maxI=0;
    u64 minB=0,minE=1,minMask=0;
    auto start=chrono::steady_clock::now();
    for(msk m=0;m<(1u<<(n-1));m++){
      vector<Edge> es; for(int i=0;i<n-1;i++) es.push_back((m>>i&1u)?Edge{i+1,i}:Edge{i,i+1});
      auto r=run(n,es,all);
      int c=r.b==0?0:3*r.b<r.e?1:3*r.b==r.e?2:3*r.b>r.e?3:-1;
      hist[c]++; I+=r.ideals; maxI=max(maxI,r.ideals);
      if(r.b && (!minB || (__uint128_t)r.b*minE<(__uint128_t)minB*r.e)){minB=r.b;minE=r.e;minMask=m;}
      if(all){
        cout<<n<<','<<m<<','<<r.e;
        for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) cout<<','<<r.p[x*n+y];
        cout<<'\n';
      } else if(c==2 || c==1) cerr<<"example n="<<n<<" mask="<<m<<" e="<<r.e<<" min="<<r.b<<'\n';
    }
    if(!all){
      double t=chrono::duration<double>(chrono::steady_clock::now()-start).count();
      auto d=gcd(minB,minE);
      cout<<n<<','<<(1u<<(n-1))<<','<<hist[0]<<','<<hist[1]<<','<<hist[2]<<','<<hist[3]<<','<<I<<','<<maxI<<','<<t<<','<<minB/d<<'/'<<minE/d<<','<<minMask<<'\n';
    }
  } else if (argc==2 && string(argv[1])=="batch"){
    string line;
    while(getline(cin,line)){
      stringstream ss(line); int n,x,y;
      if(!(ss>>n)) continue;
      vector<Edge> es; while(ss>>x){if(!(ss>>y)) return 1; es.emplace_back(x,y);}
      auto r=run(n,es,false);
      cout<<r.e<<','<<r.b<<','<<r.x<<','<<r.y<<','<<r.ideals<<'\n';
    }
  } else return 1;
}
