// SPDX-License-Identifier: Apache-2.0
// Exhaustive coupled diagonal convolution equations, no phase reversal assumed.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Q=array<int,3>;
using Word=array<int,5>;
constexpr int N=10;
struct Ring {
 int a,b; // a+b*tau, tau^2+tau=1
 Ring operator-(Ring y) const {return {a-y.a,b-y.b};}
 Ring operator*(Ring y) const {return {a*y.a+b*y.b,a*y.b+b*y.a-b*y.b};}
 bool both_nonnegative() const {
  // 2*(a+b*tau)=2*a-b +/- b*sqrt(5)
  long long u=2*a-b;
  return u>=0&&u*u>=5LL*b*b;
 }
};
Q autocorr(const Word &x){Q q{};for(int k=0;k<3;k++)for(int r=0;r<5;r++)q[k]+=x[r]*x[(r+k)%5];return q;}
array<array<vector<Q>,8>,36> domains;  // size, pointwise bound; impose only size and entry cap here.
void build(){for(int k:{6,7})for(int a=0;a<=k;a++)for(int b=0;b<=k;b++)for(int c=0;c<=k;c++)for(int d=0;d<=k;d++)for(int e=0;e<=k;e++){
 Word x{a,b,c,d,e};domains[a+b+c+d+e][k].push_back(autocorr(x));
 }for(auto &A:domains)for(auto &s:A){sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());}}
struct Grid{
 array<bitset<51>,107> d{};
 void add(const Grid &src,Q q,Q hi){for(int x=0;x<=hi[0]-q[0];x++)d[x+q[0]]|=src.d[x]<<q[1];}
 bool get(int a,int b)const{return d[a][b];}
};
using M=array<array<vector<Q>,N>,N>;
array<Q,N> needs;
array<array<int,N>,N> c;
long long nodes;
using Initial=array<array<int,N>,N>;
// On row i, remove every edge choice which has no support in that row's sum.
int prune(M &D,int i){
 const Q t=needs[i];if(t[0]<0||t[1]<0||t[2]<0) return -1;
 Q min_sum{},max_sum{};
 array<int,N-1> a{};int z=0;
 for(int j=0;j<N;j++)if(j!=i){
  if(D[i][j].empty())return -1;
  for(int k=0;k<3;k++){
   auto cmp=[k](Q x,Q y){return x[k]<y[k];};
   auto [lo,hi]=minmax_element(D[i][j].begin(),D[i][j].end(),cmp);
   min_sum[k]+=(*lo)[k];max_sum[k]+=(*hi)[k];
  }
  a[z++]=j;
 }
 for(int k=0;k<3;k++) if(t[k]<min_sum[k]||t[k]>max_sum[k])return -1;
 // Only track q0,q1; q2 is implied by q0+2q1+2q2=s^2 for each member.
 array<Grid,N> f{},b{}; f[0].d[0][0]=1;b[N-1].d[0][0]=1;
 for(int k=0;k<N-1;k++) for(Q q:D[i][a[k]])f[k+1].add(f[k],q,t);
 if(!f[N-1].get(t[0],t[1]))return -1;
 for(int k=N-2;k>=0;k--)for(Q q:D[i][a[k]])b[k].add(b[k+1],q,t);
 int ch=0;
 for(int k=0;k<N-1;k++){
  int j=a[k];auto &s=D[i][j];if(s.size()==1)continue;
  auto has=[&](Q q){
   int u=t[0]-q[0],v=t[1]-q[1]; if(u<0||v<0)return false;
   for(int x=0;x<=u;x++){
    // The low (v+1) bits of the prefix are tested against the reversed suffix.
    const auto &p=f[k].d[x];const auto &r=b[k+1].d[u-x];
    if(p.none()||r.none())continue;
    for(int y=0;y<=v;y++) if(p[y]&&r[v-y])return true;
   }
   return false;
  };
  size_t old=s.size();erase_if(s,[&](Q q){return !has(q);});
  if(s.empty())return -1;
  if(s.size()!=old){D[j][i]=s;ch|=1<<j;}
 }
 return ch;
}
bool propagate(M &D,int pending){
 while(pending){int i=__builtin_ctz(unsigned(pending));pending^=1<<i;
  int a=prune(D,i);if(a<0)return false;pending|=a;
 }return true;
}
// Complete search, returns a set of shared correlations as a witness when feasible.
bool search(M &D,int pending){
 ++nodes;
 if(!propagate(D,pending))return false;
 int i0=-1,j0=-1;size_t best=100000;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(D[i][j].size()>1&&D[i][j].size()<best){i0=i;j0=j;best=D[i][j].size();}
 if(i0<0)return true;
 for(Q q:D[i0][j0]){
  M R=D;R[i0][j0]=R[j0][i0]={q};
  if(search(R,(1<<i0)|(1<<j0))){D=move(R);return true;}
 }
 return false;
}
int main(int argc,char **argv){
 build();string mode=argc>1?argv[1]:"arc";
 if(mode!="local"&&mode!="arc"&&mode!="full")return 2;
 int m,line,p;string key;
 map<tuple<int,int,int>,array<long long,5>> sums;
 set<tuple<int,int,int>> finished;
 tuple<int,int,int> last{-1,-1,-1};
 int dindex=0;
 while(cin>>m>>line>>p>>key){
  array<Q,N> ds;for(auto &r:c)for(auto &x:r)cin>>x;
  for(auto &d:ds)for(int &x:d)cin>>x;
  if(!cin) return 3;
  // Do not skip any diagonal in local/arc modes. In full, one shared witness suffices.
  tuple t{m,line,p};if(t!=last){last=t;dindex=0;}++dindex;
  auto &cnt=sums[t];++cnt[0];if(mode=="full"&&finished.contains(t))continue;
  for(int i=0;i<N;i++){
   auto [a,b,d]=ds[i];Q q=autocorr({a,b,d,d,b});int norm=0;
   for(int h=0;h<4;h++){int u=key[10*h+i]-'0';norm+=u*u;}
   int expect[3]{106,50,50};
   for(int k=0;k<3;k++) needs[i][k]=expect[k]-norm-ds[i][k]-q[k];
  }
  M D;
  bool ok=true;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
   auto [a,b,d]=ds[i];Ring x{a-d,b-d};
   auto [e,f,g]=ds[j];Ring y{e-g,f-g};
   Ring upper=(Ring{7,0}-x)*(Ring{7,0}-y),lower=(Ring{-8,0}-x)*(Ring{-8,0}-y);
   int cap= a==2&&e==2?6:7;
   for(Q q:domains.at(c[i][j])[cap]){
    Ring h{q[0]-q[2],q[1]-q[2]};
    if(!(upper-h).both_nonnegative()||!(lower-h).both_nonnegative())continue;
    if(q[0]>min(needs[i][0],needs[j][0])||q[1]>min(needs[i][1],needs[j][1])||q[2]>min(needs[i][2],needs[j][2]))continue;
    D[i][j].push_back(q);
   }
   D[j][i]=D[i][j];ok&=!D[i][j].empty();
  }
  if(!ok)continue;
  ++cnt[1];
  if(mode=="local"){
   for(int i=0;i<N&&ok;i++){M R=D;ok=prune(R,i)>=0;}
   if(ok)++cnt[2];
  }else if(mode=="arc"){
   if(propagate(D,1023))++cnt[3];
  }else{
   nodes=0;ok=search(D,1023);cnt[4]+=nodes;
   if(ok){
    finished.insert(t);
    cout<<"witness "<<m<<' '<<line<<' '<<p<<' '<<dindex;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int u:D[i][j][0])cout<<' '<<u;
    cout<<endl;
   }
  }
 }
 for(const auto &[t,a]:sums){auto [m,l,p]=t;
  cout<<"summary "<<m<<' '<<l<<' '<<p;for(long long n:a)cout<<' '<<n;cout<<' '<<finished.contains(t)<<'\n';
 }
}
