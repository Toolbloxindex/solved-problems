// SPDX-License-Identifier: Apache-2.0
// Independent direct DFS disproof for stabilized pair (0,2) on expanded cases.
// Input lines: ten concrete types followed by sign bits (as in cross.jsonl).
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,10>;
constexpr Row d0{0,0,0,0,1,1,1,2,2,2},d2{0,0,0,2,1,1,2,1,0,2};
constexpr array<int,5> Q{1,3,4,5,9};
int mod(int x){return (x%11+11)%11;}
bool square(int x){return find(Q.begin(),Q.end(),x)!=Q.end();}
int power(int q,int z){int p=1;while(z--)p=p*q%11;return p;}
struct Opt{int mask;Row hist;int plus;};
using Dom=array<vector<Opt>,10>;
Dom build(const Row& deg,const string& key,const Row* partner=nullptr){
 Dom D;
 for(int b=0;b<10;b++){
  int type=key[b]-'0',sgn=(type%2)?-1:1,e=2+type/2;
  for(int m=0;m<(1<<11);m++){
   if(__builtin_popcount(unsigned(m))!=deg[b])continue;
   bool ok=true;for(int u=1;u<11;u++)if((m>>u&1)&&!square(mod(sgn*u)))ok=false;
   if(!ok)continue;
   Opt a{m,{},0};
   for(int u=0;u<11;u++)if(m>>u&1)for(int q:Q){
    int p=mod(q*u+sgn*power(q,6-e));assert(p);a.hist[p-1]++;
   }
   if(partner){
    if(m&(*partner)[b])continue;
    for(int u=0;u<11;u++)if((*partner)[b]>>u&1)for(int w=0;w<11;w++)if(m>>w&1)a.plus+=square(mod(u-w));
   }
   D[b].push_back(a);
  }
 }
 return D;
}
struct Seq{
 Dom d; Row order{};array<Row,11> lo{},hi{};array<int,11> lp{},hp{};bool good=true;
 Seq(Dom x):d(move(x)){
  for(int i=0;i<10;i++){order[i]=i;good&=!d[i].empty();}
  if(!good)return;
  sort(order.begin(),order.end(),[&](int i,int j){return d[i].size()<d[j].size();});
  for(int j=9;j>=0;j--){
   for(int p=0;p<10;p++){
    auto [a,b]=minmax_element(d[order[j]].begin(),d[order[j]].end(),[&](auto a,auto b){return a.hist[p]<b.hist[p];});
    lo[j][p]=lo[j+1][p]+a->hist[p];hi[j][p]=hi[j+1][p]+b->hist[p];
   }
   auto [a,b]=minmax_element(d[order[j]].begin(),d[order[j]].end(),[](auto a,auto b){return a.plus<b.plus;});
   lp[j]=lp[j+1]+a->plus;hp[j]=hp[j+1]+b->plus;
  }
 }
 template<typename F>bool run(const F& visit,int j,Row target,int p,Row& w){
  if(!good||p<lp[j]||p>hp[j])return false;
  for(int r=0;r<10;r++)if(target[r]<lo[j][r]||target[r]>hi[j][r])return false;
  if(j==10)return visit(w);
  int b=order[j];
  for(const auto& a:d[b]){
   Row t;for(int r=0;r<10;r++)t[r]=target[r]-a.hist[r];w[b]=a.mask;
   if(run(visit,j+1,t,p-a.plus,w))return true;
  }
  return false;
 }
};
Row goal(int sign){Row w;for(int r=0;r<10;r++)w[r]=5-int(square(r+1)==(sign==1));return w;}
int main(){
 string key;int s,total=0;
 while(cin>>key>>s){
  assert(key.size()==10&&s>=0&&s<4);int a=(s&1)?-1:1,b=(s&2)?-1:1;
  Row r{},w{};long long n=0;
  auto result=Seq(build(d0,key)).run([&](const Row& t){
   ++n;
   return Seq(build(d2,key,&t)).run([](const Row&){return true;},0,goal(b),5,w);
  },0,goal(a),0,r);
  assert(!result);assert(n>0);++total;
  cout<<key<<' '<<s<<" first-row possibilities="<<n<<" pair solutions=0\n";
 }
 cout<<"verified cases="<<total<<'\n';assert(total==78);
}
