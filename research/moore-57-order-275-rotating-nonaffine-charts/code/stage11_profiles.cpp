// SPDX-License-Identifier: Apache-2.0
// Exact projection of the affine-center subfamily onto K endpoint histograms.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Hist=array<int,10>;
using Half=array<int,12>;
using Row=array<int,10>;
constexpr array<int,5> Q{1,3,4,5,9};
int mod(int x){return (x%11+11)%11;}
bool square(int x){return find(Q.begin(),Q.end(),x)!=Q.end();}
int pow11(int a,int n){int r=1;while(n--)r=r*a%11;return r;}
Hist profile[12];
unordered_multimap<U,Half> half;
array<set<U>,3> shapes;
U pack(const Hist& h){U r=0;for(int p=0;p<10;p++)r|=U(h[p])<<(3*p);return r;}
U reflect(U h){U z=0;for(int p=0;p<10;p++)z|=((h>>(3*p))&7)<<(3*(9-p));return z;}
void select_half(int i,int n,Hist h,Half& b){
 if(i==12){half.emplace(pack(h),b);return;}
 for(int a=0;a<=min(5,n);a++){
  b[i]=a;select_half(i+1,n-a,h,b);
  bool ok=true;for(int p=0;p<10;p++){h[p]+=profile[i][p];ok&=h[p]<=5;}
  if(!ok)break;
 }
}
vector<U> feasible_shapes(const Half& b,int s){
 vector<U> out; int n=0;
 for(int k=s;k<s+6;k++)n+=b[k];
 for(int a=0;a<=5;a++)for(int c=0;c<=5-a;c++)for(int d=0;d<=5-a-c;d++){
  if(a+2*c+3*d!=n)continue;
  // For each prefix of the largest row lengths, the number of entries
  // cannot exceed the sum of the capacities capped at the prefix length.
  bool ok=true;
  for(int h=1;h<=5;h++){
   int L=min(h,d)*3+2*min(max(h-d,0),c)+min(max(h-d-c,0),a),R=0;
   for(int k=s;k<s+6;k++)R+=min(h,b[k]);
   if(L>R)ok=false;
  }
  if(ok)out.push_back(U(a+8*c+64*d));
 }
 return out;
}
void setup(){
 for(int e=2;e<=3;e++)for(int i=0;i<6;i++)for(int q:Q){
  int r=mod(q*(i==0?0:Q[i-1])+pow11(q,6-e));
  assert(r>0);++profile[(e-2)*6+i][r-1];
 }
 Half b{};select_half(0,10,{},b);
 cerr<<"half="<<half.size()<<'\n';
 for(int t=0;t<3;t++){
  Hist target{};for(int p=1;p<=10;p++)target[p-1]=5-(t==1?square(p):t==2?!square(p):false);
  U goal=pack(target);size_t n=0;
  for(auto& [h,b]:half){
   bool ok=true;for(int p=0;p<10;p++)if(((h>>(3*p))&7)>unsigned(target[p]))ok=false;
   if(!ok)continue;
   auto [x,y]=half.equal_range(reflect(goal-h));
   for(;x!=y;x++){
    ++n;
    auto a1=feasible_shapes(b,0),a2=feasible_shapes(b,6);
    auto a3=feasible_shapes(x->second,0),a4=feasible_shapes(x->second,6);
    // Type order A+, A-, B+, B-.
    for(U a:a1)for(U b:a3)for(U c:a2)for(U d:a4)shapes[t].insert(a|(b<<9)|(c<<18)|(d<<27));
   }
  }
  cerr<<"target="<<t<<" distributions="<<n<<" slot-shapes="<<shapes[t].size()<<'\n';
 }
}
bool available(const array<Row,4>& v,int i,int mask){
 if(!mask && i!=4)return false;
 if(i==4)return true;
 for(int j=0;j<10;j++)if((mask>>j&1)&&v[i][j]==0&&available(v,i+1,mask^(1<<j)))return true;
 return false;
}
int main(int argc,char**argv){
 bool list=(argc>1&&string(argv[1])=="list");
 if(argc>2)return 2;
 setup();
 for(int m=0;m<3;m++){
  ifstream in("data/stage10/compressed-"+to_string(m)+".txt");assert(in.good());
  string line,k;int j=-1;int keys=0,width=0,feas=0;size_t assignments=0;
  while(in>>line>>k){
   getline(in,line);++j;++keys;array<Row,4> v{};
   for(int i=0;i<4;i++)for(int b=0;b<10;b++)v[i][b]=k[10*i+b]-'0';
   bool ok=true;for(int b=0;b<10;b++)if(v[0][b]+v[1][b]+v[2][b]+v[3][b]>6)ok=false;
   if(!ok)continue;
   ++width;size_t seen=0;
   for(int mask=0;mask<1024;mask++)if(popcount(unsigned(mask))==5&&available(v,0,mask)&&available(v,0,1023^mask)){
    for(int variant=0;variant<1024;variant++){
     array<U,4> h{};array<int,10> t{};
     for(int b=0;b<10;b++){
      int t0=(mask>>b&1)?0:1;
      int t1=t0^((variant>>b&1)?3:0); // L={0,3}; R={1,2}
      t[b]=t1;
      for(int i=0;i<4;i++)if(v[i][b])h[i]+=1ULL<<(9*t1+3*(v[i][b]-1));
     }
     unsigned signs=0;
     for(int s=0;s<(1<<m);s++){
      bool ok=true;
      for(int i=0;i<4;i++){
       int goal=i>=2*m?0:1+((s>>(i/2)&1)^(i&1));
       if(!shapes[goal].contains(h[i])){ok=false;break;}
      }
      if(ok)signs|=1U<<s;
     }
     if(!signs)continue;
     ++seen;
     if(list){cout<<m<<' '<<j<<' '<<signs<<' ';for(auto u:t)cout<<u;cout<<'\n';}
    }
   }
   if(seen){++feas;assignments+=seen;}
   cerr<<m<<' '<<j<<' '<<seen<<'\n';
  }
  cerr<<"m="<<m<<" keys="<<keys<<" width="<<width<<" feasible="<<feas<<" assignments="<<assignments<<'\n';
 }
}
