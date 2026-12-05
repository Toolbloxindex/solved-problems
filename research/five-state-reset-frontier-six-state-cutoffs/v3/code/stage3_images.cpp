// Enumerate minimal one-letter image antichains, with no length-two reset.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using B=array<U,4>;
int n,q; U domain, supers[64], compatible[64], ranks[7];
int fact[7]={1,1,2,6,24,120,720};
vector<vector<int>> partitions;
B prohibited[64], class_bits[7];
long long total, sync_counts[46656];
int best, top_cut; vector<U> winners;
U b(int s){return U(1)<<s;}
void part(int i,vector<int>& groups){
    if(i==n){partitions.push_back(groups); return;}
    for(size_t j=0;j<groups.size();++j){groups[j]^=1<<i; part(i+1,groups); groups[j]^=1<<i;}
    groups.push_back(1<<i); part(i+1,groups); groups.pop_back();
}
void dfs(U avail,U ups,B bad){
    if(ups){
        ++total;
        int alphabet=-1; // exclude identity, present in every nonempty saturation
        for(int r=2;r<=n;++r){
            int images=popcount(ups&ranks[r]); if(!images)continue;
            int k=0;
            for(int w=0;w<4;++w)k+=popcount(class_bits[r][w]&~bad[w]);
            alphabet+=images*k*fact[r];
        }
        if(alphabet>best){best=alphabet;winners.clear();}
        if(alphabet==best)winners.push_back(ups);
        if(top_cut>0 && alphabet>=top_cut)cout<<"candidate "<<ups<<" "<<alphabet<<'\n';
    }
    while(avail){
        int s=countr_zero(avail); avail&=avail-1;
        B b2=bad;
        for(int j=0;j<4;++j)b2[j]|=prohibited[s][j];
        dfs(avail&compatible[s], ups|supers[s], b2);
    }
}
int main(int argc,char**argv){
    if(argc<2 || argc>3)return 2;
    n=atoi(argv[1]); if(n<2||n>6)return 2; q=(1<<n)-1;
    if(argc==3)top_cut=atoi(argv[2]);
    vector<int> groups; part(0,groups);
    for(int s=1;s<=q;++s){
        int r=popcount(unsigned(s)); ranks[r]|=b(s); if(r<2)continue;
        domain|=b(s);
        for(int t=1;t<=q;++t)if((s&t)==s)supers[s]|=b(t);
        else if((s&t)!=t)compatible[s]|=b(t);
        for(unsigned i=0;i<partitions.size();++i)
            for(int block:partitions[i])if((block&s)==s)prohibited[s][i/64]|=b(i%64);
    }
    for(unsigned i=0;i<partitions.size();++i)class_bits[partitions[i].size()][i/64]|=b(i%64);
    dfs(domain,0,{});
    cout<<"n="<<n<<" nonempty_upsets="<<total<<" best="<<best<<" winners="<<winners.size()<<'\n';
    for(U u:winners)cout<<"winner "<<u<<'\n';
}
