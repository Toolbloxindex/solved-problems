// Independent orbit checker: no orbit construction, no combinadic ranks.
// Input: m and number of representatives, then (mask, stated orbit size) pairs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main() {
    int m,n;if(!(cin>>m>>n)||m<0||m>35||n<1)return 1;
    array<int,35> part{}; array<int,256> id{};
    // A wing is represented here by its 4-side containing coordinate 0.
    // The index order nevertheless matches the smaller-of-two mask convention.
    int k=0;
    for (int s=0;s<128;++s) if(popcount(unsigned(s))==4) {
        int t=s&1?s:s^255;part[k]=t;id[t]=id[t^255]=k;++k;
    }
    if(k!=35)return 2;
    vector<array<uint64_t,35>> maps;
    array<int,8> order{0,1,2,3,4,5,6,7};
    uint64_t fixsum=0;
    do {
        array<uint64_t,35> row{};
        for(int j=0;j<35;++j){int s=0;for(int i=0;i<8;++i)s|=((part[j]>>order[i])&1)<<i;row[j]=1ULL<<id[s];}
        maps.push_back(row);
        // Burnside cross-check by the polynomial product over cycles.
        uint64_t seen=0;array<uint64_t,36> dp{};dp[0]=1;
        for(int j=0;j<35;++j)if(!(seen>>j&1)){
            int z=j,len=0;
            do {seen|=1ULL<<z;++len;z=countr_zero(row[z]);}while(z!=j);
            for(int a=m;a>=len;--a)dp[a]+=dp[a-len];
        }
        fixsum+=dp[m];
    }while(next_permutation(order.begin(),order.end()));
    if(maps.size()!=40320||fixsum%40320||fixsum/40320!=uint64_t(n))return 3;
    uint64_t prev=0,total=0;
    for(int r=0;r<n;++r) {
        uint64_t v,sz;if(!(cin>>v>>sz)||v>=(1ULL<<35)||popcount(v)!=m||(r&&v<=prev)||!sz)return 4;
        prev=v; int stab=0;
        vector<int> bits; for(auto x=v;x;x&=x-1)bits.push_back(countr_zero(x));
        for(const auto& map:maps) {
            uint64_t w=0;for(int j:bits)w|=map[j];
            if(w<v){cerr<<"not canonical ("<<v<<" -> "<<w<<")\n";return 5;}
            stab+=w==v;
        }
        if(stab*sz!=40320)return 6;
        total+=sz;
    }
    uint64_t c=1;for(int i=1;i<=m;++i)c=c*(36-i)/i;
    if(cin>>prev||total!=c)return 7;
    cout<<"orbit replay: "<<n<<" distinct minima, sizes sum to "<<total<<" = C(35,"<<m<<"), Burnside agrees\n";
}
