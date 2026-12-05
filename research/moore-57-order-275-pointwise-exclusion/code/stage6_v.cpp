// Enumerate pointwise mixed blocks modulo column permutations only.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
using Row=array<int,10>;
array<Row,4> V;
vector<Row> rows;
void scan(int k){
    if(k==4){for(auto r:V)for(int v:r)cout<<v;cout<<'\n';return;}
    for(const auto& r:rows){
        bool ok=true;
        for(int j=0;j<10&&ok;++j){
            int sum=r[j]; bool tie=j>0;
            for(int i=0;i<k;++i){sum+=V[i][j]; if(j>0)tie&=V[i][j]==V[i][j-1];}
            ok=sum<=6 && (!tie || r[j-1]<=r[j]);
        }
        for(int i=0;i<k&&ok;++i){int dot=0;for(int j=0;j<10;++j)dot+=r[j]*V[i][j];ok=dot==10;}
        if(ok){V[k]=r;scan(k+1);}
    }
}
int main(){
    for(Row r:{Row{0,0,0,0,0,2,2,2,2,2},Row{0,0,0,0,1,1,1,2,2,3}}){
        do{rows.push_back(r);}while(next_permutation(r.begin(),r.end()));
    }
    V[0]={0,0,0,0,0,2,2,2,2,2};scan(1);
    V[0]={0,0,0,0,1,1,1,2,2,3};scan(1);
}
