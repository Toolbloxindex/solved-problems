#include <bits/stdc++.h>
using namespace std;
using U = uint64_t;
using Rows = vector<U>;
int R, N, baseCount, bound, matching;
U col[6];
inline U bit(int i){ assert(i>=0 && i<64); return U(1)<<i; }
inline U low(U m){ return m & -m; }
inline int idx(U m){ return __builtin_ctzll(m); }
inline int sizeOf(U m){return __builtin_popcountll(m);}
inline U vertex(int p, int i){return bit(i*R+p);}
void config(int r,int n,int b,int k,int m){
    R=r; N=n; baseCount=b; bound=k; matching=m;
    for(int i=0;i<64;i++) col[i%R]|=bit(i);
}
struct Catalog{
    vector<vector<int>> parts;
    vector<U> agrees;
    U all=0;
    vector<vector<int>> images;
    vector<Rows> seeds;
    unordered_set<U> marked;
    long long valid=0;
    void partition(vector<int>&a,int mx){
        if(int(a.size())==N){
            U h=0;
            for(int i=0;i<N;i++)for(int j=0;j<i;j++)
                if(a[i]==a[j]) h|=bit(i*(i-1)/2+j);
            parts.push_back(a);
            agrees.push_back(h);
            return;
        }
        for(int v=0;v<=mx+1;v++){
            a.push_back(v);partition(a,max(mx,v));a.pop_back();
        }
    }
    void perms(){
        unordered_map<U,int> dict;
        for(int i=0;i<(int)parts.size();i++)dict[agrees[i]]=i;
        vector<int>a(N);iota(a.begin(),a.end(),0);
        do{
            vector<int> t;
            for(const auto&v:parts){
                U s=0;
                for(int i=0;i<N;i++)for(int j=0;j<i;j++)
                    if(v[a[i]]==v[a[j]])s|=bit(i*(i-1)/2+j);
                t.push_back(dict.at(s));
            }
            images.emplace_back(move(t));
        }while(next_permutation(a.begin(),a.end()));
    }
    bool validPattern(U h){
        if(matching==1)return h==all;
        for(int i=2;i<N;i++)for(int j=1;j<i;j++)
            if(!(h&bit(i*(i-1)/2+j)))
                for(int k=0;k<j;k++)
                    if(!(h&(bit(i*(i-1)/2+k)|bit(j*(j-1)/2+k))))return false;
        return true;
    }
    U key(const array<int,4>&a){
        U code=0;
        for(int j=0;j<R-baseCount;j++)code=code*parts.size()+a[j];
        return code;
    }
    void visit(array<int,4>&a,int d,int start,U h){
        if(d==R-baseCount){
            if(!validPattern(h))return;
            valid++;
            if(marked.count(key(a)))return;
            for(auto&perm:images){
                array<int,4> t{};
                for(int i=0;i<d;i++){
                    int j=i,v=perm[a[i]];
                    while(j && t[j-1]>v){ t[j]=t[j-1]; j-=1;}
                    t[j]=v;
                }
                marked.insert(key(t));
            }
            Rows z(N,0);
            for(int i=0;i<N;i++){
                for(int j=0;j<baseCount;j++)z[i]|=vertex(j,i);
                for(int j=0;j<d;j++)z[i]|=vertex(j+baseCount,parts[a[j]][i]);
            }
            seeds.push_back(z);
            return;
        }
        for(int i=start;i<(int)parts.size();i++){
            a[d]=i;
            visit(a,d+1,i,h|agrees[i]);
        }
    }
    void run(){
        assert(N<=7 && R-baseCount<=4);
        all=bit(N*(N-1)/2)-1;
        vector<int> a;partition(a,-1);perms();
        array<int,4> t{};
        visit(t,0,0,0);
        assert(valid==(long long)marked.size());
        cout<<"catalog "<<R<<" "<<N<<" "<<baseCount<<" "<<bound<<" "<<matching
            <<" partitions "<<parts.size()<<" multisets "<<valid<<" seeds "<<seeds.size()<<endl;
    }
};
