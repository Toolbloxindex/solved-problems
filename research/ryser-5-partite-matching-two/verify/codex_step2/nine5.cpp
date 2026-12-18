#include "seeds.hpp"
unordered_set<U> good[7];
void table(int n){
    N=n; Catalog c;c.run();
    ifstream in("probe"+to_string(n)+".txt");
    for(auto h:c.seeds){
        string line;getline(in,line);assert(in);
        if(line!="?")continue;
        vector<int>a(n); iota(a.begin(),a.end(),0);
        do{
            int t[3]={};
            for(int i=1;i<n;i++)for(int j=0;j<i;j++)
                for(int p=0;p<3;p++)if(h[a[i]]&h[a[j]]&col[p+2])
                    t[p]|=1<<(i*(i-1)/2+j);
            sort(t,t+3);
            do{good[n].insert((U(t[0])<<32)|(U(t[1])<<16)|t[2]);}while(next_permutation(t,t+3));
        }while(next_permutation(a.begin(),a.end()));
    }
}
int a[3][9],masks[3][10],cnt[3],avoid[9];
inline bool ok(unsigned s){
    int n=sizeOf(s);if(n>=6)return false;
    for(unsigned w=s;w;w^=low(w))if(avoid[idx(w)]&s)return false;
    if(n<=3)return true;
    U k=0;
    for(int p=0;p<3;p++){
        int part=0,i=0;
        for(unsigned w=s;w;w^=low(w),i++){
            int u=masks[p][a[p][idx(w)]];
            int b=0;
            for(unsigned v=s^w;v;v^=low(v),b++)if(u&low(v))part|=1<<(i*(i-1)/2+b);
        }
        k=(k<<16)|part;
    }
    return good[n].count(k);
}
int memo[512],stamp[512],version=0;
// Minimum number of row deletions, clipped at three.
int rankDef(int s){
    if(stamp[s]==version)return memo[s];
    stamp[s]=version;
    if(ok(s))return memo[s]=0;
    int val=3;
    for(int w=s;w;w^=low(w)){
        int b=1+rankDef(s^low(w));val=min(val,b);if(val==1)break;
    }
    return memo[s]=val;
}
long long tested,passed,leftover;
void scan();
// Lexicographic row order and first-occurrence names in columns two and three.
void gen(int p,int i,int high,int degree){
    if(i==9){
        int mx=0;
        for(int j=1;j<=high;j++)mx=max(mx,sizeOf(masks[p][j]));
        cnt[p]=high;
        if(p==2)scan();
        else gen(p+1,0,0,mx);
        return;
    }
    int start=1;
    if(i && a[0][i]==a[0][i-1] && (p==1 || a[1][i]==a[1][i-1]))start=a[p][i-1];
    for(int j=start;j<=high+1;j++){
        if(sizeOf(masks[p][j])>=degree)continue;
        if(p==2){
            int d=(bit(i)-1)&~(masks[0][a[0][i]]|masks[1][a[1][i]]|masks[2][j]);
            bool fail=false;
            for(int t=d;t;t^=low(t))if(avoid[idx(t)]&d){fail=true;break;}
            if(fail)continue;
            avoid[i]=d;
            for(int t=d;t;t^=low(t))avoid[idx(t)]|=bit(i);
        }
        a[p][i]=j;masks[p][j]|=bit(i);
        gen(p,i+1,max(j,high),degree);
        masks[p][j]^=bit(i);
        if(p==2)for(int t=avoid[i];t;t^=low(t))avoid[idx(t)]^=bit(i);
    }
}
int shard;void firstPart(int h,int s,int last){
    if(s==9){
        cnt[0]=h;
        gen(1,0,0,sizeOf(masks[0][1]));

        return;
    }
    for(int n=min(last,9-s);n>0;n-=1){if(!s && shard && n!=shard)continue;
        masks[0][h+1]=(bit(n)-1)<<s;
        for(int i=s;i<s+n;i++)a[0][i]=h+1;
        firstPart(h+1,s+n,n);
        masks[0][h+1]=0;
    }
}
