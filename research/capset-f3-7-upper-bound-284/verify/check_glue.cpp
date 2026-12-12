// Exhaust all C containing 0, with no orbit reduction. Grow B by inclusion.
#include <initializer_list>
#include <cassert>
#include <cstdio>
using Bits=__uint128_t;
constexpr Bits all=(Bits(1)<<81)-1;
constexpr Bits bit(int x){return Bits(1)<<x;}
int size(Bits x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int first(Bits x){return (unsigned long long)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int minus_sum(int x,int y){
    if(!x&&!y)return 0;
    return (6-(x%3)-(y%3))%3+3*minus_sum(x/3,y/3);
}
Bits blocked[81][81],avail[81];
bool extend(Bits X,int need,Bits taken){
    if(need<=1)return size(X)>=need;
    while(size(X)>=need) {
        int p=first(X); X&=X-1;
        Bits next=X;
        for(Bits t=taken;t;t&=t-1)next&=~blocked[p][first(t)];
        if(extend(next,need-1,taken|bit(p)))return true;
    }
    return false;
}
bool visit(Bits C,Bits rest,int need,Bits B,int b){
    if(!need)return extend(B,b,0);
    if(size(B)<=b+1&&!extend(B,b,0))return false;
    while(size(rest)>=need){
        int p=first(rest); rest&=rest-1;
        Bits newB=B&avail[p];
        if(size(newB)<b)continue;
        Bits next=rest;
        for(Bits t=C;t;t&=t-1)next&=~blocked[p][first(t)];
        if(visit(C|bit(p),next,need-1,newB,b))return true;
    }
    return false;
}
int main(){
    Bits Q=0;
    for(int i=0;i<81;i++){
        int s=0;
        for(int j=0;j<81;j++)blocked[i][j]=bit(minus_sum(i,j));
        for(int j=i/3;j;j/=3)s+=(j%3!=0);
        if(i && (s+2*(i%3!=0))%3==0)Q|=bit(i);
    }
    assert(size(Q)==20);
    for(int a:{19,20}){
        Bits A=a==20?Q:Q&(Q-1);
        for(int p=0;p<81;p++){
            avail[p]=all;
            for(Bits t=A;t;t&=t-1)avail[p]&=~blocked[p][first(t)];
        }
        for(int c=7;c>=44-2*a;c--){
            int b=44-a-c;
            assert(!visit(1,all-1,c-1,avail[0],b));
            printf("%d %d %d excluded\n",a,b,c);fflush(stdout);
        }
    }
}
