int aug[512][1000];
int mark[512][1000],epoch;
inline bool canadd(int s,int c){
    int n=sizeOf(s)+1;
    if(n<=3)return true;
    if(n>5)return false;
    if(mark[s][c]==epoch)return aug[s][c];
    mark[s][c]=epoch;
    U k=0;
    int x=c;
    for(int p=0;p<3;p++){
        int part=0,i=0;
        for(unsigned w=s;w;w^=low(w),i++){
            int u=masks[p][a[p][idx(w)]];
            int b=0;
            for(unsigned v=s^w;v;v^=low(v),b++)if(u&low(v))part|=1<<(i*(i-1)/2+b);
            if(a[p][idx(w)]==x%10)part|=1<<((n-1)*(n-2)/2+i);
        }
        x/=10;
        k=(k<<16)|part;
    }
    aug[s][c]=good[n].count(k);
    return aug[s][c];
}
bool compatible(int s,const Opt&x){
    return !(s&x.skip) && canadd(s&~x.b,x.c);
}
