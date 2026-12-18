using Sig=uint64_t;
U mix(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ull; x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);
}
U shape(const int A[3][9]){
    U vals[3][12]{};
    for(int p=0;p<3;p++)for(int i=0;i<9;i++)vals[p][A[p][i]]++;
    U key=0;
    for(int j=0;j<3;j++){
        U z[3][12]{};
        for(int i=0;i<9;i++){
            U t=0;
            for(int p=0;p<3;p++)t+=mix(vals[p][A[p][i]]);
            t=mix(t);
            for(int p=0;p<3;p++)z[p][A[p][i]]+=t;
        }
        key=0;
        for(int p=0;p<3;p++){
            U s=0;
            for(int i=0;i<=10;i++)s+=mix(z[p][i]);
            key+=mix(s);
            for(int i=0;i<=10;i++)vals[p][i]=z[p][i]+s;
        }
    }
    return key;
}
void input9(const string &line){
    memset(cnt,0,sizeof cnt);
    memset(masks,0,sizeof masks);
    for(int p=0;p<3;p++)for(int i=0;i<9;i++){
        int t=a[p][i]=line[4*i+p]-48;
        assert(1<=t && t<=9);
        masks[p][t]|=bit(i);
        cnt[p]=max(cnt[p],t);
    }
    for(int i=0;i<9;i++)avoid[i]=511^(masks[0][a[0][i]]|masks[1][a[1][i]]|masks[2][a[2][i]]);
}
