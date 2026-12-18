bool legalSwap(const Opt&x,const Opt&y){
    if(sizeOf(x.b|y.b)>2)return true;
    if((x.tr&y.tr)&basebits)return true;
    if(sizeOf(x.b|y.b)<2)return false;
    int B[3][9],u=idx(x.b|y.b),v=idx((x.b|y.b)^bit(u));
    memcpy(B,a,sizeof B);
    for(int p=0;p<3;p++){
        int i=x.c/(p==0?1:p==1?10:100)%10;
        int j=y.c/(p==0?1:p==1?10:100)%10;
        if(!i && !j && !(x.tr&y.tr&classbits[p]))i=10;
        B[p][u]=i;B[p][v]=j;
    }
    return accepted.count(shape(B));
}
int reach[9];
int leftfree,rightfree;
void computePaths(){
    leftfree=rightfree=0;
    for(int i=0;i<9;i++)reach[i]=bit(i);
    for(auto x:path){
        int l=(x.tr>>30)&511,r=(x.tr>>40)&511;
        if(!l)leftfree|=r;
        else if(!r)rightfree|=l;
        else reach[idx(l)]|=r;
    }
    for(int j=0;j<9;j++)for(int i=0;i<9;i++)if(reach[i]&bit(j))reach[i]|=reach[j];
    for(int i=0;i<9;i++)if(leftfree&bit(i))leftfree|=reach[i];
    for(int i=0;i<9;i++)if(reach[i]&rightfree)rightfree|=bit(i);
}
bool validpath(Opt z){
    if(!z.b)return false;
    if((leftfree || rightfree) && !(((z.tr>>30)&511)&~leftfree) && !(((z.tr>>40)&511)&~rightfree))return false;
    return legalSwap(path.back(),z);
}
