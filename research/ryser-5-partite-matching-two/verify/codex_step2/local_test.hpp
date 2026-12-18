struct Recode{
    int id;
    int p[3];
    int row[5];
    int v[3][5];
};
unordered_map<U,Recode> isoMap;
bool positive[64][1<<15];
int image[512][5][10],ids[512];
void setUp(){
    ifstream in("pool5.txt"),okfile("good5");int id;
    string s;
    while(okfile>>id>>s){
        int code=0;
        for(int p=0;p<5;p++)code+=(s[p]-48)<<(3*p);
        positive[id][code]=true;
    }
    while(getline(in,s)){
        istringstream inp(s);string word[5];
        inp>>id;
        for(auto&v:word)inp>>v;
        Recode g;g.id=id;
        iota(g.row,g.row+5,0);
        do{
            iota(g.p,g.p+3,0);
            do{
                U key=0;
                for(int p=0;p<3;p++){
                    int mask=0;
                    for(int i=0;i<5;i++){
                        g.v[p][i]=word[g.row[i]][2+g.p[p]]-'0';
                        for(int j=0;j<i;j++)if(g.v[p][i]==g.v[p][j])mask|=bit(i*(i-1)/2+j);
                    }
                    key=(key<<16)|mask;
                }
                isoMap[key]=g;
            }while(next_permutation(g.p,g.p+3));
        }while(next_permutation(g.row,g.row+5));
    }
}
void mapping(int s){
    U key=0;
    for(int p=0;p<3;p++){
        int mask=0,i=0;
        for(int w=s;w;w^=low(w),i++){
            int j=0;
            for(int t=s^w;t;t^=low(t),j++)if(a[p][idx(t)]==a[p][idx(w)])mask|=bit(i*(i-1)/2+j);
        }
        key=(key<<16)|mask;
    }
    Recode g=isoMap.at(key);
    ids[s]=g.id;
    for(int p=0;p<3;p++){
        int shift=3*(2+g.p[p]);
        int mx=*max_element(g.v[p],g.v[p]+5);
        for(int j=0;j<10;j++)image[s][p][j]=(mx+1)<<shift;
        for(int i=0,w=s;w;w^=low(w),i++)image[s][p][a[p][idx(w)]]=g.v[p][i]<<shift;
    }
    for(int p=3;p<5;p++){
        for(int j=0;j<10;j++)image[s][p][j]=5<<(3*(p-3));
        for(int i=0,w=s;w;w^=low(w),i++)image[s][p][idx(w)]=g.row[i]<<(3*(p-3));
    }
}
bool localOk(int s,const Opt&x){
    if(sizeOf(s)!=5)return true;
    int v=x.c;
    int *p=image[s][0];
    int code=p[v%10]+image[s][1][v/10%10]+image[s][2][v/100]+image[s][3][x.left]+image[s][4][x.right];
    return positive[ids[s]][code];
}
