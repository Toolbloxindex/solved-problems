// Fixed nine rows. Use the checked small tables from Step 2.
#include "../codex_step2/nine5.cpp"
void scan(){abort();}
#include "../codex_step2/shape.hpp"
struct Opt { U tr; int skip,b,c,left,right; };
#include "../codex_step2/local_test.hpp"
#include "../codex_step2/ext.hpp"
using Field=vector<Opt>;
vector<string> lines;
Field opt,path;
U old,classbits[5],basebits;
Rows req;
vector<string> readLines(const string&name){
    ifstream in(name);assert(in);
    vector<string> v;string s;
    while(getline(in,s))v.push_back(s);
    assert(in.eof());
    return v;
}

// Exactly compare incidence relations inside each bucket. A collision, if any,
// retains the candidate as in the search. It cannot remove a possible row.
struct Pattern{
    int label[3][9];
    explicit Pattern(const int b[3][9]){memcpy(label,b,sizeof label);}
    bool link(const int b[3][9],int *order,int *image,int i,int unused)const{
        if(i==9)return true;
        for(int w=unused;w;w&=w-1){
            int j=idx(w);
            bool same=true;
            for(int p=0;p<3 && same;p++){
                int t=order[p];
                if(count(b[p],b[p]+9,b[p][i])!=count(label[t],label[t]+9,label[t][j]))same=false;
                for(int r=0;r<i;r++)if((b[p][r]==b[p][i])!=(label[t][image[r]]==label[t][j]))same=false;
            }
            if(same){
                image[i]=j;
                if(link(b,order,image,i+1,unused^bit(j)))return true;
            }
        }
        return false;
    }
    bool matches(const int b[3][9])const{
        int image[9],order[]={0,1,2};
        do{if(link(b,order,image,0,511))return true;}while(next_permutation(order,order+3));
        return false;
    }
};
unordered_map<U,vector<Pattern>> bucket;
unordered_map<U,bool> cache;
long long collisions;
bool present(int b[3][9]){
    auto it=bucket.find(shape(b));
    if(it==bucket.end())return false;
    for(const auto& p:it->second)if(p.matches(b))return true;
    collisions++;
    return true;
}
void put(int b[3][9],int i,int c){
    for(int p=0;p<3;p++){
        b[p][i]=c%10;c/=10;
    }
}
bool one(int i,int c){
    int b[3][9];
    memcpy(b,a,sizeof b);put(b,i,c);
    return present(b);
}
bool legalSwap(const Opt&x,const Opt&y){
    if(x.tr&y.tr&basebits)return true;
    int pos=x.b|y.b;
    if(sizeOf(pos)!=2)return sizeOf(pos)>2;
    int different=0;
    for(int p=0;p<3;p++)if(!(classbits[p]&x.tr&y.tr))different|=bit(p);
    U code=(((U(pos)<<10)|x.c)<<10|y.c)<<3|different;
    auto it=cache.find(code);
    if(it!=cache.end())return it->second;
    int i=idx(pos),j=idx(pos&(pos-1)),b[3][9];
    memcpy(b,a,sizeof b);put(b,i,x.c);put(b,j,y.c);
    for(int p=0;p<3;p++)if(!b[p][i]&&!b[p][j]&&(different&bit(p)))b[p][j]=10;
    return cache[code]=present(b);
}

// Directed arcs go from the left matched index to the right matched index.
// Index 9 denotes the source on the left and the sink on the right.
int fromSource,toSink;
void computePaths(){
    fromSource=toSink=bit(9);
    for(int k=0;k<9;k++)for(auto x:path){
        if(fromSource&bit(x.left))fromSource|=bit(x.right);
        if(toSink&bit(x.right))toSink|=bit(x.left);
    }
}
bool validpath(const Opt&z){
    if((fromSource&bit(z.left))&&(toSink&bit(z.right)))return false;
    return legalSwap(path.back(),z);
}
void init(){
    config(5,4,2,3,1);table(4);table(5);setUp();
    lines=readLines("remaining.list");
}
void setup(int id){
    assert(req.empty()&&path.empty());
    input9(lines.at(id));
    cache.clear();opt.clear();epoch++;
    U m[9];old=0;
    for(int p=0;p<5;p++)classbits[p]=1023ull<<(10*p);
    basebits=classbits[3]|classbits[4];
    for(int i=0;i<9;i++){
        m[i]=bit(30+i)|bit(40+i);
        for(int p=0;p<3;p++)m[i]|=bit(10*p+a[p][i]);
        old|=m[i];
    }
    bool allowed[512];
    for(int s=0;s<512;s++){
        allowed[s]=ok(s);
        if(allowed[s]&&sizeOf(s)==5)mapping(s);
    }
    for(int i=0;i<=cnt[0];i++)for(int j=0;j<=cnt[1];j++)for(int k=0;k<=cnt[2];k++){
        int c=i+10*j+100*k;
        U label=bit(i)|bit(10+j)|bit(20+k);
        bool has[9];
        for(int u=0;u<9;u++)has[u]=one(u,c);
        for(int l=0;l<=9;l++)for(int r=0;r<=9;r++){
            int b=(bit(l)|bit(r))&511;
            if(!b||(sizeOf(b)==1 && !has[idx(b)]))continue;
            U row=label|bit(30+l)|bit(40+r);
            int s=0;
            for(int u=0;u<9;u++)if(!(row&m[u]))s|=bit(u);
            if(!allowed[s])continue;
            Opt x{row,s,b,c,l,r};
            bool valid=true;
            for(int w=s;w;w&=w-1)
                if(!localOk(avoid[idx(w)],x)||!compatible(avoid[idx(w)],x))valid=false;
            if(valid)opt.push_back(x);
        }
    }
    sort(opt.begin(),opt.end(),[](Opt x,Opt y){
        return make_pair(sizeOf(x.tr&old),x.tr)<make_pair(sizeOf(y.tr&old),y.tr);
    });
    for(U t:m)assert(any_of(opt.begin(),opt.end(),[&](Opt x){return x.tr==t;}));
}
