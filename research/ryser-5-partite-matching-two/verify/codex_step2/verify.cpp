#define TRACE_LIB
#include "nine5.cpp"
void scan(){abort();}
#include "shape.hpp"
unordered_set<U> accepted;
struct Opt{U tr;int skip,b,c,left,right;};
#include "local_test.hpp"
#include "ext.hpp"
vector<Opt> opt;
U old;
bool enhanced,ten;
void options(){
    epoch++;old=0;opt.clear();
    for(int p=0;p<3;p++)old|=(bit(cnt[p]+1)-2)<<(10*p);
    old|=511ull<<30|511ull<<40;
    bool okset[512];
    for(int i=0;i<512;i++){okset[i]=ok(i);if(okset[i] && sizeOf(i)==5)mapping(i);}
    for(int i=0;i<=cnt[0];i++)for(int j=0;j<=cnt[1];j++)for(int k=0;k<=cnt[2];k++){
        int t=511^(masks[0][i]|masks[1][j]|masks[2][k]);
        if(sizeOf(t)>7)continue;
        U q=bit(i)|bit(10+j)|bit(20+k);
        int invalid=0;
        if(sizeOf(t)<=6){
            int B[3][9];memcpy(B,a,sizeof B);
            for(int v=0;v<9;v++){
                if(!okset[t&~bit(v)])continue;
                B[0][v]=i;B[1][v]=j;B[2][v]=k;
                if(!accepted.count(shape(B)))invalid|=bit(v);
                for(int p=0;p<3;p++)B[p][v]=a[p][v];
            }
        }
        for(int x=0;x<=9;x++)for(int y=0;y<=9;y++){
            int b=(bit(x)|bit(y))&511;
            int m=t&~b;
            if(!okset[m])continue;
            if(!b && (invalid || enhanced))continue;
            if(sizeOf(b)==1 && (invalid&b))continue;
            Opt r={q|bit(30+x)|bit(40+y),m,b,i+10*j+100*k,x,y};
            bool valid=true;
            for(int w=m;w;w^=low(w))if((enhanced && !localOk(avoid[idx(w)],r))||!compatible(avoid[idx(w)],r)){valid=false;break;}
            if(valid)opt.push_back(r);
        }
    }
    sort(opt.begin(),opt.end(),[](auto x,auto y){return make_pair(sizeOf(x.tr&old),x.tr)<make_pair(sizeOf(y.tr&old),y.tr);});
}
vector<Opt> path;
U classbits[5],basebits;
Rows req;
#include "aug.hpp"
int occ[3][10];
int C[3];
void add10(string l){
    for(int p=0;p<3;p++){
        C[p]=0;
        for(int i=0;i<10;i++)C[p]=max(C[p],occ[p][i]=l[4*i+p]-48);
    }
    old=(1023ull<<30)|(1023ull<<40);
    for(int p=0;p<3;p++)old|=(bit(C[p]+1)-2)<<(10*p);
    opt.clear();
    for(int i=0;i<=C[0];i++)for(int j=0;j<=C[1];j++)for(int k=0;k<=C[2];k++){
        int skip=0;
        for(int u=0;u<10;u++)if(i!=occ[0][u] && j!=occ[1][u] && k!=occ[2][u])skip|=bit(u);
        if(sizeOf(skip)>7)continue;
        int valid[10][10]{};
        for(int r=0;r<10;r++)for(int s=0;s<r;s++){
            int A[3][9],n=0;
            for(int u=0;u<10;u++)if(u!=r && u!=s){
                for(int p=0;p<3;p++)A[p][n]=occ[p][u];
                n++;
            }
            A[0][8]=i;A[1][8]=j;A[2][8]=k;
            valid[r][s]=valid[s][r]=accepted.count(shape(A));
        }
        for(int u=0;u<=10;u++)for(int v=0;v<=10;v++){
            int b=(bit(u)|bit(v))&1023;
            if(sizeOf(skip&~b)>5)continue;
            bool ok=true;
            for(int r=0;r<10;r++)for(int s=0;s<r;s++)if(!(b&~(bit(r)|bit(s))) && !valid[r][s])ok=false;
            if(!ok)continue;
            U t=bit(i)|bit(10+j)|bit(20+k)|bit(u<10?30+u:28)|bit(v<10?40+v:29);
            opt.push_back({t,skip&~b,b,0});
        }
    }
}
U vertexUnion(const vector<Opt>&f,U q){
    vector<const Opt*> rows;
    for(const auto&x:f)if(!(x.tr&q)){
        for(auto ptr:rows){
            const auto&y=*ptr;
            if((x.skip&y.skip) || (x.tr&y.tr&old))continue;
            if(!localOk(x.skip,y)||!localOk(y.skip,x)||!compatible(x.skip,y)||!compatible(y.skip,x))continue;
            U z=x.tr|y.tr;
            bool ok=true;
            for(auto t:req)if(!(t&z)){ok=false;break;}
            if(ok)return old&z;
        }
        rows.push_back(&x);
    }
    return 0;
}
long long visits,paired;
int height;
void checkNode(const vector<Opt>&f,istream&in,int dep){
    U q;assert(in>>q);visits++;
    height=max(height,dep);
    if(sizeOf(q)>8){
        assert(enhanced && sizeOf(~q)<=4 && !(~q&~old));
        assert(!vertexUnion(f,~q));
        paired++;
        return;
    }
    assert(!(q&~old));
    for(auto x:f){
        if(x.tr&q)continue;
        if(!ten && dep==0 && q<bit(30) && ((x.tr>>30)&1023)>((x.tr>>40)&1023))continue;
        U saved=old,backup[5];
        memcpy(backup,classbits,sizeof backup);
        U fresh=x.tr&~old;
        U rename[50]{};
        assert(!(fresh>>50));
        for(U d=fresh;d;d^=low(d)){
            U w=low((~old)&~(bit(50)-1));assert(w);
            rename[idx(d)]=w;
            x.tr=(x.tr^low(d))|w;
            old|=w;classbits[idx(d)/10]|=w;
        }
        path.push_back(x);req.push_back(x.tr);
        if(enhanced){computePaths();basebits=classbits[3]|classbits[4];}
        vector<Opt> next;next.reserve(f.size());
        for(auto y:f){
            U shared=y.tr&fresh;
            // Expand every subset of equalities to the just introduced values.
            U d=shared;
            while(true){
                Opt z=y;z.tr^=d;
                for(U t=d;t;t^=low(t))z.tr|=rename[idx(t)];
                bool keep=!enhanced || validpath(z);
                if(keep && !(x.tr&z.tr)){
                    keep=!(x.skip&z.skip);
                    if(keep && !ten)keep=compatible(x.skip,z)&&compatible(z.skip,x);
                    if(keep && enhanced)keep=localOk(x.skip,z)&&localOk(z.skip,x);
                    if(keep)for(U s:req)if(!(s&(x.tr|z.tr))){keep=false;break;}
                }
                if(keep)next.push_back(z);
                if(!d)break;
                d=(d-1)&shared;
            }
        }
        checkNode(next,in,dep+1);
        req.pop_back();path.pop_back();
        old=saved;memcpy(classbits,backup,sizeof backup);
    }
}
vector<string> readLines(string name){
    ifstream in(name);assert(in);
    vector<string> v;string s;
    while(getline(in,s))v.push_back(s);
    return v;
}
int main(int argc,char**argv){
    config(5,4,2,3,1);table(4);table(5);setUp();
    auto active=readLines("roots");assert(active.size()==14584);
    ofstream tenth(argv[1]);
    for(int stage:{1,2,3,10,5,6,7,8,9,11}){
        ten=stage==10;enhanced=(!ten && stage>=5);
        visits=paired=height=0;accepted.clear();
        for(auto &l:active){assert(l.size()==36);input9(l);accepted.insert(shape(a));}
        vector<string> pending;
        auto work=ten?readLines("tenreps"):active;
        string file=ten?"a10.cert":"proof"+to_string(stage)+".cert";
        auto cert=readLines(file);assert(cert.size()==work.size());
        for(int i=0;i<int(work.size());i++){
            auto &l=work[i];auto &record=cert[i];
            assert(record.substr(0,l.size())==l);
            if(record==l){assert(!ten);pending.push_back(l);continue;}
            if(ten)add10(l);
            else {input9(l);options();}
            for(int p=0;p<5;p++)classbits[p]=1023ull<<(10*p);
            istringstream moves(record.substr(l.size()));
            checkNode(opt,moves,0);
            string z;assert(!(moves>>z));
        }
        cout<<file<<" patterns "<<work.size()<<" pending "<<pending.size()<<" queries "<<visits<<" pair cuts "<<paired<<" height "<<height<<endl;
        if(!ten)active=pending;
        if(stage==3){
            accepted.clear();
            for(auto&l:active){input9(l);accepted.insert(shape(a));}
            for(auto&l:active){
                input9(l);options();
                for(auto x:opt)if(!x.b){
                    tenth<<l;
                    for(int p=0;p<3;p++){
                        int j=idx(x.tr&(1023ull<<(10*p)))%10;
                        int v=j?j:cnt[p]+1;
                        assert(v<=9);tenth<<v;
                    }
                    tenth<<"\n";
                }
            }
        }
    }
    assert(active==readLines("final.list"));
    cout<<"Bound on every pair projection in a counterexample is nine"<<endl;
}
