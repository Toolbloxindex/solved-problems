#define TRACE_LIB
#include "nine5.cpp"
#include "shape.hpp"
struct Root {
    int b[3][9],d[3][9],mx[3];
    void load(){
        for(int p=0;p<3;p++){
            mx[p]=0;
            for(int i=0;i<9;i++){
                b[p][i]=a[p][i];d[p][i]=sizeOf(masks[p][a[p][i]]);
                mx[p]=max(mx[p],d[p][i]);
            }
        }
    }
    bool link(const Root &r,int *u,int i,int rest)const{
        if(i==9)return true;
        for(int w=rest;w;w^=low(w)){
            int j=idx(w);
            bool match=true;
            for(int p=0;p<3;p++){
                if(d[p][i]!=r.d[u[p]][j]){match=false;break;}
                for(int l=0;l<i;l++)if((b[p][i]==b[p][l])!=(r.b[u[p]][j]==r.b[u[p]][mp[l]])){match=false;break;}
                if(!match)break;
            }
            if(match){
                mp[i]=j;
                if(link(r,u,i+1,rest^low(w)))return true;
            }
        }
        return false;
    }
    mutable int mp[9]{};
    bool equiv(const Root&r)const{
        int u[]={0,1,2};
        do{
            if(mx[0]==r.mx[u[0]] && mx[1]==r.mx[u[1]] && mx[2]==r.mx[u[2]] && link(r,u,0,511))return true;
        }while(next_permutation(u,u+3));
        return false;
    }
};
unordered_map<U,vector<Root>> roots;
unordered_set<U> usedRoots;
bool cheap(const Rows&c,U q,U ban,int k,int i){
    for(;i<(int)c.size();i++)if(!(c[i]&q)){
        if(!k)return false;
        for(U t=c[i]&~ban;t;t^=low(t)){
            if(cheap(c,q|low(t),ban,k-1,i+1))return true;
            ban|=low(t);
        }
        return false;
    }
    return true;
}
void scan(){
    tested++;
    for(int i=0;i<9;i++)if(!ok(avoid[i]))return;
    passed++;
    version++;
    Rows c;U must=0;
    for(int i=0;i<=cnt[0];i++)for(int j=0;j<=cnt[1];j++)for(int k=0;k<=cnt[2];k++){
        U q=(i?bit(i):0)|(j?bit(10+j):0)|(k?bit(20+k):0);
        if(q&must)continue;
        int t=511^(masks[0][i]|masks[1][j]|masks[2][k]);
        if(sizeOf(t)<=7 && rankDef(t)<=2){
            assert(q);
            if(sizeOf(q)==1)must|=q;
            else c.push_back(q);
        }
    }
    if(sizeOf(must)<=8){
        partition(c.begin(),c.end(),[](U x){return sizeOf(x)==2;});
        if(cheap(c,must,0,8-sizeOf(must),0))return;
    }
    leftover++;
    Root r;r.load();
    U key=shape(a);
    bool found=false;
    for(const Root &v:roots.at(key))if(r.equiv(v)){found=true;break;}
    assert(found);
    usedRoots.insert(key);
}
int main(int argc,char**argv){
    config(5,4,2,3,1);
    table(4);table(5);
    ifstream in("roots");
    string line;
    while(getline(in,line)){
        assert(line.size()==36);input9(line);
        Root r;r.load();
        for(const auto&v:roots[shape(a)])assert(!r.equiv(v));
        roots[shape(a)].push_back(r);
    }
    assert(roots.size()==14482);
    memset(masks,0,sizeof masks);
    memset(avoid,0,sizeof avoid);
    shard=atoi(argv[1]);
    firstPart(0,0,9);
    cout<<"shard "<<shard<<" tested "<<tested<<" rows "<<passed<<" label "<<leftover<<" keys "<<usedRoots.size()<<endl;
}
