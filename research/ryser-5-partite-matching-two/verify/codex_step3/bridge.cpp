// Special triple projection for the one extra pattern in final.list.
// Regenerate all single replies. The first two columns are the two star labels.
#include "../codex_step2/seeds.hpp"
struct Reply{U tr;int skip;};
using Field=vector<Reply>;
int visits;
Rows path;
void proof(const Field& f,U old,istream& in){
    U q;assert(in>>q && !(q&~old) && sizeOf(q)<=8);visits++;
    for(auto x:f)if(!(x.tr&q)){
        // Columns 3 and 4 are identical index columns at the root.
        if(path.empty() && q<bit(20) && ((x.tr>>30)&1023)>((x.tr>>40)&1023))continue;
        U slots=x.tr&~old;
        U rename[50]{},now=old;
        assert(!(slots>>50));
        for(U d=slots;d;d&=d-1){
            U v=low(~now&~(bit(50)-1));assert(v);
            rename[idx(d)]=v;now|=v;x.tr^=low(d)|v;
        }
        Field next;
        for(auto y:f){
            U common=y.tr&slots;
            for(U match=common;;match=(match-1)&common){
                U z=y.tr^match;
                for(U w=match;w;w&=w-1)z|=rename[idx(w)];
                bool ok=true;
                if(!(z&x.tr)){
                    if(y.skip&x.skip)ok=false;
                    for(U r:path)if(!(r&(z|x.tr)))ok=false;
                }
                if(ok)next.push_back({z,y.skip});
                if(!match)break;
            }
        }
        path.push_back(x.tr);
        proof(next,now,in);
        path.pop_back();
    }
}
int main(){
    // The chosen eight rows are witnessed explicitly in inputs.py.
    int a[]={1,1,1,1,0,0,0,0},b[]={0,1,2,3,4,5,6,6};
    U m[8],old=0;
    for(int i=0;i<8;i++){
        m[i]=bit(a[i])|bit(10+b[i])|bit(20+i)|bit(30+i)|bit(40+i);
        old|=m[i];
    }
    Field f;
    for(int u=0;u<=2;u++)for(int v=0;v<=7;v++)
    for(int i=0;i<=8;i++)for(int j=0;j<=8;j++)for(int k=0;k<=8;k++){
        U z=bit(u)|bit(10+v)|bit(20+i)|bit(30+j)|bit(40+k);
        int s=0,p=0,r=0;
        for(int h=0;h<8;h++)if(!(m[h]&z)){s|=bit(h);p|=bit(a[h]);r|=bit(b[h]);}
        if(sizeOf(s)>4||min(sizeOf(p),sizeOf(r))>1)continue;
        if(sizeOf(s)==4 && max(sizeOf(p),sizeOf(r))<3)continue;
        f.push_back({z,s});
    }
    sort(f.begin(),f.end(),[&](Reply x,Reply y){
        return make_pair(sizeOf(x.tr&old),x.tr)<make_pair(sizeOf(y.tr&old),y.tr);
    });
    ifstream file("t8.cert");
    string s;
    for(int j=0;j<3;j++)assert(getline(file,s));
    istringstream moves(s);proof(f,old,moves);
    assert(!(moves>>s)&&visits==765);
    cout<<"Triple projection, candidates "<<f.size()<<" checked queries "<<visits<<endl;
}
