// Stage 3 extension of the campaign's Stage 2 exact box cover.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I = int64_t; using W=__int128_t;
constexpr int Q=65536, NPT=11, M=32, SZ=M*M, NW=SZ/64;
struct B { int l=0,h=Q; int width()const{return h-l;} };
struct P { B x,y; };
using Box=array<P,NPT>;
#include "cover11_corners.h"
struct Bits {
    array<uint64_t,NW> w{};
    void set(int i){w[i/64]|=1ULL<<(i%64);}
    void andeq(const Bits &b){for(int j=0;j<NW;j++)w[j]&=b.w[j];}
    void remove(const Bits &b){for(int j=0;j<NW;j++)w[j]&=~b.w[j];}
    int count() const {int n=0;for(auto x:w)n+=popcount(x);return n;}
    int take(){for(int j=0;j<NW;j++)if(w[j]){int i=countr_zero(w[j]);w[j]&=w[j]-1;return j*64+i;}return -1;}
};
struct Totals { I outer=0, direct=0, graph=0, cols=0, clique=0, local=0, graph_closed=0, unknown=0; };
int F,rn,rd; // doubled area rn/rd: 23/250 or 221/2500
I rho_q2,rho_4q2; // floors of rho Q^2 and 4 rho Q^2
array<P,SZ> cells, clipped; vector<Bits> tri(SZ*SZ); vector<char> ready(SZ*SZ);
vector<Bits> edge(SZ); array<int,NPT> chosen; Totals t;
array<B*,6> vars(Box &s) {
    if(F==4)return {&s[2].y,&s[3].x};
    if(F==5)return {&s[1].y,&s[2].x,&s[3].y,&s[4].x};
    return {&s[0].y,&s[1].y,&s[2].x,&s[3].x,&s[4].y,&s[5].x};
}
int dims(){return F==4?2:F==5?4:6;}
B pt(int x){return B{x,x};}
Box root(){Box s{};if(F==4){s[0]={pt(0),pt(0)};s[1]={pt(Q),pt(0)};s[2].x=pt(0);s[3].y=pt(Q);}
else if(F==5){s[0]={pt(0),pt(0)};s[1].x=pt(0);s[2].y=pt(0);s[3].x=pt(Q);s[4].y=pt(Q);}
else {s[0].x=s[1].x=s[2].y=s[3].y=pt(0);s[4].x=s[5].y=pt(Q);}return s;}
I det(I ax,I ay,I bx,I by,I cx,I cy){return (bx-ax)*(cy-ay)-(by-ay)*(cx-ax);}
bool fast_small(const P &a,const P &b,const P &c){
    // Center expansion in units 1/(2Q), so radii equal the widths at scale Q.
    I ax=a.x.l+a.x.h,ay=a.y.l+a.y.h,bx=b.x.l+b.x.h,by=b.y.l+b.y.h,cx=c.x.l+c.x.h,cy=c.y.l+c.y.h;
    I v=abs(det(ax,ay,bx,by,cx,cy)); if(v>rho_4q2)return false;
    I aw=a.x.width(),ah=a.y.width(),bw=b.x.width(),bh=b.y.width(),cw=c.x.width(),ch=c.y.width();
    I e=abs(by-cy)*aw+abs(bx-cx)*ah+abs(cy-ay)*bw+abs(cx-ax)*bh+abs(ay-by)*cw+abs(ax-bx)*ch;
    I q=aw*(bh+ch)+bw*(ah+ch)+cw*(ah+bh);
    if(v+e+q<=rho_4q2) return true;
    if(v+e-q>rho_4q2) return false;
    // Exact extrema: at each a,b vertex, choose c's two coordinates independently.
    for(int x:{a.x.l,a.x.h})for(int y:{a.y.l,a.y.h})for(int X:{b.x.l,b.x.h})for(int Y:{b.y.l,b.y.h}){
        I dx=X-x,dy=Y-y;
        I max=dx*((dx>=0?c.y.h:c.y.l)-y)-dy*((dy>=0?c.x.l:c.x.h)-x);
        I min=dx*((dx>=0?c.y.l:c.y.h)-y)-dy*((dy>=0?c.x.h:c.x.l)-x);
        if(max>rho_q2||min< -rho_q2)return false;
    }
    return true;
}
bool small(const P &a,const P &b,const P &c){
    bool result=fast_small(a,b,c);
#ifdef AUDIT_CORNERS
    if(result && !corner_small(a,b,c,rho_q2)) abort();
#endif
    return result;
}
// Small-n strip cuts. Each cut is necessary for a hypothetical strict counterexample.
bool propagate(Box &s){
    int i0=0,i1=F==4?2:1,j0=F==6?2:0,j1=F==6?3:F==5?2:1;
    auto le=[](B &a,B &b){a.h=min(a.h,b.h);b.l=max(a.l,b.l);};
    if(F==5){le(s[3].y,s[1].y);le(s[4].x,s[2].x);}
    if(F==6){le(s[0].y,s[4].y);le(s[4].y,s[1].y);le(s[2].x,s[5].x);le(s[5].x,s[3].x);}
    int L=s[i1].y.h-s[i0].y.l,D=s[j1].x.h-s[j0].x.l;
    if(L<=0||D<=0)return false;
    // delta_8 <= 181/2500, area after removing either flush pair.
    I u=I(rd)*L-I(rn)*Q,v=I(rd)*D-I(rn)*Q;
    if(u<=0||v<=0||I(362)*u<=I(2500)*rn*L||I(362)*v<=I(2500)*rn*D)return false;
    // Both flush pairs removed: 8 remaining for F4/5, 7 for F6.
    if(W(2*(F==6?7:181))*u*v<=W(F==6?80:2500)*rn*rd*L*D)return false;
    int px=I(rn)*Q*Q/(I(rd)*L),py=I(rn)*Q*Q/(I(rd)*D);
    for(int i=0;i<NPT;i++){
        if(i!=i0&&i!=i1)s[i].x.l=max(s[i].x.l,px);
        if(i!=j0&&i!=j1)s[i].y.l=max(s[i].y.l,py);
        if(s[i].x.l>s[i].x.h||s[i].y.l>s[i].y.h)return false;
    }
    return true;
}
const Bits& trmask(int i,int j){
    assert(i<j);int off=i*SZ+j;
    if(!ready[off]){for(int k=j+1;k<SZ;k++)if(!small(cells[i],cells[j],cells[k]))tri[off].set(k);ready[off]=1;}
    return tri[off];
}
bool cut(const Box &s,int n){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(small(s[i],s[j],s[k]))return true;return false;}
// Round outwards; signed affine relaxation in exact units of 1/(2Q).
I floor_div(I n,I d){assert(d>0);return n/d-(n<0&&n%d!=0);}
I ceil_div(I n,I d){return -floor_div(-n,d);}
bool contract(P &a,P &b,P &c){
    array<B*,6> z{&a.x,&a.y,&b.x,&b.y,&c.x,&c.y};
    I ax=a.x.l+a.x.h,ay=a.y.l+a.y.h,bx=b.x.l+b.x.h,by=b.y.l+b.y.h,cx=c.x.l+c.x.h,cy=c.y.l+c.y.h;
    I v=det(ax,ay,bx,by,cx,cy), e=0;
    array<I,6> g{by-cy,cx-bx,cy-ay,ax-cx,ay-by,bx-ax};
    array<I,6> w;
    for(int j=0;j<6;j++){w[j]=z[j]->width();e+=w[j]*abs(g[j]);}
    I q=w[0]*(w[3]+w[5])+w[2]*(w[1]+w[5])+w[4]*(w[1]+w[3]);
    if(abs(v)>rho_4q2+e+q)return true; // constraint everywhere satisfied at the relaxed threshold
    if(abs(v)+e+q<=rho_4q2){
#ifdef AUDIT_CORNERS
        if(!corner_small(a,b,c,rho_q2)) abort();
#endif
        return false;
    }
    if(abs(v)-e-q< -rho_4q2)return !small(a,b,c); // cannot force a sign cheaply
    if(v<0){v=-v;for(I &x:g)x=-x;}
    for(int j=0;j<6;j++)if(w[j]&&g[j]){
#ifdef AUDIT_CORNERS
        B old=*z[j];
#endif
        I c0=z[j]->l+z[j]->h;
        I k=rho_4q2-v-q-e+abs(g[j])*w[j];
        if(g[j]>0)z[j]->l=max<I>(z[j]->l,floor_div(k+g[j]*c0,2*g[j]));
        if(g[j]<0)z[j]->h=min<I>(z[j]->h,ceil_div(-k-g[j]*c0,-2*g[j]));
#ifdef AUDIT_CORNERS
        B updated=*z[j];
        if(updated.l>old.l){*z[j]={old.l,min(old.h,updated.l)};if(!corner_small(a,b,c,rho_q2)) abort();}
        if(updated.h<old.h){*z[j]={max(old.l,updated.h),old.h};if(!corner_small(a,b,c,rho_q2)) abort();}
        *z[j]=updated;
#endif
        if(z[j]->l>z[j]->h)return false;
    }
    return true;
}
int passes, partial;
bool tighten(Box &s,int n,int rounds){
    for(int k=0;k<rounds;k++){
        if(!propagate(s))return false;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int l=j+1;l<n;l++)if(!contract(s[i],s[j],s[l]))return false;
    }
    return true;
}
int refine(Box s,int &cap){
    if(cap<=0)return 0;
    --cap;++t.local;
    if(passes ? !tighten(s,NPT,passes) || cut(s,NPT) : !propagate(s)||cut(s,NPT))return 1;
    B *best=nullptr;int w=1;
    for(P &p:s) for(B *b:{&p.x,&p.y})if(b->width()>w){w=b->width();best=b;}
    if(!best)return 0;
    int m=best->l+w/2,h=best->h;best->h=m;
    if(!refine(s,cap))return 0;
    best->h=h;best->l=m;return refine(s,cap);
}
int localcap,cliquecap; bool color;
Box example; array<int,NPT> example_cells; int reason;
Box constrain(Box s,int depth){
    for(int j=0;j<depth;j++){
        P &p=s[F+j];const P &q=clipped[chosen[j]];
        p={{max(p.x.l,q.x.l),min(p.x.h,q.x.h)},{max(p.y.l,q.y.l),min(p.y.h,q.y.h)}};
    }
    return s;
}
bool search(Bits cand,int depth,const Box &s,int &limit){
    int need=NPT-F-depth;
    if(need==0){
        ++t.clique;
        if(--limit<0){reason=2;example_cells=chosen;return false;}
        Box loc=constrain(s,depth);
        int cap=localcap;
        if(!refine(loc,cap)){reason=1;example=loc;example_cells=chosen;return false;}
        return true;
    }
    int n=cand.count();
    if(n<need)return true;
    if(color&&need>=3){
        // Greedy proper coloring in the pair-edge graph. No need to optimize it.
        Bits unc=cand;
        for(int c=1;c<need;c++){
            Bits classpool=unc;
            for(int i; (i=classpool.take())>=0; ) { unc.w[i/64]&=~(1ULL<<(i%64)); classpool.remove(edge[i]); }
            if(!unc.count()){++t.cols;return true;}
        }
    }
    while(n>=need){
        int i=cand.take();--n;chosen[depth]=i;
        Bits nxt=cand;nxt.andeq(edge[i]);
        for(int j=0;j<depth;j++)nxt.andeq(trmask(chosen[j],i));
        if(partial>0&&depth+1>=partial&&depth+1<NPT-F&&nxt.count()>=need-1){
            Box loc=constrain(s,depth+1);
            if(!tighten(loc,F+depth+1,1))continue;
        }
        if(!search(nxt,depth+1,s,limit))return false;
    }
    return true;
}
// Return true only on fully exhausted proof; false means unresolved, not feasible.
bool one(Box &s){
    ++t.outer;
    if(!tighten(s,F,2)||cut(s,F)){++t.direct;return true;}
    Bits vs;vector<int> list;
    for(int i=0;i<SZ;i++){
        P q=cells[i]; q.x.l=max(q.x.l,s[F].x.l);q.y.l=max(q.y.l,s[F].y.l);
        if(q.x.l>q.x.h||q.y.l>q.y.h)continue;
        bool ok=true;
        for(int j=0;j<F&&ok;j++)for(int k=j+1;k<F&&ok;k++)if(small(s[j],s[k],q))ok=false;
        if(!ok)continue;
        Box local=s;
        local[F]=q;
        if(!tighten(local,F+1,1))continue;
        clipped[i]=local[F];
        vs.set(i);list.push_back(i);edge[i]=Bits{};
    }
    if(list.size()<static_cast<size_t>(NPT-F)){++t.direct;return true;}
    // Selected cells are distinct. Their tightened boxes contain every point
    // of a counterexample assigned to the respective original cell.
    ++t.graph;
    for(int i:list)for(int j:list){
        if(j>=i)break;
        bool ok=true;for(int k=0;k<F&&ok;k++)if(small(s[k],clipped[i],clipped[j]))ok=false;
        if(ok){edge[i].set(j);edge[j].set(i);}
    }
    int lim=cliquecap;
    if(search(vs,0,s,lim)){++t.graph_closed;return true;}
    return false;
}
bool outer(Box s,int depth){
    if(one(s))return true;
    auto v=vars(s);int i=0;for(int j=1;j<dims();j++)if(v[j]->width()>v[i]->width())i=j;
    if(depth<=0||v[i]->width()<=1){++t.unknown;return false;}
    int h=v[i]->h,m=v[i]->l+v[i]->width()/2;v[i]->h=m;
    bool l=outer(s,depth-1);v[i]->l=m;v[i]->h=h;
    bool r=outer(s,depth-1);return l&&r;
}
int inspect(int argc,char **argv){
    if(argc!=4)return 2;
    rn=stoi(argv[2]);rd=stoi(argv[3]);
    assert(0<rn&&rn<rd&&rd<=100000000);
    rho_q2=I(rn)*Q*Q/rd; rho_4q2=4*I(rn)*Q*Q/rd;
    P p[3];
    while(cin>>p[0].x.l){
        cin>>p[0].x.h>>p[0].y.l>>p[0].y.h;
        for(int i=1;i<3;i++)cin>>p[i].x.l>>p[i].x.h>>p[i].y.l>>p[i].y.h;
        for(P &q:p)for(B r:{q.x,q.y})assert(cin&&0<=r.l&&r.l<=r.h&&r.h<=Q);
        bool x=small(p[0],p[1],p[2]),y=corner_small(p[0],p[1],p[2],rho_q2);
        if(x!=y) abort();
        bool keep=contract(p[0],p[1],p[2]);
        cout<<x<<' '<<keep;
        for(P q:p)cout<<' '<<q.x.l<<' '<<q.x.h<<' '<<q.y.l<<' '<<q.y.h;
        cout<<'\n';
    }
    return 0;
}
int main(int argc,char**argv){
    if(argc>1&&string(argv[1])=="inspect")return inspect(argc,argv);
    if(argc!=8&&argc!=10)return 2;
    F=stoi(argv[1]);rn=stoi(argv[2]);rd=stoi(argv[3]);int depth=stoi(argv[4]);localcap=stoi(argv[5]);cliquecap=stoi(argv[6]);color=stoi(argv[7])!=0;
    passes=argc==10?stoi(argv[8]):0;partial=argc==10?stoi(argv[9]):0;
    assert(F>=4&&F<=6&&rn>0&&rd>0&&I(rn)*M>2LL*rd&&rn<rd&&rd<=100000000&&localcap>=0&&cliquecap>=0&&depth>=0);
    rho_q2=I(rn)*Q*Q/rd;rho_4q2=4*I(rn)*Q*Q/rd;
    for(int i=0;i<SZ;i++){int x=(i/M)*(Q/M),y=(i%M)*(Q/M);cells[i]={{x,x+Q/M},{y,y+Q/M}};}
    string tag;while(cin>>tag){Box s=root();auto v=vars(s);
        for(int j=0;j<dims();j++){cin>>v[j]->l>>v[j]->h;assert(cin&&0<=v[j]->l&&v[j]->l<=v[j]->h&&v[j]->h<=Q);}
        t={};reason=0;bool ok=outer(s,depth);
        cout<<tag<<' '<<ok<<' '<<t.outer<<' '<<t.direct<<' '<<t.graph<<' '<<t.cols<<' '<<t.clique<<' '<<t.local<<' '<<t.graph_closed<<' '<<t.unknown;
        if(!ok){cout<<' '<<reason;for(int j=0;j<NPT-F;j++)cout<<' '<<example_cells[j]; if(reason==1)for(P &p:example)cout<<' '<<p.x.l<<' '<<p.x.h<<' '<<p.y.l<<' '<<p.y.h;}
        cout<<endl;
    }
}
