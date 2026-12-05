// Independent certificate replay: a local two-state spin representation, with
// a quantum trace over 2^4 bit states. No matching/stacking code from tl_scan.
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int M=2147483647; // prime, A=3 (nonzero, and delta nonzero)
int prod(int a,int b){return int(int64_t(a)*b%M);}
int sum(int a,int b){unsigned s=unsigned(a)+unsigned(b);return int(s>=unsigned(M)?s-M:s);}
int neg(int a){return a?M-a:0;}
int power(int a,unsigned n){int t=1;while(n){if(n&1)t=prod(t,a);a=prod(a,a);n>>=1;}return t;}
const int a=3, ia=power(a,M-2), q0=neg(prod(a,a)),q1=neg(prod(ia,ia)),d=sum(q0,q1);
// E acts by zero on 00 and 11 and by [[q0,1],[1,q1]] on 01,10
// (left bit at position g).  R_+=a I+ia E; R_-=ia I+a E.
using V=array<int,70>;
struct Action{int target, other, diag, off;};
array<Action,70> act[2][3];
int idx[16][16], row[70], col[70], wt[16];
V step(const V& curr,int g,int inv){
    V dest;
    const auto &rules=act[inv][g];
    for(const auto &r: rules)
        dest[r.target]=sum(prod(curr[r.target],r.diag),prod(curr[r.other],r.off));
    return dest;
}
V one(){V v{};for(int s=0;s<16;++s)v[idx[s][s]]=1;return v;}
void init(){
    int len=0;
    for(int x=0;x<16;++x){int c=int(bitset<4>(x).count()); wt[x]=prod(power(q0,4-c),power(q1,c));
        for(int y=0;y<16;++y) if(c==int(bitset<4>(y).count())){idx[x][y]=len;row[len]=x;col[len]=y;++len;}
    }
    assert(len==70 && d!=0);
    for(int inv=0;inv<2;++inv)for(int g=0;g<3;++g)for(int i=0;i<len;++i){
        int p=inv?ia:a, r=inv?a:ia;
        int x=row[i],y=col[i], left=(y>>g)&1, right=(y>>(g+1))&1;
        if(left==right) act[inv][g][i]={i,i,p,0};
        else act[inv][g][i]={i,idx[x][y^(3<<g)],sum(p,prod(r,left?q1:q0)),r};
    }
}
unsigned advance(unsigned s,int g){int j=2*g; unsigned u=((s>>j)^(s>>(j+2)))&3;return s^(u<<j)^(u<<(j+2));}
bool onecycle(unsigned s){unsigned z=0;for(int k=1;k<=4;++k){z=(s>>(2*z))&3;if(z==0)return k==4;}return false;}
constexpr unsigned sid=228; // 0 | (1<<2) | (2<<4) | (3<<6)
constexpr int half[6]={0,1,2,0,1,0};
int raw_close(const V& v){int t=0;for(int s=0;s<16;++s)t=sum(t,prod(v[idx[s][s]],wt[s]));return t;}
uint64_t words=0,knots=0,hits=0;
void visit(const V& v,unsigned s,int depth,int code,int goal){
    if(depth==0){
        ++words;
        if(onecycle(s)){
            ++knots;
            if(raw_close(v)==goal){++hits;cout<<"hit "<<code<<"\n";}
        }
        return;
    }
    for(int g=0;g<3;++g){unsigned t=advance(s,g);
        // Non-knots need no final matrix multiplication.
        if(depth==1 && !onecycle(t)){++words;continue;}
        visit(step(v,g,0),t,depth-1,code*3+g,goal);
    }
}
int main(int argc,char** argv){
    if(argc==2 && string(argv[1])=="eval"){
        init();string word;int ma3=neg(power(a,3)), di=power(d,M-2);
        while(getline(cin,word)){
            V v=one(); int w=0;
            for(char c:word){bool pos=c>='1'&&c<='3';int g=pos?c-'1':c-'a';
                if(g<0||g>2)return 2;
                v=step(v,g,!pos);w+=pos?1:-1;
            }
            cout<<prod(prod(di,raw_close(v)),power(w<=0?ma3:power(ma3,M-2),unsigned(w<=0?-w:w)))<<"\n";
        }
        return 0;
    }
    if(argc!=3 && argc!=4)return 2;
    int n=stoi(argv[1]),k=stoi(argv[2]); if(n<1||n>19||k<0||k>3)return 2;
    init();V v=one(),ctrl=one();for(int g=0;g<3;++g)ctrl=step(ctrl,g,0);
    int ma3=neg(power(a,3)); assert(raw_close(ctrl)==prod(d,power(ma3,3)));
    assert(step(step(one(),1,0),1,1)==one());
    auto xyx=step(step(step(one(),0,0),1,0),0,0);
    auto yxy=step(step(step(one(),1,0),0,0),1,0);
    assert(xyx==yxy);
    for(int h=0;h<2*k;++h)for(int j=5;j>=0;--j)v=step(v,half[j],1);
    int w=n-12*k, goal=prod(d,power(w>=0?ma3:power(ma3,M-2),unsigned(w>=0?w:-w)));
    if(argc==4){int j=stoi(argv[3])-1;if(j<0||j>2)return 2;visit(step(v,j,0),advance(sid,j),n-1,j,goal);}
    else visit(v,sid,n,0,goal);
    cout<<"n="<<n<<" k="<<k<<" W="<<w<<" A="<<a<<" P="<<M<<" raw_trace_target="<<goal
        <<" words="<<words<<" knots="<<knots<<" hits="<<hits<<"\n";
}
