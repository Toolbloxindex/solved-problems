#include "seeds.hpp"
// Replay uses only the chosen vertex sets. Recompute the entire response list.
long long nodes,paired;
int height,limit;
long long cutoff;
struct Check{
    Rows H, constraints;
    U old=0,newBits=0,all=0;
    Check(const Rows&h):H(h){
        for(U e:h)old|=e;
        for(int p=0;p<R;p++){
            U v=low(col[p]&~old);
            assert(v);newBits|=v;
        }
        all=old|newBits;
        if(matching==1)constraints=h;
        else for(U x:h)for(U y:h)if(x<y && !(x&y))constraints.push_back(x|y);
    }
    void replies(U chosen,U available,Rows&ans){
        // If a constraint is not yet met, split on a single Boolean literal.
        U shortest=0;
        for(U e:constraints)if(!(e&chosen)){
            U w=e&available;
            if(!w)return;
            if(!shortest || sizeOf(w)<sizeOf(shortest))shortest=w;
        }
        if(!available){ans.push_back(chosen);return;}
        U v=low(shortest?shortest:available);
        U part=col[idx(v)%R];
        if(available&part&~v)replies(chosen,available^v,ans);
        replies(chosen|v,available&~part,ans);
    }
    void replay(istream&in,int depth){
        if(limit){
            assert(H.size()==set<U>(H.begin(),H.end()).size());
            bool prune=int(H.size())>limit;
            if(limit==11)for(int p=0;p<R;p++)
                if(sizeOf(old&col[p])+11-int(H.size())<5)prune=true;
            if(prune){cutoff++;return;}
        }
        string tok;assert(in>>tok);
        bool pairQuery=tok[0]=='p';
        U q=stoull(tok.substr(pairQuery?1:0));
        assert(!(q&~old));
        nodes++;height=max(height,depth);
        Rows ans;
        replies(0,all^q,ans);
        sort(ans.begin(),ans.end());
        assert(adjacent_find(ans.begin(),ans.end())==ans.end());
        if(!pairQuery){
            assert(sizeOf(q)<=bound);
            for(U a:ans){
                Rows h=H;h.push_back(a);
                Check(h).replay(in,depth+1);
            }
            return;
        }
        assert(matching==2 && ((R==4 && bound==5 && sizeOf(q)<=2) || (R==5 && bound==8 && sizeOf(q)<=4)));
        paired++;
        // Two legal individual rows must be disjoint and jointly meet H.
        assert(H.size()<64);
        unordered_map<U,Rows> groups;
        for(U a:ans){
            U missed=0;
            for(int j=0;j<(int)H.size();j++)if(!(H[j]&a))missed|=bit(j);
            groups[missed].push_back(a);
        }
        vector<pair<U,U>> valid;
        for(auto&[m,A]:groups)for(auto&[n,B]:groups)if(!(m&n))
            for(U a:A)for(U b:B)if((a&old)<(b&old) && !(a&b&old))valid.emplace_back(a,b);
        sort(valid.begin(),valid.end());
        for(auto [a,b]:valid){
            for(int p=0;p<R;p++)if(a&b&col[p]){
                U v=low(col[p]&~(old|a));assert(v);b=(b&~col[p])|v;
            }
            assert(!(a&b));
            Rows h=H;h.push_back(a);h.push_back(b);
            Check(h).replay(in,depth+1);
        }
    }
};
void runOne(const Rows&h,string line){
    istringstream moves(line);
    Check(h).replay(moves,0);
    string extra;assert(!(moves>>extra));
}
int main(int argc,char**argv){
    assert(argc==7);
    config(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
    string name=argv[6];
    if(name=="min10.cert")limit=10;
    if(name=="full11.cert")limit=11;
    bool probe=(name=="probe"+to_string(N)+".txt");
    bool triple=name=="t637.cert";
    if(probe)assert(R==5 && N>=4 && N<=6 && matching==1 && bound==3);
    if(triple)assert(R==6 && N==7 && baseCount==3 && matching==1 && bound==4);
    Catalog c;c.run();
    ifstream in(name);assert(in);
    ifstream ex("t638.cert"),pool("pool"+to_string(N)+".txt");
    int open=0,expanded=0;
    for(int i=0;i<(int)c.seeds.size();i++){
        auto h=c.seeds[i];
        string line;assert(getline(in,line));
        if(line!="?"){runOne(h,line);continue;}
        open++;
        if(probe){
            string data;assert(getline(pool,data));
            istringstream f(data);
            int k;assert(f>>k);assert(k==i);
            for(U e:h){
                string w;assert(f>>w && w.size()==5);
                for(int p=0;p<5;p++)assert(e&vertex(p,w[p]-'0'));
            }
            continue;
        }
        assert(triple);
        // Any eighth row of a projected matching must be fresh in the first three parts.
        Check s(h);
        Rows ans;
        s.replies(0,s.all&~(s.old&(col[0]|col[1]|col[2])),ans);
        sort(ans.begin(),ans.end());
        for(U e:ans){
            Rows z=h;z.push_back(e);
            string cert;assert(getline(ex,cert));
            runOne(z,cert);expanded++;
        }
    }
    string extra;assert(!(in>>extra));
    if(probe)assert(!(pool>>extra));
    if(triple)assert(!(ex>>extra));
    cout<<name<<" direct closures "<<c.seeds.size()-open;
    if(triple)cout<<" expanded roots "<<open<<" eighth-row cases "<<expanded;
    if(probe)cout<<" witness roots "<<open;
    cout<<" queries "<<nodes<<" pair queries "<<paired<<" height "<<height;
    if(limit)cout<<" size cutoffs "<<cutoff;
    cout<<endl;
    return 0;
}
