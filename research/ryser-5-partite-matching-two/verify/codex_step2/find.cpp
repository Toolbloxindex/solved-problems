#include "seeds.hpp"

// Generate disjoint boxes by the first chosen literal of an unmet constraint.
struct Box{
    U fixed,free,domain;
};
struct Search{
    Rows H,required;
    U used=0, fresh=0,slots=0;
    vector<Box> boxes;
    U bestQ=0;
    int best;
    bool usePair=false;
    Search(const Rows& h):H(h){
        for(U a:h) used|=a;
        for(int p=0;p<R;p++){
            fresh|=vertex(p,sizeOf(used&col[p]));
            slots|=bit(p);
        }
        if(matching==1)required=H;
        else for(U x:h)for(U y:h)if(x<y && !(x&y))required.push_back(x|y);
    }
    void split(U fixed,U free,U domain){
        U b=0;
        int n=99;
        for(U e:required) if(!(fixed&e)){
            U w=domain&e;
            if(!w)return;
            if(sizeOf(w)<n){b=w;n=sizeOf(w);}
        }
        if(!b){boxes.push_back({fixed,free,domain});return;}
        while(b){
            U v=low(b);b^=v; domain^=v;
            int p=idx(v)%R;
            split(fixed|v,free^bit(p),domain&~col[p]);
        }
    }
    int cost(Box t,U q){
        int w=1;
        for(U a=t.free;a;a^=low(a))w*=1+sizeOf(t.domain&~q&col[idx(a)]);
        return w;
    }
    void select(U q,U banned,int start,int remaining){
        if(!best)return;
        U w=0;
        int m=100;
        for(U e:H)if(!(e&q)){
            int l=sizeOf(e&~banned);
            if(!l || !remaining)return;
            if(l<m){m=l;w=e&~banned;}
        }
        int count=0,pos=-1;
        if(!w){
            for(int i=0;i<(int)boxes.size();i++){
                auto t=boxes[i];
                if(t.fixed&q)continue;
                U u=t.fixed&~banned;
                if(remaining && i>=start && u){
                    if(pos<0){pos=i;w=u;}
                }else{
                    count+=remaining ? 1:cost(t,q);
                    if(count>=best)return;
                }
            }
            if(pos<0){
                if(remaining){
                    U rest=used&~(q|banned);
                    while(rest && best){
                        U v=low(rest);rest^=v;
                        select(q|v,banned,start,remaining-1);
                        banned|=v;
                    }
                    return;
                }
                best=count;bestQ=q;
                return;
            }
        }
        while(w && best){
            U v=low(w);w^=v;
            select(q|v,banned,start,remaining-1);
            banned|=v;
        }
        if(pos>=0 && best>1)select(q,banned,pos+1,remaining);
    }
    void expand(Box t,U q,U s,Rows&cand,int cap){
        if(!t.free){cand.push_back(s|t.fixed);return;}
        int p=idx(t.free);t.free^=bit(p);
        for(U w=(fresh|(t.domain&~q))&col[p];w && (int)cand.size()<cap;w^=low(w))
            expand(t,q,s|low(w),cand,cap);
    }
    Rows choices(U q,int cap){
        Rows v;
        for(auto t:boxes)if(!(t.fixed&q)){
            expand(t,q,0,v,cap);if((int)v.size()>=cap)break;
        }
        return v;
    }
    vector<pair<U,U>> couples(U q,int cap){
        vector<pair<U,U>> res;
        auto pairStep=[&](auto&&self, U a,U b,U da,U db,U fa,U fb)->void{
            if((int)res.size()>=cap)return;
            U x=0,y=0;
            int n=100;
            for(U e:H)if(!(e&(a|b))){
                int k=sizeOf(e&da)+sizeOf(e&db);
                if(k<n){n=k;x=e&da;y=e&db;}
            }
            for(U e:required){
                if(!(e&a) && sizeOf(e&da)<n){n=sizeOf(e&da);x=e&da;y=0;}
                if(!(e&b) && sizeOf(e&db)<n){n=sizeOf(e&db);x=0;y=e&db;}
            }
            if(!n)return;
            if(!x && !y){
                if(fa)x=da&col[idx(fa)];
                else if(fb)y=db&col[idx(fb)];
                else{
                    U aa=a&used,bb=b&used;
                    if(aa<bb)
                        res.emplace_back(a,b);
                    return;
                }
            }
            while(x && (int)res.size()<cap){
                U v=low(x);x^=v;da^=v; int p=idx(v)%R;
                self(self,a|v,b,da&~col[p],db&~(v&used),fa^bit(p),fb);
            }
            while(y && (int)res.size()<cap){
                U v=low(y);y^=v;db^=v; int p=idx(v)%R;
                self(self,a,b|v,da&~(v&used),db&~col[p],fa,fb^bit(p));
            }
        };
        // Include pairs with an old member and make the two fresh symbols distinct.
        U avail=(used&~q)|fresh;
        pairStep(pairStep,0,0,avail,avail,slots,slots);
        return res;
    }
};
using Pair=pair<U,U>;
long long visits=0,pairsUsed=0,limit;
int depthMax=0;
vector<Pair> cert;
void dump(const Rows&h){
    for(auto e:h){
        for(int p=0;p<R;p++)cerr<<idx(e&col[p])/R<<' ';
        cerr<<"\n";
    }
}
U separate(U a,U b,U fresh){return (b&~(a&fresh))|((b&a&fresh)<<R);}
bool prove(const Rows&h,int d){
    if(++visits>limit)return false;
    depthMax=max(d,depthMax);
    #ifdef FULL11
    if(h.size()>=12)return true;
    for(int p=0;p<R;p++){
        U t=0;
        for(U e:h)t|=e&col[p];
        if(sizeOf(t)+11-int(h.size())<5)return true;
    }
    #endif
    #ifdef SIZE10
    if(h.size()>=11)return true;
    #endif
    Search s(h);
    s.split(0,s.slots,s.used);
    sort(s.boxes.begin(),s.boxes.end(),[](Box a,Box b){return sizeOf(a.fixed)<sizeOf(b.fixed);});
    int cap=matching==1 ? 5000:300;
    s.best=1;
    s.select(0,0,0,bound);
    if(s.best){
        s.best=cap;
        s.select(0,0,0,bound);
    }
    vector<Pair> cc;
    if(matching==2 && s.best>1){
        vector<pair<int,U>> options;
        for(U z=s.used;z;z^=low(z))for(U w=z^low(z);w;w^=low(w)){
            U q=low(z)|low(w);
            bool ok=true;
            for(U e:s.required)if(!(e&q)){ok=false;break;}
            if(!ok)continue;
            int pts=0;
            for(U e:h)if(e&q)pts+=1;
            options.emplace_back(-pts,q);
        }
        sort(options.begin(),options.end());
        for(auto [pts,q]:options){
            auto v=s.couples(q,s.best);
            if((int)v.size()<s.best){
                s.bestQ=q;s.usePair=true;s.best=v.size();cc=move(v);
                if(!s.best)break;
            }
        }
    }
    if(s.best==cap || d>=60){
        if(limit>=10000000){cerr<<"no query, depth "<<d<<" boxes "<<s.boxes.size()<<endl; dump(h);}
        return false;
    }
    U q=s.bestQ;
    cert.emplace_back(q,s.usePair);
    if(s.usePair){
        pairsUsed++;
        sort(cc.begin(),cc.end());
        for(auto [a,b]:cc){
            Rows z=h;z.push_back(a);z.push_back(separate(a,b,s.fresh));
            if(!prove(z,d+1))return false;
        }
    }else{
        Rows v=s.choices(q,cap+1);
        assert((int)v.size()==s.best);
        sort(v.begin(),v.end());
        for(U a:v){
            Rows z=h;z.push_back(a);
            if(!prove(z,d+1))return false;
        }
    }
    return true;
}
#ifndef TREE_LIB
int main(int argc,char**argv){
    config(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
    Catalog c;c.run();
    limit=atoll(argv[6]);
    int first=argc>=9?atoi(argv[8]):0,last=argc>=10?atoi(argv[9]):c.seeds.size();
    ofstream out(argv[7]);
    long long total=0,total2=0;int left=0;
    for(int i=first;i<last;i++){
        visits=pairsUsed=0;cert.clear();
        if(!prove(c.seeds[i],0)){
            cerr<<"incomplete "<<i<<" visits "<<visits<<endl;
            if(R==5)dump(c.seeds[i]);
            if(limit>=10000000)return 1;
            left++;out<<"?\n"; continue;
        }
        for(auto [v,t]:cert)out<<(t?"p":"")<<v<<" ";
        out<<"\n";
        total+=visits;total2+=pairsUsed;
        if(i%100==0)cerr<<"seed "<<i<<" total "<<total<<" pairs "<<total2<<" depth "<<depthMax<<endl;
    }
    cout<<"queries "<<total<<" pairs "<<total2<<" max depth "<<depthMax<<" incomplete "<<left<<endl;
    return left?1:0;
}
#endif
