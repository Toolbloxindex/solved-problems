#define TREE_LIB
#include "find.cpp"
Rows readrows(string line){
    istringstream f(line); string w;
    Rows h;
    while(f>>w){
        U e=0;
        for(int p=0;p<5;p++)e|=vertex(p,w[p]-48);
        h.push_back(e);
    }
    return h;
}
Rows flags(Rows F,U a){
    Rows t;
    for(U x:F)if(!(x&a))t.push_back(x);
    return t;
}
U supp(const Rows&F){U t=0;for(U x:F)t|=x;return t;}
bool tau3(const Rows&h,U q=0,int k=3){
    for(auto e:h)if(!(e&q)){
        if(k)for(U a=e;a;a^=low(a))if(tau3(h,q|low(a),k-1))return true;
        return false;
    }
    return true;
}
void listcover(const Rows& F,Rows&targets,U q=0,U banned=0){
    for(auto e:F)if(!(e&q)){
        if(sizeOf(q)<4)for(U a=e&~banned;a;a^=low(a)){
            listcover(F,targets,q|low(a),banned);
            banned|=low(a);
        }
        return;
    }
    targets.push_back(q);
}
struct Joint:Search{
    Joint(const Rows&h):Search(h){}
    void prep(){
        split(0,slots,used);
        sort(boxes.begin(),boxes.end(),[](Box a,Box b){return sizeOf(a.fixed)<sizeOf(b.fixed);});
    }
    void attempt(int i,int r,U q,U ban,int z){
        if(z>=best)return;
        if(!r){
            for(auto e:H)if(!(e&q))return;
            for(;i<int(boxes.size());i++)if(!(boxes[i].fixed&q)){
                z+=cost(boxes[i],q);
                if(z>=best)return;
            }
            best=z;bestQ=q;
            return;
        }
        for(;i<int(boxes.size());i++){
            auto t=boxes[i];
            if(t.fixed&q)continue;
            U w=t.fixed&~ban;
            if(w){
                U b=ban;
                for(;w;w^=low(w)){
                    attempt(i+1,r-1,q|low(w),b,z);
                    b|=low(w);if(z>=best)return;
                }
            }
            if(t.free)return;
            z++;
            if(z>=best)return;
        }
        for(auto e:H)if(!(e&q))return;
        best=z;bestQ=q;
    }
};
