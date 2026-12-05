// Independent arithmetic shadow check, used with -DAUDIT_CORNERS.
// Requires the P rectangle type and using I = int64_t. No affine approximation.
struct Corners {
    array<array<I,2>,4> v{};
    int size=0;
    explicit Corners(const P &r) {
        v[size++]={r.x.l,r.y.l};
        if(r.y.h!=r.y.l)v[size++]={r.x.l,r.y.h};
        if(r.x.h!=r.x.l)v[size++]={r.x.h,r.y.l};
        if(r.x.h!=r.x.l && r.y.h!=r.y.l)v[size++]={r.x.h,r.y.h};
    }
};
bool corner_small(const P &a,const P &b,const P &c,I cap) {
    Corners A(a),B(b),C(c);
    for(int i=0;i<A.size;i++)for(int j=0;j<B.size;j++)for(int k=0;k<C.size;k++) {
        auto [x,y]=A.v[i];auto [u,v]=B.v[j];auto [s,t]=C.v[k];
        I z=x*(v-t)+u*(t-y)+s*(y-v);
        if(z>cap||z< -cap)return false;
    }
    return true;
}
