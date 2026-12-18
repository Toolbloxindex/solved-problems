// Reuse the finite domains, local tests and projection tests of Step 2.
// The recursive verifier below consumes only query masks.
#include "domain.hpp"

long long countSingle,countDouble,countReplies,countEmpty;
int height3;
bool symmetricQueries;
void walk(const Field&,istream&,int);
long long localMoves;
bool legal(const Opt&x,const Opt&y){
    if(x.skip&y.skip)return false;
    if(!compatible(x.skip,y)||!compatible(y.skip,x))return false;
    if(!localOk(x.skip,y)||!localOk(y.skip,x))return false;
    for(U r:req)if(!(r&(x.tr|y.tr)))return false;
    return true;
}
void branch(const Field&f,Opt x,istream&in,int h,U second=0){
    U saved=old;
    array<U,5> back;
    copy(classbits,classbits+5,back.begin());
    U fresh=x.tr&~old;
    U newName[5]{};
    for(U s=fresh;s;s^=low(s)){
        U v=low(s);
        int p=idx(v)/10;
        assert(p<5);
        U w=low(~old&~(bit(50)-1));assert(w);
        x.tr^=v|w;
        old|=w;classbits[p]|=w;newName[p]=w;
    }
    path.push_back(x);req.push_back(x.tr);
    computePaths();basebits=classbits[3]|classbits[4];
    Field g;
    g.reserve(f.size());
    for(Opt y:f){
        U common=y.tr&fresh;
        U same=common;
        for(;;){
            Opt z=y;z.tr^=same;
            for(U s=same;s;s^=low(s))z.tr|=newName[idx(s)/10];
            if(validpath(z) && ((x.tr&z.tr)||legal(x,z)))g.push_back(z);
            if(!same)break;
            same=(same-1)&common;
        }
    }
    if(!second)walk(g,in,h+1);
    else {
        // Fresh entries of a disjoint second reply stay fresh after adding x.
        assert(!(second&x.tr));
        for(auto y:g)if(y.tr==second){
            countReplies++;
            branch(g,y,in,h);
        }
    }
    req.pop_back();path.pop_back();
    old=saved;copy(back.begin(),back.end(),classbits);
    basebits=classbits[3]|classbits[4];
}
void walk(const Field&f,istream&in,int h){
    U q;assert(in>>q);height3=max(h,height3);
    if(sizeOf(q)<=8){
        assert(!(q&~old));
        countSingle++;
        if(any_of(req.begin(),req.end(),[&](U t){return (t&q)==t;}))localMoves++;
        for(Opt x:f)if(!(x.tr&q)){
            if(!h && (symmetricQueries || q<bit(30)) && ((q>>30)&1023)==((q>>40)&1023) && x.left>x.right)continue;
            branch(f,x,in,h);
        }
        return;
    }
    q=~q;
    assert(sizeOf(q)<=4 && !(q&~old));
    countDouble++;
    long long before=countReplies;
    vector<const Opt*> freeRows;
    for(const Opt& r:f)if(!(r.tr&q))freeRows.push_back(&r);
    for(int i=0;i<int(freeRows.size());i++)
        for(int j=0;j<i;j++){
            const Opt& x=*freeRows[j];
            const Opt& y=*freeRows[i];
            if(x.tr&y.tr&old)continue;
            if(!legal(x,y))continue;
            // Delete the outside placeholders of x for this one swap test.
            // Those of y must represent different names in every common part.
            Opt v=x;v.tr&=old;
            if(legalSwap(v,y))branch(f,x,in,h,y.tr);
        }
    if(before==countReplies)countEmpty++;
}
int main(int argc,char**argv){
    assert(argc==12);
    int part=stoi(argv[1]),parts=stoi(argv[2]);
    assert(part>=0&&part<parts);
    init();assert(lines.size()==310);
    set<int> live;
    for(int i=1;i<=310;i++)live.insert(i);
    for(int k=1;k<=9;k++){
        bucket.clear();
        for(int i:live){input9(lines[i-1]);bucket[shape(a)].emplace_back(a);}
        symmetricQueries=k>=5;
        auto cert=readLines(argv[k+2]);
        for(auto &line:cert){
            istringstream in(line);int id;
            assert(in>>id);assert(live.erase(id)==1);
            if(id%parts!=part)continue;
            countSingle=countDouble=countReplies=countEmpty=height3=collisions=localMoves=0;
            setup(id-1);
            walk(opt,in,0);
            string z;assert(!(in>>z));
            cout<<"verified "<<k<<" "<<id<<" "<<countSingle<<" "<<countDouble
                <<" "<<countEmpty<<" "<<countReplies<<" "<<height3<<" "<<collisions
                <<" "<<localMoves<<endl;
        }
    }
    assert(live.empty());
}
