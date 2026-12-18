// Additional statistics adapted from Step 2 polar.cpp.
#include "../codex_step2/board.hpp"
long long steps,finish,branch,failed;
int deepest,labelsOnly,rootCount,rootLabels;
void verify(Rows &h,int depth){
    steps++;deepest=max(depth,deepest);
    Search s(h);s.split(0,s.slots,s.used);
    s.best=1;s.select(0,0,0,4);
    if(!s.best){
        assert(sizeOf(s.bestQ)<=4 && s.choices(s.bestQ,1).empty());
        bool labels=(s.bestQ&(col[0]|col[1]))==0;
        labelsOnly+=labels;
        if(!depth){rootCount++;rootLabels+=labels;}
        finish++;return;
    }
    if(!tau3(h)){failed++;return;}
    s.best=10000;s.select(0,0,0,3);
    assert(s.best<10000 && sizeOf(s.bestQ)<=3);
    assert(s.best==int(s.choices(s.bestQ,10001).size()));
    branch++;
    for(auto e:s.choices(s.bestQ,10001)){
        h.push_back(e);verify(h,depth+1);h.pop_back();
    }
}
int main(){
    config(5,5,2,4,1);
    ifstream in("pool5.txt");string l;
    while(getline(in,l)){
        Rows h=readrows(l.substr(3));h.resize(5);
        verify(h,0);
    }
    assert(failed==0 && steps==207 && finish==169 && rootCount==15 && labelsOnly==65 && rootLabels==15);
    cout<<"Chosen polar covers on labels "<<labelsOnly<<" of "<<finish<<", at roots "<<rootLabels<<" of "<<rootCount<<endl;
    cout<<"Polar test nodes "<<steps<<" leaves "<<finish<<" depth "<<deepest<<" failed "<<failed<<endl;
}
