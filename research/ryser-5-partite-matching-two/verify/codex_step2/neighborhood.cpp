#define main original_main
#include "check.cpp"
#undef main
string name(U e){
    string s;
    for(int p=0;p<5;p++)s+=char('0'+idx(e&col[p])/5);
    return s;
}
ifstream tree("local6.cert");
int leafCount=0,steps=0;
void verify(Rows &h,ofstream &out){
    string line;assert(getline(tree,line));
    steps++;
    if(line=="."){
        leafCount++;
        for(U e:h)out<<name(e)<<" ";
        out<<"\n";
        return;
    }
    istringstream f(line);U q;
    Check c(h);
    assert(f>>q && !(q&~c.old) && sizeOf(q)<=3);
    Rows r,t;
    c.replies(0,c.all^q,r);
    U e;
    while(f>>e)t.push_back(e);
    assert(f.eof());
    multiset<U> x(r.begin(),r.end()),y(t.begin(),t.end());
    assert(x==y);
    for(U v:t){
        h.push_back(v);
        verify(h,out);
        h.pop_back();
    }
}
int main(int argc,char**argv){
    config(5,6,2,3,1);
    Catalog a;a.run();
    Rows h=a.seeds.at(171);
    ofstream out(argv[1]);
    verify(h,out);
    string extra;assert(!(tree>>extra));
    assert(leafCount==4096);
    cout<<"Local six nodes "<<steps<<" leaves "<<leafCount<<endl;
    N=5;Catalog b;b.run();
    ifstream bad("bad5.cert"),good("good5"),p("probe5.txt");
    map<pair<int,string>,string> data;
    int id;string row,t;
    while(bad>>id>>row){
        assert(getline(bad,t));
        assert(data.emplace(make_pair(id,row),t).second);
    }
    int neg=data.size(),pos=0;
    while(good>>id>>row){
        assert(data.emplace(make_pair(id,row),".").second);
        pos++;
    }
    for(int k=0;k<int(b.seeds.size());k++){
        assert(getline(p,t));if(t!="?")continue;
        Rows z=b.seeds[k];
        Check c(z);
        Rows answers;
        c.replies(0,c.all,answers);
        for(U v:answers){
            if((v&c.newBits&col[0]) && (v&c.newBits&col[1]))continue;
            auto key=make_pair(k,name(v));
            string line=data.at(key);
            if(line!="."){
                z.push_back(v);runOne(z,line);z.pop_back();
            }
            data.erase(key);
        }
    }
    assert(data.empty());
    cout<<"Local five single extensions, excluded "<<neg<<" retained "<<pos<<" queries "<<nodes<<endl;
}
