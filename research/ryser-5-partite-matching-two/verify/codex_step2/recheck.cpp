#define main other_main
#include "check.cpp"
#undef main
Rows parse(string w){
    Rows h;
    istringstream f(w);
    string s;
    while(f>>s){
        assert(s.size()==5);
        U e=0;
        for(int p=0;p<5;p++)e|=vertex(p,s[p]-'0');
        h.push_back(e);
    }
    return h;
}
int main(int argc,char**argv){
    config(5,0,2,8,2);
    string l,t;
    ifstream in(argv[1]);
    int roots=0;
    while(getline(cin,l)){
        Rows h=parse(l);
        h.push_back(Check(h).newBits);
        assert(getline(in,t));
        runOne(h,"p"+t);
        roots++;
    }
    assert(!(in>>t));
    cout<<argv[1]<<" roots "<<roots<<" total queries "<<nodes<<" pair queries "<<paired<<" height "<<height<<endl;
    return 0;
}
