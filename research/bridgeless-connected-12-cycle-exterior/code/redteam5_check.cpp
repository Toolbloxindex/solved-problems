// Independent Stage 5 finite check. C++20; no author code or generated tables.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr int N=12, LIM=768;
using Bits = std::array<U,LIM/64>;
using State = std::array<int,8>;
using Word = std::array<int,N>;
using Neighbors = std::array<std::vector<std::vector<int>>,2>;
void check(bool yes, const char* msg) { if (!yes) throw std::runtime_error(msg); }
int five(int x) { return (x%5+5)%5; }
int power(int a,int m) { int p=1; for(int j=0;j<m;++j)p*=a; return p; }

// Compute the characteristic-zero upper bound from the character, enumerating S_5.
int cap(int m) {
    std::array<int,5> p{0,1,2,3,4};
    int s=0;
    do {
        int f=-1; for(int j=0;j<5;++j) f+=(p[j]==j);
        s+=power(f,m);
    } while (std::next_permutation(p.begin(),p.end()));
    check(s%120==0,"character integrality");
    return s/120;
}

// Canonical subsets use the least free terminal in the next block.
void partitions(unsigned free,std::vector<unsigned>& prefix,
                std::vector<std::vector<unsigned>>& ans,bool small) {
    if (!free) { ans.push_back(prefix); return; }
    unsigned root=free & -free, tail=free^root;
    for(unsigned others=tail; others; others=(others-1)&tail) {
        if (small && std::popcount(others)>2) continue;
        prefix.push_back(root|others);
        partitions(tail^others,prefix,ans,small);
        prefix.pop_back();
    }
}

struct Span {
    int rank=0;
    std::array<Bits,LIM> echelon{};
    void add(Bits v,int width) {
        // Start from *lowest* column, batch XOR only the surviving suffix.
        for(int k=0;k<width;++k) while(v[k]) {
            auto& pivot=echelon[64*k+std::countr_zero(v[k])];
            if (!pivot[k]) { pivot=v; ++rank; return; }
            for(int l=k;l<width;++l) v[l]^=pivot[l];
        }
    }
};

struct Network {
    int m, rank, width;
    std::vector<State> states;
    std::vector<std::vector<unsigned>> closures;
    std::vector<Bits> row;
    std::vector<std::vector<bool>> iszero;
    Network(int n, int sign): m(n), rank(cap(m)) {
        // Enumerate lexicographic prefixes except the last spoke, forced by balance.
        for(int code=0;code<power(4,m-2);++code) {
            State s{}; s[m-1]=sign; int sum=sign;
            for(int j=0;j<m-2;++j) {
                s[j]=1+((code>>(2*(m-3-j)))&3); sum+=s[j];
            }
            if ((s[m-2]=five(-sum))) states.push_back(s);
        }
        std::vector<unsigned> tmp;
        std::vector<std::vector<unsigned>> cols;
        partitions((1u<<m)-1,tmp,cols,false);
        partitions((1u<<m)-1,tmp,closures,true);
        width=(cols.size()+63)/64;
        check(width<=LIM/64,"basis width");
        row.resize(states.size());
        Span total;
        for(size_t i=0;i<states.size();++i) {
            std::vector<bool> balanced(1u<<m);
            std::vector<int> raw(1u<<m);
            for(unsigned a=1;a<(1u<<m);++a) {
                raw[a]=raw[a&(a-1)]+states[i][std::countr_zero(a)];
                balanced[a]=raw[a]%5==0;
            }
            for(size_t c=0;c<cols.size();++c) if(std::ranges::all_of(cols[c],[&](auto b){return balanced[b];}))
                row[i][c/64]|=U(1)<<(c%64);
            total.add(row[i],width);
            iszero.push_back(std::move(balanced));
        }
        check(total.rank==rank,"full rank does not match character bound");
        std::cout<<"bridge residue "<<sign<<", terminals "<<m<<": states="<<states.size()
                 <<" columns="<<cols.size()<<" rank="<<rank<<'\n';
    }
    bool respects(int i,const std::vector<unsigned>& p) const {
        return std::ranges::all_of(p,[&](auto b){ return iszero[i][b]; });
    }
};

// Fix A left, B right; fix u's side explicitly (twice, when present).
// Minimize crossings along a chain by DP conditional on the first C vertex's side.
int mincut(const Word& w,bool two) {
    int best=100;
    for (int u=0;u<=int(two);++u) for(int first:{0,1}) {
        auto spoke_cost=[&](int j,int side){return (w[j]==2?u:w[j])!=side;};
        std::array<int,2> cost{99,99}; cost[first]=spoke_cost(0,first);
        for(int i=1;i<N;++i) cost={std::min(cost[0],cost[1]+1)+spoke_cost(i,0),
                                   std::min(cost[1],cost[0]+1)+spoke_cost(i,1)};
        best=std::min(best,1+std::min(cost[0]+first,cost[1]+(1-first)));
    }
    return best;
}

// Form orbit keys by index action rather than in-place word manipulations.
std::string key(const Word& w,bool equal) {
    std::string least(N,'9');
    for(int exchange=0;exchange<=int(equal);++exchange)
        for(int direction:{1,-1}) for(int start=0;start<N;++start) {
            std::string s;
            for(int j=0;j<N;++j) s+=char('0'+(exchange^w[(N+start+direction*j)%N]));
            least=std::min(least,s);
        }
    return least;
}
std::map<std::string,std::pair<int,int>> orders() {
    std::map<std::string,std::pair<int,int>> out;
    for(int k=0;k<3;++k) {
        int n0=k==1?6:5, n1=N-n0-(k==2), tested=0, legal=0;
        Word w{}; std::fill(w.begin()+n0,w.begin()+n0+n1,1);
        if(k==2)w[N-1]=2;
        do {
            ++tested;
            if(mincut(w,k==2)>=6) {
                ++legal;
                auto& [type,count]=out[key(w,k==1)]; type=k; ++count;
            }
        } while(std::next_permutation(w.begin(),w.end()));
        auto orbits=std::ranges::count_if(out,[&](const auto& r){ return r.second.first==k; });
        std::cout<<"case "<<k<<": tested="<<tested<<" legal="<<legal<<" orbits="<<orbits<<'\n';
    }
    return out;
}

Neighbors adjacency(const std::string& w,const Network& a,const Network& b) {
    Neighbors n;
    n[0].resize(a.states.size()); n[1].resize(b.states.size());
    std::array<int,N> slot{}; std::array<int,3> count{};
    for(int j=0;j<N;++j) slot[j]=count[w[j]-'0']++;
    bool two=w.find('2')!=std::string::npos;
    for(size_t i=0;i<a.states.size();++i) for(size_t j=0;j<b.states.size();++j) {
        for(int ratio=two?2:1;ratio<=(two?4:1);++ratio) {
            int cumulative=0;
            unsigned seen=1;
            // Use the seam at position 7 to test cyclic reindexing too.
            for(int step=0;step<N;++step) {
                int z=(step+7)%N;
                int demand=w[z]=='0'?a.states[i][slot[z]]:w[z]=='1'?ratio*b.states[j][slot[z]]:6-ratio;
                cumulative=(cumulative+demand)%5;
                seen|=1u<<cumulative;
            }
            check(!cumulative,"unbalanced shared bridge");
            if(seen!=31) { n[0][i].push_back(j); n[1][j].push_back(i); break; }
        }
    }
    return n;
}

struct Search {
    const std::array<const Network*,2> net;
    const Neighbors nei;
    int nodes=0, removed=0, branches=0, leaves=0, empty=0, depthmax=0;
    Search(const std::string& w,const Network& a,const Network& b):net{&a,&b},nei(adjacency(w,a,b)){}
    struct Knowledge {
        std::array<Span,2> zero;
        std::array<std::vector<bool>,2> excluded;
        explicit Knowledge(const std::array<const Network*,2>& n) {
            for(int s=0;s<2;++s)excluded[s].resize(n[s]->row.size());
        }
    };
    void kill(Knowledge& k,int s,int i) const {
        if(!k.excluded[s][i]) {k.excluded[s][i]=true; k.zero[s].add(net[s]->row[i],net[s]->width);}
    }
    bool contradictory_if(const Knowledge& k,int s,int i) const {
        const auto& b=*net[1-s];
        Span tmp=k.zero[1-s];
        if(tmp.rank>=b.rank)return true;
        for(int j:nei[s][i]) if(!k.excluded[1-s][j]) {
            tmp.add(b.row[j],b.width);
            if(tmp.rank==b.rank)return true;
        }
        return false;
    }
    void replay(std::istream& in,Knowledge k,int depth=0) {
        ++nodes; depthmax=std::max(depthmax,depth);
        int drops; check(bool(in>>drops)&&drops>=0&&drops<=int(net[0]->row.size()+net[1]->row.size()),"invalid count");
        for(int l=0;l<drops;++l) {
            int s,i;
            check(bool(in>>s>>i)&&s>=0&&s<=1&&i>=0&&i<int(net[s]->row.size()),"invalid exclusion coordinate");
            check(!k.excluded[s][i]&&contradictory_if(k,s,i),"unjustified exclusion");
            kill(k,s,i); ++removed;
        }
        char r; int s;
        check(bool(in>>r>>s)&&s>=0&&s<=1,"bad rule");
        if(r=='R') { ++leaves; check(k.zero[s].rank==net[s]->rank,"rank close failed"); return; }
        check(r=='C',"bad rule opcode");
        ++branches;
        int size; check(bool(in>>size)&&size>=1&&size<=4,"bad closure size");
        std::vector<unsigned> p(size);
        for(auto& b:p)check(bool(in>>b),"bad block token");
        std::ranges::sort(p);
        bool legal=false;
        for(auto q:net[s]->closures) {std::ranges::sort(q); if(p==q){legal=true;break;}}
        check(legal,"not a complete closure partition");
        bool child=false;
        for(int i=0;i<int(net[s]->row.size());++i) if(!k.excluded[s][i] && net[s]->respects(i,p)) {
            child=true;
            Knowledge next=k;
            for(int j:nei[s][i])kill(next,1-s,j);
            replay(in,std::move(next),depth+1);
        }
        empty+=!child;
    }
    // Independent of the serialized proof: exact rank propagation to convergence.
    bool close_rank(Knowledge& k) const {
        for(int s:{0,1}) if(k.zero[s].rank==net[s]->rank)return true;
        for(;;) {
            bool moved=false;
            for(int s:{1,0}) for(int i=0;i<int(net[s]->row.size());++i)
                if(!k.excluded[s][i] && contradictory_if(k,s,i)) {
                    moved=true; kill(k,s,i);
                    if(k.zero[s].rank==net[s]->rank)return true;
                }
            if(!moved)return false;
        }
    }
    // Search for a pair/triple closure all of whose candidates close by rank.
    // Memoize the child tests, since they only depend on the side and candidate.
    int automatic() const {
        Knowledge root(net);
        if(close_rank(root))return 1;
        for(int s:{0,1}) {
            std::vector<std::vector<int>> candidate_sets;
            for(const auto& p:net[s]->closures) {
                std::vector<int> cand;
                for(int i=0;i<int(net[s]->row.size());++i)
                    if(!root.excluded[s][i] && net[s]->respects(i,p))cand.push_back(i);
                candidate_sets.push_back(std::move(cand));
            }
            std::ranges::sort(candidate_sets,{},&std::vector<int>::size);
            std::vector<int> memo(net[s]->row.size(),-1);
            for(const auto& cand:candidate_sets) {
                bool ok=true;
                for(int i:cand) {
                    if(memo[i]<0) {
                        Knowledge next=root;
                        for(int j:nei[s][i])kill(next,1-s,j);
                        memo[i]=close_rank(next);
                    }
                    if(!memo[i]) {ok=false; break;}
                }
                if(ok)return 2;
            }
        }
        return 0;
    }
};

int main(int argc,char** argv) try {
    check(argc==2,"usage: redteam5_check <certificate | --search>");
    const Network a(6,1), b(7,4), c(7,1), d(8,4);
    auto cases=orders();
    if (std::string(argv[1])=="--search") {
        std::array<std::array<int,3>,3> counts{};
        for(const auto& [w,stat]:cases) {
            int t=stat.first;
            int mode=Search(w,t==1?c:a,t==0?d:b).automatic();
            if(!mode)std::cerr<<"search stalled on "<<w<<'\n';
            ++counts[t][mode];
        }
        for(int t:{0,1,2}) {
            std::cout<<"search case "<<t<<": rank only="<<counts[t][1]
                     <<" closure then rank="<<counts[t][2]<<" stalled="<<counts[t][0]<<'\n';
            check(!counts[t][0],"automatic search failed");
        }
        return 0;
    }
    std::ifstream in(argv[1]); std::string tok;
    check(bool(in>>tok)&&tok=="stage5-v1","wrong certificate header");
    int num=0, nodes=0, drops=0, branches=0, leaves=0, closed=0, depth=0;
    while(in>>tok) {
        auto match=cases.find(tok); check(match!=cases.end(),"unknown or duplicate case");
        const auto [type,labels]=match->second; (void)labels; cases.erase(match);
        char p; check(bool(in>>p)&&p=='P',"missing case marker");
        Search t(tok,type==1?c:a,type==0?d:b);
        t.replay(in,Search::Knowledge(t.net));
        ++num; nodes+=t.nodes; drops+=t.removed; leaves+=t.leaves; branches+=t.branches;
        closed+=t.empty; depth=std::max(depth,t.depthmax);
    }
    check(in.eof()&&cases.empty(),"not all cases certified");
    std::cout<<"independent replay: "<<num<<" cases, "<<nodes<<" nodes, "<<drops
             <<" exclusions, "<<branches<<" closure nodes ("<<closed<<" empty), "
             <<leaves<<" rank leaves, depth "<<depth<<'\n';
} catch(const std::exception& e) {
    std::cerr<<"REJECT: "<<e.what()<<'\n'; return 1;
}
