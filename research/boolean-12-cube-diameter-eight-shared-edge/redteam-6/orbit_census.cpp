// Explicitly mark every labelled ten-wing pattern attained by a supplied placement.
// Input from independent.py. No stabilizer computation or Burnside calculation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Word = uint64_t;
constexpr unsigned W=35, K=10;

void need(bool b, const char* reason) { if (!b) throw runtime_error(reason); }

int main() try {
    array<unsigned,W> sides{};
    array<int,256> index{};
    index.fill(-1);
    for (unsigned i=0; i<W; ++i) {
        unsigned &s=sides[i];
        need(bool(cin>>s) && s<128 && popcount(s)==4 && index[s]<0,"bad wing sides");
        index[s]=index[s^255]=i;
    }
    array<unsigned,8> p{0,1,2,3,4,5,6,7};
    vector<array<Word,W>> action;
    do {
        array<Word,W> row{};
        Word seen=0;
        for (unsigned j=0; j<W; ++j) {
            unsigned s=0;
            for (unsigned i=0; i<8; ++i) if ((sides[j]>>i)&1) s|=1u<<p[i];
            need(index[s]>=0,"map misses wing index");
            row[j]=Word(1)<<index[s];
            need(!(seen&row[j]),"nonbijective wing map");
            seen|=row[j];
        }
        action.push_back(row);
    } while (next_permutation(p.begin(),p.end()));
    need(action.size()==40320,"missing coordinate permutations");
    unsigned choose[W+1][K+1]{};
    for (unsigned n=0;n<=W;++n) {
        choose[n][0]=1;
        for (unsigned k=1;k<=K && k<=n;++k)
            choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
    }
    auto rank = [&](Word m) {
        unsigned r=0;
        for (unsigned k=1;m;++k,m&=m-1) r+=choose[countr_zero(m)][k];
        return r;
    };
    const unsigned total=choose[W][K];
    vector<Word> bits((total+63u)/64u);
    auto mark = [&](unsigned r) {
        need(r<total,"rank out of bounds");
        const auto offset=Word(1)<<(r%64);
        Word &bucket=bits[r/64];
        const bool fresh=!(bucket&offset);
        bucket|=offset;
        return fresh;
    };
    unsigned n=0, covered=0;
    need(bool(cin>>n) && n>0,"invalid representative count");
    for (unsigned i=0;i<n;++i) {
        Word m=0; unsigned declared=0;
        need(bool(cin>>m>>declared) && m<(Word(1)<<W) && popcount(m)==K,"bad representative");
        need(mark(rank(m)),"representative repeats an orbit");
        unsigned j=0;
        array<unsigned,K> members{};
        for (Word w=m;w;w&=w-1) members[j++]=countr_zero(w);
        unsigned here=1;
        for (const auto& row: action) {
            Word image=0;
            for (auto a:members) image|=row[a];
            here+=mark(rank(image));
        }
        need(here==declared,"wrong orbit size");
        covered+=here;
    }
    string extra;
    need(!(cin>>extra),"trailing input");
    need(covered==total,"uncovered patterns");
    cout<<n<<" disjoint orbits explicitly mark all "<<covered<<" labelled patterns = choose("<<W<<","<<K<<")\n";
    return 0;
} catch (const exception& e) {
    cerr<<e.what()<<'\n';
    return 1;
}
