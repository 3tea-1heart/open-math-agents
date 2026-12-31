// Integer certificate for a finite subgraph of mafei-12's compressed walk.
// Recurrence and cutoff from proof-en.md, sections 2 and 4, at
// https://github.com/mafei-12/parity-pattern-avoidance/tree/f83df8f57b35e02d3e925263c94162c4fdacbfbb
// This implementation is independent. The cutoff can discard any states:
// only the final componentwise inequalities and a positive root matter.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t; // high sentinel, head immediately below it
using Int = __uint128_t;
using Row = std::array<unsigned,4>; // zero points to a zero-valued sink
int length(Word w) { return 63 - __builtin_clzll(w); }
int cost(Word w, int offset) {
    int n = length(w), g = n, run = n+offset, bit = 0;
    for (int i=n-1; i>=0; --i) {
        if (int((w>>i)&1) != bit) {
            g += 1 + (run&1);
            run = 0;
            bit ^= 1;
        }
        ++run;
    }
    return g;
}
std::vector<Row> graph(int limit, int offset) {
    std::vector<Word> words{0,1};
    std::unordered_map<Word,unsigned> id{{1,1}};
    std::vector<Row> rows(1);
    for (std::size_t i=1; i<words.size(); ++i) {
        Word w=words[i];
        int h=length(w);
        Word top=Word(1)<<h, u=w^(top-1);
        Row row{};
        int k=0;
        auto add=[&](Word z) {
            if (cost(z,offset)>limit) return;
            auto [it, fresh]=id.emplace(z,words.size());
            if (fresh) words.push_back(z);
            row.at(k++)=it->second;
        };
        if (h && !(w & (top>>1))) {
            add((w^top) | (top>>1));
            int q=0;
            while (q<h && !((w>>(h-1-q))&1)) ++q;
            if (q&1) add((top<<1) | (w^top));
        }
        const Word c=1-offset;
        if ((h&1)==offset) {
            add(u);
            add((u<<2)|(3*c));
        } else {
            add((u<<1)|c);
            int q=0;
            while (q<h && ((u>>q)&1)==c) ++q;
            if (q&1) add((u<<3)|(7*c));
        }
        rows.push_back(row);
    }
    return rows;
}

// At most 4 children. Keep all inputs below 2^102, so a row sum
// times 10^6 still fits in 128 bits. Rounding is used only in search.
constexpr Int ceiling = Int(1)<<102;
constexpr unsigned D=1000000;
Int sum(const Row &r,const std::vector<Int>& v) {
    return v[r[0]]+v[r[1]]+v[r[2]]+v[r[3]];
}
int main(int argc,char** argv) {
    int offset=argc>4?std::stoi(argv[4]):0;
    int limit=argc>1?std::stoi(argv[1]):38;
    int steps=argc>2?std::stoi(argv[2]):740;
    auto target=argc>3?std::stoul(argv[3]):2304746UL;
    if(limit<1 || limit>38 || steps<1 || steps>2000 || target>16000000 || (offset!=0 && offset!=1) || (offset && steps%2))
        throw std::invalid_argument("parameters out of range");
    auto rows=graph(limit,offset);
    std::cout<<"offset "<<offset<<", cutoff "<<limit<<", vertices "<<rows.size()-1<<std::endl;
    std::vector<Int> v(rows.size()), next(rows.size());
    v[1]=1;
    for(int t=0;t<steps;++t) {
        Int peak=0;
        for(std::size_t i=1;i<rows.size();++i) {
            next[i]=sum(rows[i],v);
            peak=std::max(peak,next[i]);
        }
        int shift=peak>=2*ceiling?2:peak>=ceiling?1:0;
        if(shift) for(auto& x:next) x>>=shift;
        v.swap(next);
    }
    if(v[0] || !v[1]) throw std::runtime_error("invalid support");
    // Opposite parity can only return in even lengths. Verify T² for it.
    // Every input is below 2^102, so 10^6 T²v stays below 2^126.
    if (offset) {
        for (std::size_t i=0;i<rows.size();++i) next[i]=sum(rows[i],v);
    }
    const auto &src=offset?next:v;
    Int floorMin=16*D;
    unsigned positive=0;
    for(std::size_t i=1;i<v.size();++i) {
        if(v[i]>=ceiling) throw std::overflow_error("vector too large");
        if(v[i]) {
            ++positive;
            floorMin=std::min(floorMin,D*sum(rows[i],src)/v[i]);
        }
    }
    std::cout<<"steps "<<steps<<", positive "<<positive
             <<", floor of scaled minimum "<<unsigned(floorMin)<<std::endl;
    for(std::size_t i=1;i<v.size();++i)
        if(D*sum(rows[i],src)<target*v[i]) throw std::runtime_error("certificate failed");
    std::cout<<"verified power "<<1+offset<<": "<<target<<"/"<<D<<'\n';
}
