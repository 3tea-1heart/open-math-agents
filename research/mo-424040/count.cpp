#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>

using U64 = std::uint64_t;
using U32 = std::uint32_t;
constexpr unsigned width = 26;
constexpr U64 mask = (U64{1} << width) - 1;

// The low bit is the FIFO head; the highest set bit is a sentinel.
// These closed-form checks use only necessary conditions, never a heuristic.
unsigned min_slots(U32 queue, unsigned next) {
    unsigned h = 31 - __builtin_clz(queue);
    if (h == 0) return 0;
    const U32 lower_mask = (U32{1} << (h-1)) - 1;
    const unsigned repeating = __builtin_popcount(~(queue ^ (queue >> 1)) & lower_mask);
    return h + repeating + ((queue & 1) != next);
}
U32 append(U32 queue, unsigned x) {
    U32 sentinel = U32{1} << (31 - __builtin_clz(queue));
    return queue + (x ? 2 * sentinel : sentinel);
}
U64 key(U32 a, U32 b) { return (static_cast<U64>(a) << width) | b; }
int main(int argc, char** argv) {
    unsigned n = argc==2 ? std::stoul(argv[1]) : 36;
    if(n>50) throw std::runtime_error("n must be at most 50");
    std::unordered_map<U64,U64> ways, after;
    ways.emplace(key(1,1),1);
    std::cout << "0 1\n";
    for(unsigned t=1;t<=n;++t) {
        after.clear();
        after.reserve(ways.size() + ways.size()/4 + 1);
        const unsigned parity=t&1, remain=n-t;
        const auto push = [&](U32 u, U32 v, U64 k) {
            if (std::max(min_slots(u,1-parity),min_slots(v,1-parity)) > remain) return;
            U64& slot=after[key(u,v)];
            if(std::numeric_limits<U64>::max()-slot<k) throw std::overflow_error("count overflow");
            slot+=k;
        };
        for(const auto& [s,k]:ways) {
            U32 u=s>>width, v=s&mask;
            if (2U<=remain || (u==1 && v==1)) push(append(u,parity),append(v,parity),k);
            if (u==1) {push(1,1,k); continue;}
            const bool take_u=(u&1)==parity, take_v=(v&1)==parity;
            if(take_u) push(append(u>>1,parity),v,k);
            if(take_v) push(u,append(v>>1,parity),k);
            if(take_u && take_v) push(u>>1,v>>1,k);
        }
        ways.swap(after);
        const auto it=ways.find(key(1,1));
        std::cout<<t<<' '<<(it==ways.end()?0:it->second)<<'\n';
        if(t%5==0) std::cerr<<"layer "<<t<<": "<<ways.size()<<" states\n";
    }
}
