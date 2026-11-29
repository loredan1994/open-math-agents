// Row-mask cross-check for small boards. Enumerates admissible transitions with no
// connected-cluster or coefficient calculations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Signature=std::array<int,3>;
using Count=std::int64_t;

struct Counter {
    int n,full;
    std::vector<int> rows;
    std::vector<Signature> weight;
    std::vector<std::vector<int>> matches;

    explicit Counter(int width) : n(width),full((1<<n)-1),rows(n,0),weight(1<<n),matches(1<<n) {
        for(int mask=0;mask<=full;++mask) for(int j=0;j<3;++j)
            weight[mask][j]=__builtin_popcount((mask>>j)&((1<<(n-2))-1));
        for(int m=0;m<=full;++m) for(int v=0;v<=full;++v)
            if(weight[m]==weight[v]) matches[m].push_back(v);
    }

    bool neighbors(int prev,int mid,int next,bool before,bool after) const {
        int left=(~(mid^(mid<<1)))&(full-1);
        int right=(~(mid^(mid>>1)))&(full>>1);
        int up=before?~(prev^mid):0;
        int down=after?~(next^mid):0;
        return ((left|right|up|down)&full)==full;
    }

    Count visit(int i,Signature totals) {
        if(i==n) return neighbors(rows[n-2],rows[n-1],0,true,false);
        Count total=0;
        auto append=[&](int mask) {
            Signature updated=totals;
            if(i<n-2) for(int j=0;j<3;++j) {
                updated[j]+=weight[mask][j];
                if(updated[j]>5 || (i==n-3 && updated[j]!=5)) return;
            }
            if(i && !neighbors(i>=2?rows[i-2]:0,rows[i-1],mask,i>=2,true)) return;
            rows[i]=mask;
            total+=visit(i+1,updated);
        };
        if(i>=n-2) {
            for(int mask:matches[rows[i-(n-2)]]) append(mask);
        } else {
            for(int mask=0;mask<=full;++mask) append(mask);
        }
        return total;
    }
};

int main(int argc,char** argv) {
    if(argc<2) return 1;
    for(int i=1;i<argc;++i) {
        int n=std::stoi(argv[i]);
        if(n<4||n>12) return 2;
        std::cout<<n<<" "<<Counter(n).visit(0,{0,0,0})<<std::endl;
    }
}
