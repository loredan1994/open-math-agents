// Independently counts binary grids satisfying the nine windows and equal-neighbour rules.
// The finite cluster expansion is described in Mapika's research/nine-windows-sum-five/proof.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Cell = std::pair<int,int>;
using Shape = std::vector<Cell>;
using Word = std::uint64_t;
using Count = std::int64_t;
constexpr Word high = 0x888888888ULL;
constexpr Word five = 0x555555555ULL;
constexpr std::array<Cell,4> steps{{{-1,0},{1,0},{0,-1},{0,1}}};

std::set<Shape> next_shapes(const std::set<Shape>& group) {
    std::set<Shape> out;
    for (const auto& shape : group) for (auto [x,y] : shape) {
        for (int dx=-2; dx<=2; ++dx) for (int dy=-2; dy<=2; ++dy) {
            if (std::abs(dx)+std::abs(dy)>2) continue;
            Cell point{x+dx,y+dy};
            if (std::find(shape.begin(),shape.end(),point)!=shape.end()) continue;
            auto bigger=shape;
            bigger.push_back(point);
            auto xmin=std::min(0,point.first), ymin=std::min(0,point.second);
            for (auto& [u,v]: bigger) { u-=xmin; v-=ymin; }
            std::sort(bigger.begin(),bigger.end());
            out.insert(std::move(bigger));
        }
    }
    return out;
}

struct Placement { std::vector<int> cells; Word weight; };
bool fits(Word small,Word big) { return (((big|high)-small)&high)==high; }

struct Board {
    int n;
    std::vector<Word> windows;
    std::vector<Placement> small;
    std::map<Word,Count> twice_log;

    explicit Board(int size) : n(size), windows(n*n,0) {
        for (int x=0;x<n;++x) for (int y=0;y<n;++y) {
            for (int i=0;i<3;++i) for (int j=0;j<3;++j)
                if (i<=x && x<i+n-2 && j<=y && y<j+n-2)
                    windows[x*n+y] |= Word(1)<<(4*(3*i+j));
        }
    }

    bool on(int x,int y) const {return 0<=x && x<n && 0<=y && y<n;}
    bool zeros_ok(const std::vector<int>& cells) const {
        auto occupied=[&](int u,int v){return std::find(cells.begin(),cells.end(),u*n+v)!=cells.end();};
        for (int p:cells) for (auto [dx,dy]:steps) {
            int x=p/n+dx,y=p%n+dy;
            if (!on(x,y)||occupied(x,y)) continue;
            bool partner=false;
            for (auto [du,dv]:steps) if (on(x+du,y+dv)&&!occupied(x+du,y+dv)) {
                partner=true; break;
            }
            if (!partner) return false;
        }
        return true;
    }

    void add_shape(const Shape& shape) {
        int height=0,width=0;
        for(auto [x,y]:shape) {
            height=std::max(height,x+1);width=std::max(width,y+1);
            bool partner=false;
            for (auto [u,v]:shape) if (std::abs(x-u)+std::abs(y-v)==1) { partner=true; break; }
            if (!partner) return;
        }
        for(int a=0;a+height<=n;++a) for(int b=0;b+width<=n;++b) {
            std::vector<int> cells;
            Word weight=0;
            for(auto [x,y]:shape) {
                int p=(a+x)*n+b+y;
                cells.push_back(p);
                weight+=windows[p];
            }
            if(!zeros_ok(cells)) continue;
            twice_log[weight]+=2;
            if(cells.size()<=3) small.push_back({std::move(cells),weight});
        }
    }

    void add_incompatibilities() {
        // List all placements containing each point, so only local pairs are visited.
        std::vector<std::vector<int>> at(n*n);
        for(int i=0;i<int(small.size());++i) for(int p:small[i].cells) at[p].push_back(i);
        std::vector<int> seen(small.size(),-1);
        for(int i=0;i<int(small.size());++i) {
            if(small[i].cells.size()!=2) continue;
            for(int p:small[i].cells) for(int du=-2;du<=2;++du) for(int dv=-2;dv<=2;++dv) {
                const int x=p/n+du,y=p%n+dv;
                if(std::abs(du)+std::abs(dv)>2 || !on(x,y)) continue;
                for(int j:at[x*n+y]) if(seen[j]!=i) {
                    seen[j]=i;
                    // Domino/domino pairs are visited in both orders; the other order of a
                    // domino/tromino pair needs a factor two.
                    twice_log[small[i].weight+small[j].weight]-=small[j].cells.size()==2?1:2;
                }
            }
        }
    }
};

struct Coefficient {
    struct Term { Word w; Count multiplier; };
    std::array<std::array<std::vector<Term>,6>,9> terms;
    std::unordered_map<Word,Count> memo{{0,1}};
    explicit Coefficient(const std::map<Word,Count>& twice_log) {
        for(auto [w,c]:twice_log) if(c && fits(w,five)) for(int i=0;i<9;++i) {
            int power=(w>>(4*i))&15;
            if(power) for(int bound=power;bound<=5;++bound) terms[i][bound].push_back({w,c*power});
        }
    }
    Count get(Word s) {
        auto known=memo.find(s);
        if(known!=memo.end()) return known->second;
        const std::vector<Term>* chosen=nullptr;
        int index_value=0;
        for(int i=0;i<9;++i) {
            int v=(s>>(4*i))&15;
            if(v && (!chosen || terms[i][v].size()<chosen->size())) {
                chosen=&terms[i][v];index_value=v;
            }
        }
        __int128 numerator=0;
        for(auto term:*chosen) if(fits(term.w,s)) numerator+=__int128(term.multiplier)*get(s-term.w);
        const int divisor=2*index_value;
        if(numerator%divisor!=0 || numerator<0 || numerator/divisor>std::numeric_limits<Count>::max())
            throw std::logic_error("invalid coefficient");
        auto answer=Count(numerator/divisor);
        memo.emplace(s,answer);
        return answer;
    }
};

int main(int argc,char** argv) {
    if(argc<2) return 1;
    std::set<Shape> all, group{{{0,0}}};
    for(int s=2;s<=5;++s) {group=next_shapes(group);all.insert(group.begin(),group.end());}
    for(int k=1;k<argc;++k) {
        auto start=std::chrono::steady_clock::now();
        int n=std::stoi(argv[k]);
        if (n<10) throw std::invalid_argument("six-cell span bound requires n>=10");
        Board b(n);
        for(const auto& shape:all) b.add_shape(shape);
        b.add_incompatibilities();
        Coefficient solver(b.twice_log);
        auto result=solver.get(five);
        std::cout<<n<<" "<<result<<"  states="<<solver.memo.size()<<"  ms="
                 <<std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    }
}
