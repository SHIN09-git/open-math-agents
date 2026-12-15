// Second implementation: split the large parity class once more modulo 4.
// Directly generate the AP constraints, including watches for all non-pairs.
// No lookahead, capacity table, PEXT/PDEP, or AP step formula from search.cpp.
#include <algorithm>
#include <cstdlib>
#include <string>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstring>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
U bit(int i){return U(1)<<i;}
int pop(U m){return __builtin_popcountll(m);}
int first(U m){return __builtin_ctzll(m);}
U all(int n){return bit(n)-1;}
struct C {
  int n,minimum;
  U ahead[32][9]{}; int num[32]{};
  std::vector<U> legal;
  C(int n_,int need):n(n_),minimum(need) {
    for(int i=0;i<n;++i) for(int d=1;4*d<=i;++d)
      ahead[i][num[i]++]=bit(i-d)|bit(i-2*d)|bit(i-3*d)|bit(i-4*d);
    build(0,0,0);
  }
  void build(int i,U m,int size){
    if(size+n-i<minimum)return;
    if(i==n){legal.push_back(m);return;}
    build(i+1,m,size);
    for(int j=0;j<num[i];++j) if((m&ahead[i][j])==ahead[i][j])return;
    build(i+1,m|bit(i),size+1);
  }
};

struct Ref {
  struct Row{U need,others;};
  struct Table { U values[32]; };
  int n,p,na,nb;
  Table mask[8][256]{}, active{};
  U edge[60]{}, current=0;
  Row watches[60][128]{};
  int h5[60]{},len[60]{};
  U visits=0,bans=0,packcuts=0;
  Ref(int size,int parity):n(size),p(parity),na((n+1-p)/2),nb(n-na){
    // Build tables by enumerating every original AP twice:
    // B-only first, then mixed constraints.
    for(int pass=0;pass<2;++pass) {
      for(int d=1;4*d<n;++d)for(int a=0;a+4*d<n;++a){
        U prep=0,rest=0;
        for(int x=a;x<=a+4*d;x+=d) {
          if(x%2==p)prep|=bit(x/2);else rest|=bit(x/2);
        }
        if(!rest || bool(prep)!=bool(pass))continue;
        if(pass){
          if(d%2==0||d>29)throw std::runtime_error("bad d");
          int k=(d-1)+(pop(rest)==3);
          int start=first(rest);
          U bases=bit(start)|bit(start+d);
          if(k%2)bases|=bit(start+2*d);
          if(rest!=bases)throw std::runtime_error("bad row");
          for(int i=0;i<8;++i){
            int need=(prep>>(8*i))&255;
            for(int m=0;m<256;++m)
              if((m&need)==need)mask[i][m].values[k]|=bit(start);
          }
          if(pop(rest)==2)continue;
        }
        for(U left=rest;left;left&=left-1) {
          int i=first(left);
          if(len[i]==128)throw std::runtime_error("watch overflow");
          watches[i][len[i]++]={prep,rest^bit(i)};
          if(!pass)++h5[i];
        }
      }
    }
  }
  void set(U a) {
    current=a;
    active=mask[0][a&255];
    for(int j=1;j<8;++j) {
      auto& row=mask[j][(a>>(8*j))&255];
      for(int k=0;k<32;++k)active.values[k]&=row.values[k];
    }
    std::fill_n(edge,nb,0);
    for(int d=1;d<=29;d+=2)
      for(U x=active.values[d-1];x;x&=x-1) {
        int i=first(x);
        edge[i]|=bit(i+d); edge[i+d]|=bit(i);
      }
  }
  U reject(int i,U u) {
    ++bans;
    U hit=edge[i];
    if(u)for(int j=(pop(u)<3?h5[i]:0);j<len[i];++j) {
      auto &r=watches[i][j];
      U left=r.others&~u;
      if((current&r.need)==r.need && !(left&(left-1)))hit|=left;
    }
    return hit;
  }
  // Every completion must omit at least one remaining point of a row.
  // First use static pairs, then triples (possibly partly selected),
  // then ordinary free progressions. A maximal packing is not required.
  // Greedily pack disjoint residual constraints. The unpaired set
  // 'spare' must be taken in full if the upper bound equals need.
  int estimate(U f,U u,int need,U& spare){
    int top=pop(f);
    U rest=f;
    spare=0;
    while(rest) {
      int i=first(rest);
      rest^=bit(i);
      U options=edge[i]&rest;
      if(options){
        rest&=~(options&-options);
        if(--top<need)return top;
      } else spare|=bit(i);
    }
    for(int d=1;d<=29;d+=2) {
      U v=spare|u;
      U starts=active.values[d]&v&(v>>d)&(v>>(2*d));
      while(starts) {
        U b=starts&-starts; starts^=b;
        U q=b|(b<<d)|(b<<(2*d));
        if(!(q&~(spare|u))){
          if(!(q&spare)) throw std::logic_error("selected triple");
          spare&=~q;
          if(--top<need)return top;
        }
      }
    }
    if(pop(spare)>=5) for(int d=1;4*d<nb;++d){
      U z=spare&(spare>>d)&(spare>>(2*d))&(spare>>(3*d))&(spare>>(4*d));
      while(z) {
        U a=z&-z;z^=a;
        U e=a|(a<<d)|(a<<(2*d))|(a<<(3*d))|(a<<(4*d));
        if(!(e&~spare)) {
          spare^=e;
          if(--top<need)return top;
        }
      }
    }
    return top;
  }
  // Enumerate every legal extension adding between need and room points.
  // On reaching need, emit this solution and every allowed larger superset.
  template<class Proc>
  void find(U f,U u,int need,int room,Proc& emit) {
    while(pop(f)>=need) {
      ++visits;
      if(need<=0) {
        emit(u);
        if(!room)return;
        while(f) {
          int i=first(f);
          f^=bit(i);
          find(f&~reject(i,u),u|bit(i),need-1,room-1,emit);
        }
        return;
      }
      U spare=0;
      int hi=estimate(f,u,need,spare);
      if(hi<need){++packcuts;return;}
      if(hi==need && spare) {
        while(spare){
          int i=first(spare);
          if(!(f&bit(i)))return;
          f=(f^bit(i))&~reject(i,u);
          spare^=bit(i); u|=bit(i);
          --room;--need;
        }
        continue;
      }
      int pick=first(f),score=-1;
      for(U pool=f;pool;pool&=pool-1){
        int i=first(pool), deg=pop(edge[i]&f);
        if(deg>score){pick=i;score=deg;}
      }
      f^=bit(pick);
      find(f&~reject(pick,u),u|bit(pick),need-1,room-1,emit);
    }
  }
};

U spread(U m,int q){
  U a=0;
  for(;m;m&=m-1)a|=bit(first(m)*2+q);
  return a;
}
U reflect(U a,int n) {
  U out=0;
  for(;a;a&=a-1)out|=bit(n-1-first(a));
  return out;
}

#ifndef REFERENCE_NO_MAIN
constexpr int PARTS=128, GROUPS=1024;
struct Summary {
  U all_a=0, tested=0, sum=0;
  U hist[25]{};
};
int group_of[1<<18];

int main(int argc,char**argv) try {
  if(argc!=2)throw std::invalid_argument("usage: reference part");
  int part=std::stoi(argv[1]);
  if(part<0 || part>=PARTS)throw std::invalid_argument("part out of range");
  // Translate to the other program's partition for reporting only.
  for(U i=0;i<(1<<18);++i)
    group_of[(1664525*i+1013904223)&all(18)]=int(i/256);
  C large(30,18),small(29,18);
  if(large.legal.size()!=1066738 || small.legal.size()!=252002)
    throw std::runtime_error("base enumeration counts");
  for(int p=0;p<2;++p){
    Ref big(117,p);
    Summary stats[GROUPS]{};
    U processed[2]{}, work[2]{}, palindromes=0;
    for(int q=0;q<2;++q){
      Ref sub(big.na,q);
      const auto& a=sub.na==30?large.legal:small.legal;
      for(int f=part;f<int(a.size());f+=PARTS) {
        ++processed[q];
        U c=a[f];
        sub.set(c);
        int size=pop(c);
        U cfull=spread(c,q);
        auto alist=[&](U d){
          U x=cfull|spread(d,1-q);
          int len=pop(x);
          if(len<35 || len>59)throw std::runtime_error("A size");
          Summary& row=stats[group_of[x&all(18)]];
          ++row.all_a;
          ++row.hist[len-35];
          U y=reflect(x,big.na);
          if(y<x)return; // use smaller orientation, opposite to search.cpp
          if(y==x)++palindromes;
          // Report using the larger representative, but actually solve x.
          Summary& checked=stats[group_of[y&all(18)]];
          ++checked.tested;
          checked.sum+=y;
          big.set(x);
          auto found=[&](U b){
            std::cerr<<"possible witness "<<p<<" "<<x<<" "<<b<<"\n";
            std::exit(2);
          };
          big.find(all(big.nb),0,69-len,69-len,found);
        };
        // The inner parity class C is the larger of the two.
        // When they tie, q=0 is the unique convention.
        sub.find(all(sub.nb),0,35-size,size-q,alist);
      }
      work[q]=sub.visits;
    }
    std::cout<<part<<" "<<p<<" "<<processed[0]<<" "<<processed[1]<<" "
             <<work[0]<<" "<<work[1]<<" "<<big.visits<<" "<<palindromes<<"\n";
    for(int g=0;g<GROUPS;++g){
      const auto& s=stats[g];
      std::cout<<g<<" "<<s.all_a<<" "<<s.tested<<" "<<s.sum;
      for(U t:s.hist)std::cout<<" "<<t;
      std::cout<<"\n";
    }
  }
  if(!std::cout)throw std::runtime_error("output error");
  return 0;
} catch(const std::exception& e) {
  std::cerr<<e.what()<<"\n";return 1;
}
#endif
