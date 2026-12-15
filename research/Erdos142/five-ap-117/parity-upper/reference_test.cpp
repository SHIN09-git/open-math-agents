// Reference implementation tests. Brute-force all legal B extensions.
#define REFERENCE_NO_MAIN
#include "reference.cpp"
#include <random>

bool clean(U a, U b, int n, int p) {
  for(int i=0;i<n;++i)for(int d=1;i+4*d<n;++d){
    bool contains=true;
    for(int j=i;j<=i+4*d;j+=d)
      if(!(((j%2==p)?a:b)&bit(j/2)))contains=false;
    if(contains)return false;
  }
  return true;
}

U cases=0,checks=0;
void run_case(Ref& s, U a, U f, int min_size, int max_size, U fixed=0) {
  std::vector<U> expected,got;
  for(U d=f;;d=(d-1)&f) {
    if(pop(d)>=min_size && pop(d)<=max_size) {
      ++checks;
      if(clean(a,fixed|d,s.n,s.p))expected.push_back(fixed|d);
    }
    if(!d)break;
  }
  auto emit=[&](U x){got.push_back(x);};
  s.set(a);
  U use=0;
  for(U t=fixed;t;t&=t-1){
    int i=first(t);
    f&=~s.reject(i,use);
    use|=bit(i);
  }
  s.find(f,use,min_size,max_size,emit);
  std::sort(got.begin(),got.end());
  std::reverse(expected.begin(),expected.end());
  if(got!=expected)throw std::logic_error("different completions");
  ++cases;
}

int main() {
  std::mt19937_64 rng(11769);
  for(int p=0;p<2;++p) {
    for(int n=5;n<=16;++n){
      Ref s(n,p);
      for(U a=0;a<=all(s.na);++a)if(clean(a,0,n,p)){
        run_case(s,a,all(s.nb),0,s.nb);
        run_case(s,a,all(s.nb),(s.nb+1)/2,s.nb-1);
      }
    }
    Ref s(117,p);
    for(int round=0;round<240;++round){
      U a=0,f=0,u=0;
      for(int i=0;i<110;++i) {
        U m=a|bit(rng()%s.na);
        if(clean(m,0,s.n,p))a=m;
      }
      for(int i=0;i<round%14;++i){
        U m=u|bit(rng()%s.nb);
        if(clean(a,m,s.n,p))u=m;
      }
      for(int i=0;i<12;++i)f|=bit(rng()%s.nb);
      f&=~u;
      int k=pop(f);
      run_case(s,a,f,k/3,k,u);
    }
  }
  std::cout<<"Reference checks: "<<cases<<" subinstances, "<<checks
           <<" brute-force completions considered\n";
}
