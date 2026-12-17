#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
int main(int argc,char**argv){
  assert(argc==2);
  std::ifstream in(argv[1]); int x,n=0;
  __uint128_t s=0;
  while(in>>x){
    assert(x>=0&&x<126);__uint128_t b=__uint128_t(1)<<x;
    assert(!(s&b));s|=b;++n;
  }
  assert(in.eof());assert(n==73);
  for(int d=1;4*d<127;++d) assert(!(s&(s>>d)&(s>>(2*d))&(s>>(3*d))&(s>>(4*d))));
  std::cout<<"73 points, no five-term progression by 128-bit shift intersection\n";
}
