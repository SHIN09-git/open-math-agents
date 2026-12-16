// Optional alternative replay, using the ordinary Fermat exponent N-1.
// g++ -O3 -std=c++17 direct.cpp -lgmpxx -lgmp -o direct
// ./direct 3      # or ./direct 3 chk3/262474.hex
#include <gmpxx.h>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
int main(int argc,char** argv) try {
    if(argc<2 || argc>3 || std::string(argv[1]).size()!=1)
        throw std::invalid_argument("usage: direct [3|4|5] [final_state.hex]");
    unsigned t=std::stoul(argv[1]);
    if(t<3 || t>5)throw std::invalid_argument("index");
    const unsigned d=12460+83338*t;
    mpz_class power,n,exponent,witness=2,a,b;
    mpz_ui_pow_ui(power.get_mpz_t(),10,d);
    n=(35730*power+1)/83339;
    if(83339*n!=35730*power+1 || n%2==0)
        throw std::logic_error("candidate construction");
    exponent=n-1;
    mpz_powm(a.get_mpz_t(),witness.get_mpz_t(),exponent.get_mpz_t(),n.get_mpz_t());
    if(a==1){
        std::cout<<"inconclusive\n";return 2;
    }
    mpz_powm_ui(b.get_mpz_t(),a.get_mpz_t(),83339,n.get_mpz_t());
    b=(b<<83338)%n;
    if(argc==3) {
        std::ifstream input(argv[2]);
        std::string word;
        if(!(input>>word) || b!=mpz_class(word,16))
            throw std::logic_error("different chain state");
    }
    const mpz_class R("18446744073709551557");
    std::cout<<"t "<<t<<" composite; ordinary_mod "<<a%R
             <<" chain_mod "<<b%R<<"\n";
    return 0;
} catch(const std::exception& e){
    std::cerr<<e.what()<<"\n";return 1;
}
