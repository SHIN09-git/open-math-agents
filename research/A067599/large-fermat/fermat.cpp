// Exact Fermat compositeness test for the 3573 family, t=3,4,5.
// Build: g++ -O3 -std=c++17 fermat.cpp -lgmpxx -lgmp -o fermat
// Run: ./fermat 3    (optional second argument: pre-existing empty scratch directory)
// The program always starts from scratch. Saved states are diagnostics only.
#include <gmpxx.h>
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

namespace fs=std::filesystem;

mpz_class pow10(unsigned n) {
    mpz_class z;
    mpz_ui_pow_ui(z.get_mpz_t(),10,n);
    return z;
}
int main(int argc,char**argv) try {
    if(argc<2||argc>3||std::string(argv[1]).size()!=1)
        throw std::invalid_argument("usage: fermat [3|4|5] [scratch_directory]");
    unsigned t=std::stoul(argv[1]);
    if(t<3||t>5) throw std::invalid_argument("t out of range");
    if(argc==3 && (!fs::is_directory(argv[2]) || !fs::is_empty(argv[2])))
        throw std::invalid_argument("scratch directory must exist and be empty");

    constexpr unsigned CHUNK=4096;
    const unsigned d=12460+83338*t;
    const mpz_class scale=pow10(d),m=35730*scale+1,n=m/83339;
    if(83339*n!=m || n*10<scale || n>=scale || mpz_even_p(n.get_mpz_t()))
        throw std::logic_error("family construction");
    const mpz_class fingerprint("18446744073709551557");
    const mpz_class target=mpz_class(1)<<83338;
    if(target>=n) throw std::logic_error("oversize target");
    mpz_class y=mpz_class(1)<<35730;
    std::cout<<"t "<<t<<" digits "<<d<<" bits "<<mpz_sizeinbase(n.get_mpz_t(),2)
             <<" n_mod "<<n%fingerprint<<" target_mod "<<target%fingerprint<<std::endl;
    for(unsigned done=0;done<d;) {
        unsigned next=std::min(d,done+CHUNK);
        mpz_class e=pow10(next-done),z;
        mpz_powm(z.get_mpz_t(),y.get_mpz_t(),e.get_mpz_t(),n.get_mpz_t());
        y.swap(z);
        if(y<0 || y>=n) throw std::logic_error("residue out of range");
        done=next;
        std::cout<<done<<" "<<y%fingerprint<<std::endl;
        if(argc==3) {
            const auto path=fs::path(argv[2])/(std::to_string(done)+".hex");
            std::ofstream out(path);
            out<<y.get_str(16)<<"\n";out.close();
            if(!out) throw std::runtime_error("checkpoint write failed");
        }
    }
    if(y==target) {
        std::cout<<"inconclusive: no witness"<<std::endl;
        return 2;
    }
    mpz_class a=y-target,common;
    mpz_gcd(common.get_mpz_t(),a.get_mpz_t(),n.get_mpz_t());
    std::cout<<"composite gcd "<<common<<std::endl;
    return 0;
} catch(const std::exception &e){
    std::cerr<<e.what()<<"\n";return 1;
}

