#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t; using Z=mpz_class;
const std::vector<unsigned> primes={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
struct Group{unsigned mod; std::vector<U> masks;};
std::vector<Group> build(unsigned cap){std::vector<Group> g;std::vector<unsigned> ps;unsigned m=1;auto flush=[&]{if(ps.empty())return;Group a{m,std::vector<U>(m,~U(0))};for(unsigned r=0;r<m;++r)for(unsigned p:ps)for(unsigned j=0;j<64;++j)if((r+2*j)%p==0)a.masks[r]&=~(U(1)<<j);g.push_back(std::move(a));ps.clear();m=1;};for(unsigned p:primes){if(m*p>cap)flush();ps.push_back(p);m*=p;}flush();return g;}
struct Stats{U tests=0,blocks=0;};
Z mask_next(const Z& n,const std::vector<Group>& g,Stats& s){Z x=n+1;if(mpz_even_p(x.get_mpz_t()))++x;Z y;for(;;x+=128){++s.blocks;U mask=~U(0);for(auto& a:g){mask &= a.masks[mpz_fdiv_ui(x.get_mpz_t(),a.mod)];if(!mask)break;}while(mask){unsigned j=std::countr_zero(mask);mask&=mask-1;y=x+2*j;++s.tests;if(mpz_probab_prime_p(y.get_mpz_t(),25))return y;}}}
Z trial_next(const Z& n,Stats& s){Z x=n+1;if(mpz_even_p(x.get_mpz_t()))++x;for(;;x+=2){bool ok=true;for(unsigned p:primes)if(mpz_fdiv_ui(x.get_mpz_t(),p)==0){ok=false;break;}if(ok){++s.tests;if(mpz_probab_prime_p(x.get_mpz_t(),25))return x;}}}
Z gmp_next(const Z& n){Z y;mpz_nextprime(y.get_mpz_t(),n.get_mpz_t());return y;}
int main(){std::cout<<"GMP "<<gmp_version<<"\n";auto t0=std::chrono::steady_clock::now();auto groups=build(5000);auto t1=std::chrono::steady_clock::now();size_t bytes=0;std::cout<<"groups ";for(auto& g:groups){bytes+=8*g.masks.size();std::cout<<g.mod<<" ";}std::cout<<" bytes "<<bytes<<" build_ms "<<std::chrono::duration<double,std::milli>(t1-t0).count()<<"\n";
gmp_randclass rng(gmp_randinit_mt);rng.seed(20261126);for(auto [bits,count]:std::vector<std::pair<unsigned,int>>{{64,10000},{256,1000},{1024,100}}){std::vector<Z> input,ref;for(int i=0;i<count;++i){Z x=rng.get_z_bits(bits-1);mpz_setbit(x.get_mpz_t(),bits-1);input.push_back(x);ref.push_back(gmp_next(x));}std::cout<<"bits "<<bits<<" n "<<count<<"\n";std::vector<std::vector<double>> times(3);for(int repeat=0;repeat<3;++repeat)for(int k=0;k<3;++k){int method=(repeat+k)%3;Stats stats;int mismatches=0;auto start=std::chrono::steady_clock::now();for(int i=0;i<count;++i){Z y=method==0?gmp_next(input[i]):method==1?trial_next(input[i],stats):mask_next(input[i],groups,stats);mismatches+=(y!=ref[i]);}double ms=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();times[method].push_back(ms);std::cout<<"method "<<method<<" rep "<<repeat<<" ms "<<ms<<" mismatches "<<mismatches<<" tests "<<stats.tests<<" blocks "<<stats.blocks<<"\n";}for(int m=0;m<3;++m){auto& v=times[m];std::sort(v.begin(),v.end());std::cout<<"median "<<m<<" "<<v[1]<<"\n";}std::cout<<std::flush;}}
