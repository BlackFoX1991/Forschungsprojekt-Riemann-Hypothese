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

std::vector<unsigned> make_primes(unsigned q){std::vector<unsigned> p;for(unsigned i=3;i<=q;i+=2){bool ok=true;for(unsigned j:p){if(j*j>i)break;if(i%j==0){ok=false;break;}}if(ok)p.push_back(i);}return p;}
Z extended(const Z& n,const std::vector<Group>& g,const std::vector<unsigned>& ps,Stats& s){constexpr unsigned B=512;Z x=n+1;if(mpz_even_p(x.get_mpz_t()))++x;Z y;for(;;x+=2*B){++s.blocks;U a[B/64];for(auto& w:a)w=~U(0);for(auto& v:g){unsigned r=mpz_fdiv_ui(x.get_mpz_t(),v.mod);for(unsigned i=0;i<B/64;++i){a[i]&=v.masks[r];r=(r+128)%v.mod;}}for(unsigned p:ps){if(p<=97)continue;unsigned r=mpz_fdiv_ui(x.get_mpz_t(),p);unsigned d=r?p-r:0;if(d&1)d+=p;for(unsigned j=d/2;j<B;j+=p)a[j/64]&=~(U(1)<<(j%64));}for(unsigned i=0;i<B/64;++i){U mask=a[i];while(mask){unsigned j=std::countr_zero(mask);mask&=mask-1;y=x+2*(i*64+j);++s.tests;if(mpz_probab_prime_p(y.get_mpz_t(),25))return y;}}}}
int main(){auto g=build(5000);auto p1=make_primes(997);auto p2=make_primes(4093);gmp_randclass rng(gmp_randinit_mt);rng.seed(20261127);for(auto [bits,count]:std::vector<std::pair<unsigned,int>>{{256,400},{1024,60}}){std::vector<Z> in,ref;for(int i=0;i<count;++i){Z x=rng.get_z_bits(bits-1);mpz_setbit(x.get_mpz_t(),bits-1);in.push_back(x);ref.push_back(gmp_next(x));}std::cout<<"bits "<<bits<<" n "<<count<<"\n";std::vector<std::vector<double>> ts(4);for(int r=0;r<3;++r)for(int k=0;k<4;++k){int m=(r+k)%4;Stats s;int bad=0;auto start=std::chrono::steady_clock::now();for(int i=0;i<count;++i){Z y=m==0?gmp_next(in[i]):m==1?mask_next(in[i],g,s):extended(in[i],g,m==2?p1:p2,s);bad+=y!=ref[i];}double ms=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();ts[m].push_back(ms);std::cout<<"method "<<m<<" run "<<r<<" ms "<<ms<<" tests "<<s.tests<<" mismatches "<<bad<<"\n";}for(int m=0;m<4;++m){std::sort(ts[m].begin(),ts[m].end());std::cout<<"median "<<m<<" "<<ts[m][1]<<"\n";}std::cout<<std::flush;}}
