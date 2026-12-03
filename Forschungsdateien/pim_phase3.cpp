#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
#include <limits>
using Z=mpz_class; using U=uint64_t;
struct Group {unsigned long product=1; std::vector<unsigned> ps;};
std::vector<Group> groups(unsigned q){std::vector<Group> g(1); for(unsigned p=3;p<=q;p+=2){bool prime=true;for(unsigned d=3;d<=p/d;d+=2)if(p%d==0){prime=false;break;}if(!prime)continue;if(g.back().product>std::numeric_limits<unsigned long>::max()/p)g.emplace_back();g.back().product*=p;g.back().ps.push_back(p);}return g;}
struct Stats{U tests=0,mods=0,blocks=0;};
Z next(const Z& n,const std::vector<Group>& g,unsigned B,bool packed,Stats& s){if(n<2)return 2;Z x=n+1;if(mpz_even_p(x.get_mpz_t()))++x;Z y;std::vector<U> a(B/64);for(;;x+=2*B){++s.blocks;std::fill(a.begin(),a.end(),~U(0));for(auto& h:g){unsigned long r=0;if(packed){r=mpz_fdiv_ui(x.get_mpz_t(),h.product);++s.mods;}for(auto p:h.ps){unsigned t;if(packed)t=r%p;else{t=mpz_fdiv_ui(x.get_mpz_t(),p);++s.mods;}unsigned d=t?p-t:0;if(d&1)d+=p;for(unsigned j=d/2;j<B;j+=p){if(x<=p && x+2*j==p)continue;a[j/64]&=~(U(1)<<(j%64));}}}for(unsigned i=0;i<a.size();++i){U w=a[i];while(w){unsigned j=std::countr_zero(w);w&=w-1;y=x+2*(i*64+j);++s.tests;if(mpz_probab_prime_p(y.get_mpz_t(),25))return y;}}}}
Z ref(const Z& x){Z y;mpz_nextprime(y.get_mpz_t(),x.get_mpz_t());return y;}
struct Config{unsigned q,b;bool packed;const char* name;};
int main(){std::cout<<"GMP "<<gmp_version<<" unsigned long bits "<<sizeof(unsigned long)*8<<"\n";gmp_randclass rng(gmp_randinit_mt);rng.seed(20261126);std::vector<Config> cfg={{997,128,true,"packed997/128"},{4093,256,true,"packed4093/256"},{8191,512,true,"packed8191/512"},{4093,256,false,"direct4093/256"},{0,0,false,"GMP"}};std::vector<std::vector<Group>> gs;for(auto c:cfg)gs.push_back(groups(c.q));for(auto [bits,count]:std::vector<std::pair<unsigned,int>>{{64,1000},{256,300},{1024,32}}){std::vector<Z> v,refs;for(int i=0;i<count;++i){Z x=rng.get_z_bits(bits-1);mpz_setbit(x.get_mpz_t(),bits-1);v.push_back(x);refs.push_back(ref(x));}std::vector<std::vector<double>> times(cfg.size());std::vector<Stats> stats(cfg.size());std::vector<int> bad(cfg.size());for(unsigned r=0;r<3;++r)for(unsigned k=0;k<cfg.size();++k){unsigned m=(r+k)%cfg.size();Stats s;int err=0;auto start=std::chrono::steady_clock::now();for(int i=0;i<count;++i){Z y=cfg[m].q?next(v[i],gs[m],cfg[m].b,cfg[m].packed,s):ref(v[i]);err+=y!=refs[i];}times[m].push_back(std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count());stats[m]=s;bad[m]+=err;}std::cout<<"bits="<<bits<<" n="<<count<<"\n";for(unsigned m=0;m<cfg.size();++m){std::sort(times[m].begin(),times[m].end());auto s=stats[m];std::cout<<cfg[m].name<<" ms="<<times[m][1]<<" tests="<<s.tests<<" bigmods="<<s.mods<<" blocks="<<s.blocks<<" mismatches="<<bad[m]<<" groups="<<gs[m].size()<<"\n";}std::cout<<std::flush;}}
