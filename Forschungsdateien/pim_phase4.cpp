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
Z ref(const Z& x){Z y;mpz_nextprime(y.get_mpz_t(),x.get_mpz_t());return y;}
#include <array>
#include <cmath>
using Clock=std::chrono::steady_clock;
constexpr unsigned B=512; constexpr int L=5;
std::array<unsigned,L> bounds{97,997,4093,16381,65521};
using Mask=std::array<U,B/64>;
struct Stage{std::vector<Group> gs;double density=1;};
std::array<Stage,L> stages(){std::array<Stage,L> a;auto all=groups(bounds.back());unsigned k=0;for(auto& g:all)for(auto p:g.ps){while(p>bounds[k])++k;auto& s=a[k];if(s.gs.empty()||s.gs.back().product>std::numeric_limits<unsigned long>::max()/p)s.gs.emplace_back();s.gs.back().product*=p;s.gs.back().ps.push_back(p);s.density*=1.-1./p;}return a;}
void filter(Mask& a,const Z& x,const Stage& s){for(auto& g:s.gs){auto r=mpz_fdiv_ui(x.get_mpz_t(),g.product);for(auto p:g.ps){unsigned t=r%p;unsigned d=t?p-t:0;if(d&1)d+=p;for(unsigned j=d/2;j<B;j+=p)a[j/64]&=~(U(1)<<(j%64));}}}
unsigned count(const Mask& a){unsigned n=0;for(auto w:a)n+=std::popcount(w);return n;}
struct Cal{std::array<double,L> ns{};double test=0;};
Cal calibrate(const std::vector<Z>& xs,const std::array<Stage,L>& st){Cal c;U rejected=0;double tn=0;for(auto x:xs){if(mpz_even_p(x.get_mpz_t()))++x;Mask a;a.fill(~U(0));for(int k=0;k<L;++k){auto t=Clock::now();filter(a,x,st[k]);c.ns[k]+=std::chrono::duration<double,std::nano>(Clock::now()-t).count();}a.fill(~U(0));for(int k=0;k<3;++k)filter(a,x,st[k]);unsigned done=0;for(unsigned i=0;i<a.size()&&done<12;++i){U w=a[i];while(w&&done<12){unsigned j=std::countr_zero(w);w&=w-1;Z y=x+2*(i*64+j);auto t=Clock::now();int v=mpz_probab_prime_p(y.get_mpz_t(),25);double ns=std::chrono::duration<double,std::nano>(Clock::now()-t).count();if(!v){tn+=ns;++rejected;}++done;}}}for(auto& t:c.ns)t/=xs.size();c.test=tn/std::max<U>(1,rejected);return c;}
struct S4{U tests=0,blocks=0;std::array<U,L> applied{};};
Z search4(const Z& n,const std::array<Stage,L>& st,const Cal& c,int policy,S4& stats){if(n<bounds.back())return ref(n);Z x=n+1;if(mpz_even_p(x.get_mpz_t()))++x;double logn=mpz_sizeinbase(x.get_mpz_t(),2)*std::log(2.);Z y;for(;;x+=2*B){++stats.blocks;Mask a;a.fill(~U(0));filter(a,x,st[0]);++stats.applied[0];double density=st[0].density;for(int k=1;k<L;++k){unsigned m=count(a);if(!m)break;if(policy>=0&&k>policy)break;if(policy==-1){double r=std::clamp(2./(logn*density),1e-9,1.-1e-9);double expected=-std::expm1(m*std::log1p(-r))/r;double cost=0,keep=1,best=0;for(int j=k;j<L;++j){cost+=c.ns[j];keep*=st[j].density;best=std::max(best,expected*(1-keep)*c.test-cost);}if(best<=0)break;}filter(a,x,st[k]);++stats.applied[k];density*=st[k].density;}for(unsigned i=0;i<a.size();++i){U w=a[i];while(w){unsigned j=std::countr_zero(w);w&=w-1;y=x+2*(i*64+j);++stats.tests;if(mpz_probab_prime_p(y.get_mpz_t(),25))return y;}}}}
std::vector<Z> inputs(unsigned bits,unsigned n,unsigned long seed){gmp_randclass rng(gmp_randinit_mt);rng.seed(seed);std::vector<Z> v;for(unsigned i=0;i<n;++i){Z x=rng.get_z_bits(bits-1);mpz_setbit(x.get_mpz_t(),bits-1);v.push_back(x);}return v;}
int main(){std::cout<<"GMP "<<gmp_version<<" block="<<B<<" reps=25\n";auto t0=Clock::now();auto st=stages();std::cout<<"init_ms="<<std::chrono::duration<double,std::milli>(Clock::now()-t0).count()<<"\n";std::array<int,7> policies{-2,0,1,2,3,4,-1};for(auto [bits,n]:std::vector<std::pair<unsigned,unsigned>>{{64,2000},{256,300},{1024,40}}){auto train=inputs(bits,32,12345+bits),v=inputs(bits,n,98765+bits);auto t=Clock::now();auto c=calibrate(train,st);std::cout<<"bits="<<bits<<" train="<<train.size()<<" test="<<n<<" calibration_ms="<<std::chrono::duration<double,std::milli>(Clock::now()-t).count()<<" composite_ns="<<c.test<<" stage_ns=";for(auto x:c.ns)std::cout<<x<<",";std::cout<<"\n";std::vector<Z> refs;for(auto& x:v)refs.push_back(ref(x));std::array<std::vector<double>,7> times;std::array<S4,7> counts{};std::array<unsigned,7> errors{};for(int run=0;run<3;++run){for(unsigned j=0;j<policies.size();++j){unsigned m=(j+run*3)%policies.size();auto p=policies[m];S4 s;auto start=Clock::now();for(unsigned i=0;i<n;++i){Z y=p==-2?ref(v[i]):search4(v[i],st,c,p,s);errors[m]+=y!=refs[i];}times[m].push_back(std::chrono::duration<double,std::milli>(Clock::now()-start).count());counts[m]=s;}}for(unsigned m=0;m<policies.size();++m){auto p=policies[m];auto a=times[m];std::sort(a.begin(),a.end());std::cout<<(p==-2?"GMP":p==-1?"adaptive":std::to_string(bounds[p]))<<" ms="<<a[1]<<" range="<<a[0]<<","<<a[2]<<" tests="<<counts[m].tests<<" blocks="<<counts[m].blocks<<" stages=";for(auto x:counts[m].applied)std::cout<<x<<",";std::cout<<" mismatches="<<errors[m]<<"\n";}std::cout<<std::flush;}}
