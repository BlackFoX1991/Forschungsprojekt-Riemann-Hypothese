"""PIM phase 5: exact finite-sieve gap frequencies and held-out gap log loss.
Requires numpy. Run: python pim_phase5.py
"""
import numpy as np
from fractions import Fraction
from itertools import combinations
from time import perf_counter

N=10_000_000
TRAIN=1_000_000
TEST=5_000_000
BOUNDS=(2,3,5,7,11,19,47,97,251,997,3162)

def sieve(n):
    a=np.ones(n+1,dtype=bool); a[:2]=False
    for p in range(2,int(n**.5)+1):
        if a[p]: a[p*p::p]=False
    return np.flatnonzero(a)

def exact_gap(q,g,primes):
    ps=primes[primes<=q].tolist()
    # For q>=2 and even g, endpoints enforce odd n: odd offsets cannot survive.
    interior=list(range(2,g,2)) if q>=2 and g%2==0 else list(range(1,g))
    total=Fraction(0)
    for k in range(len(interior)+1):
        for J in combinations(interior,k):
            H=(0,g)+J
            v=Fraction(1)
            for p in ps:
                v*=Fraction(p-len({h%p for h in H}),p)
                if not v: break
            total+=(-1)**k*v
    density=np.prod([1-1/p for p in ps])
    return total,float(total)/density

def cycle(q,primes):
    ps=primes[primes<=q].tolist()
    P=int(np.prod(ps,dtype=np.int64)); a=np.ones(P,dtype=bool)
    for p in ps:a[::p]=False
    r=np.flatnonzero(a); gaps=np.diff(r,append=r[0]+P)
    return P,len(r),np.bincount(gaps)

def thinned_cycle_distribution(q, primes, xmax, gmax=160):
    ps=primes[primes<=q].tolist()
    P=int(np.prod(ps,dtype=np.int64))
    a=np.ones(P,dtype=bool)
    for p in ps: a[::p]=False
    starts=np.flatnonzero(a)
    ext=np.resize(a,P+gmax+1)
    cum=np.cumsum(ext,dtype=np.int32)
    base=cum[starts]
    r=1/((len(starts)/P)*np.log(xmax))
    out=np.zeros(gmax//2)
    for i,g in enumerate(range(2,gmax+1,2)):
        mask=ext[starts+g]
        k=cum[starts+g-1]-base
        out[i]=r*np.mean(mask*np.power(1-r,k))
    return np.r_[out,max(0,1-out.sum())]

def loss(rank, r):
    r=np.minimum(r,1-1e-14)
    return -np.log(r)-(rank-1)*np.log1p(-r)

def main():
    t=perf_counter(); primes=sieve(N)
    print('N',N,'prime_count',len(primes))
    p=primes[:-1]; nxt=primes[1:]; valid=p>=TRAIN
    p=p[valid]; nxt=nxt[valid]; gaps=nxt-p
    tr=p<TEST; te=~tr; lx=np.log(p)
    print('train',tr.sum(),'test',te.sum(),'test_mean_gap',gaps[te].mean())
    P,count,counts=cycle(19,primes)
    print('Exact q=19 cycle P',P,'survivors',count)
    for g in (2,4,6,8,10,12,14,16,18,20):
        f,cond=exact_gap(19,g,primes)
        n=f*P; assert n==int(counts[g])
        print('gap',g,'exact_count',n,'cond_pct',100*cond)
    print('q,density,train_rank,test_rank,alpha,raw_test_loss,cal_test_loss,hit_first_pct,cal_pred_rank_mean')
    a=np.ones(N+1,dtype=bool); a[0]=False
    prev=1; results=[]
    for q in BOUNDS:
        for s in primes[(primes>prev)&(primes<=q)]: a[::s]=False
        prev=q
        density=float(np.prod(1-1/primes[primes<=q]))
        cum=np.cumsum(a,dtype=np.int32)
        rank=cum[nxt]-cum[p]; assert (rank>=1).all()
        r=1/(density*lx)
        # Fit scalar alpha on training only by solving monotone score equation.
        r0=r[tr]; k=rank[tr]-1
        lo=1e-8; hi=min(5.,(1-1e-12)/r0.max())
        for _ in range(60):
            mid=(lo+hi)/2
            score=-len(k)/mid+np.sum(k*r0/(1-mid*r0))
            if score>0:hi=mid
            else:lo=mid
        alpha=(lo+hi)/2
        raw=loss(rank[te],r[te]).mean(); cal=loss(rank[te],alpha*r[te]).mean()
        hit=(rank[te]==1).mean()*100
        # Probability integral survival check: expected candidate rank under model
        predicted_rank=np.mean(1/(alpha*r[te]))
        print(f'{q},{density:.9f},{rank[tr].mean():.6f},{rank[te].mean():.6f},{alpha:.8f},{raw:.9f},{cal:.9f},{hit:.6f},{predicted_rank:.6f}')
        results.append((q,cal,hit))
    print('Marginal gap distribution: midpoint density only, no fitted parameters')
    obs=np.array([(gaps[te]==g).mean() for g in range(2,161,2)])
    obs=np.r_[obs,1-obs.sum()]
    print('q,total_variation,g2_pct,g4_pct,g6_pct,g12_pct,g30_pct')
    print('observed',*(f'{100*obs[i]:.6f}' for i in [0,1,2,5,14]))
    for q in (2,3,5,7,11,13,17,19):
        pred=thinned_cycle_distribution(q,primes,7_500_000)
        print(q,f'{0.5*np.abs(pred-obs).sum():.8f}',*(f'{100*pred[i]:.6f}' for i in [0,1,2,5,14]))
    print('elapsed_seconds',perf_counter()-t)

if __name__=='__main__':main()
