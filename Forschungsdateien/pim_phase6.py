#!/usr/bin/env python3
"""Conditional random-phase sieve and held-out log scores. Requires NumPy."""
import numpy as np
from math import prod
from time import perf_counter
LIMIT=30_000_500
RANGES=((10_000_000,20_000_000),(20_000_000,30_000_000))
BASE=(2,3,5,7)
HIDDEN=((11,), (11,13))
def density(ps): return prod(1-1/p for p in ps)
def sieve(limit):
    prime=np.ones(limit+1,dtype=bool); prime[:2]=False
    for p in range(2,int(limit**.5)+1):
        if prime[p]: prime[p*p::p]=False
    return np.flatnonzero(prime)
def histograms(maxgap, hidden):
    """Exact counts of eligible hidden phases by number of prior survivors."""
    P=prod(BASE)
    phases=np.array(np.meshgrid(*(np.arange(1,p) for p in hidden),indexing='ij')).reshape(len(hidden),-1).T
    out={}
    for n in range(P):
        if any(n%p==0 for p in BASE): continue
        seen=np.zeros(len(phases),dtype=int)
        for g in range(2,maxgap+1,2):
            if any((n+g)%p==0 for p in BASE): continue
            ok=np.ones(len(phases),dtype=bool)
            for i,p in enumerate(hidden): ok &= (phases[:,i]+g)%p!=0
            out[n,g]=np.bincount(seen[ok],minlength=1)
            seen+=ok
    return out,len(phases)
def known_scores(n,g,ps):
    r=1/(density(ps)*np.log(n)); k=np.zeros(len(n),dtype=int)
    for h in range(2,int(g.max()),2):
        inds=np.flatnonzero(g>h)
        ok=np.ones(len(inds),dtype=bool)
        for p in ps[1:]: ok &= (n[inds]+h)%p!=0
        k[inds]+=ok
    return -np.log(r)-k*np.log1p(-r)
def hidden_scores(n,g,hidden,table,denom):
    r=1/(density(BASE+hidden)*np.log(n)); width=int(g.max())+1
    key=(n%prod(BASE))*width+g
    order=np.argsort(key,kind='stable'); sk=key[order]
    cuts=np.r_[0, np.flatnonzero(np.diff(sk))+1,len(n)]
    out=np.empty(len(n))
    for l,u in zip(cuts[:-1],cuts[1:]):
        inds=order[l:u]; a,h=divmod(int(sk[l]),width)
        hist=table[a,h]
        prob=r[inds]*np.polynomial.polynomial.polyval(1-r[inds],hist)/denom
        if np.any(prob<=0): raise ValueError('zero probability for observed event')
        out[inds]=-np.log(prob)
    return out
def first_hit(n,g,ps):
    # True iff none of the earlier offsets survives the known sieve.
    first=np.ones(len(n),dtype=bool)
    for h in range(2,int(g.max()),2):
        inds=np.flatnonzero((g>h)&first)
        ok=np.ones(len(inds),dtype=bool)
        for p in ps[1:]: ok &= (n[inds]+h)%p!=0
        first[inds[ok]]=False
    return first

def main():
    t=perf_counter(); p=sieve(LIMIT); n=p[:-1]; g=np.diff(p)
    mask=(n>=RANGES[0][0])&(n<RANGES[-1][1]); n,g=n[mask],g[mask]
    assert np.all(g%2==0)
    print('NumPy',np.__version__,'limit',LIMIT,'observations',len(n),'max gap',g.max(),flush=True)
    scores={'known 7':known_scores(n,g,BASE)}
    for hidden in HIDDEN:
        table,denom=histograms(int(g.max()),hidden)
        scores['hidden '+','.join(map(str,hidden))]=hidden_scores(n,g,hidden,table,denom)
        scores['known '+str(hidden[-1])]=known_scores(n,g,BASE+hidden)
    hit7=first_hit(n,g,BASE); hit13=first_hit(n,g,BASE+HIDDEN[-1])
    alpha=prod((p-2)/(p-1) for p in HIDDEN[-1])
    rmin=1/(density(BASE+HIDDEN[-1])*np.log(n.max()))
    print(f'alpha={alpha:.9f} threshold={(1-alpha)/alpha:.9f} min_thinning={rmin:.9f}',flush=True)
    assert rmin >= (1-alpha)/alpha
    for a,b in RANGES:
        sel=(n>=a)&(n<b); ref=scores['known 7']; print(f'Range {a}..{b}: {sel.sum()} gaps',flush=True)
        for name,score in scores.items():
            delta=score-ref
            blocks=np.array([delta[(n>=j)&(n<j+1_000_000)].mean() for j in range(a,b,1_000_000)])
            print(f'{name:16s} logloss={score[sel].mean():.9f} delta={delta[sel].mean():+.9f} better_blocks={(blocks<0).sum()}/{len(blocks)} block_range=[{blocks.min():+.9f},{blocks.max():+.9f}]',flush=True)
        print(f'First candidate accuracy: known7 and hidden11,13 {hit7[sel].mean():.9f}; known13 {hit13[sel].mean():.9f}',flush=True)
        d=scores['hidden 11,13']-scores['known 13']
        print(f'hidden-vs-known13 delta {d[sel].mean():+.9f}',flush=True)
    print('Elapsed seconds',perf_counter()-t)
if __name__=='__main__': main()
