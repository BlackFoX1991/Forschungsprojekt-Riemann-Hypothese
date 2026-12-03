# PIM experiment: Python 3; pip install numpy scipy mpmath
# Deterministic comparison, no prime labels used for the uncalibrated models.
import numpy as np, mpmath as mp, math, time
t0=time.time()
zeros=np.array([float(mp.im(mp.zetazero(k))) for k in range(1,51)])
print(time.time()-t0,zeros[-1])
from scipy.special import expit, logit
from scipy.optimize import minimize
zeros=np.r_[zeros,[float(mp.im(mp.zetazero(k))) for k in range(51,101)]]
N=10_000_000; q=97
prime=np.ones(N+1,dtype=bool); prime[:2]=False
for p in range(2,math.isqrt(N)+1):
    if prime[p]: prime[p*p::p]=False
small=np.flatnonzero(prime[:q+1]); density=np.prod(1-1/small)
survive=np.ones(N+1,dtype=bool); survive[0]=False
for p in small: survive[::p]=False
n=np.flatnonzero(survive & (np.arange(N+1)>=1_000_000)); y=prime[n]; x=n.astype(float); u=np.log(x)
field=np.zeros(len(x))
for t in zeros: field+=np.cos(t*u)
z=-2*field/np.sqrt(x)
base=1/(density*u); mod=base*(1+z)
train=n<5_000_000
def fit(features):
    X=np.column_stack(features); A=X[train]; off=logit(base[train]); Y=y[train]
    def f(b):
        t=off+A@b
        return np.mean(np.logaddexp(0,t)-Y*t), A.T@(expit(t)-Y)/len(Y)
    fit=minimize(f,np.zeros(X.shape[1]),jac=True,method='BFGS',options={'gtol':1e-10})
    return expit(logit(base)+X@fit.x),fit.x,fit.success
cal0,b0,s0=fit([np.ones(len(x))]); cal1,b1,s1=fit([np.ones(len(x)),z*100])
print('zero height',zeros[-1],'density',density,'calibration',b0,b1,s0,s1,'feature min max',z.min(),z.max())
for lo,hi in [(1_000_000,5_000_000),(5_000_000,10_000_001)]:
    ii=np.flatnonzero(y & (n>=lo) & (n<hi)); a,b=ii[0],ii[-1]; sl=slice(a+1,b+1); yy=y[sl]
    count=len(ii)-1; gaps=np.diff(n[ii]); actual_next=n[ii[1:]]; first=n[ii[:-1]+1]; print('range',lo,hi,'gaps',count,'candidate count',len(yy),'first hit',np.mean(first==actual_next),'mean gap',gaps.mean(),'maxgap',gaps.max())
    for name,pp in [('baseline',base),('zeta',mod),('calibrated baseline',cal0),('calibrated zeta',cal1)]:
        r=pp[sl]; losses=-np.where(yy,np.log(r),np.log1p(-r)); cum=np.r_[0,np.cumsum(losses)]; ends=ii[1:]-a; starts=ii[:-1]-a; gaploss=cum[ends]-cum[starts]
        print(name,'candidate logloss',losses.mean(),'gap logloss',gaploss.mean(),'brier',np.mean((r-yy)**2),'mean_prob',r.mean())
    r=base[sl]; t=mod[sl]; d=-np.where(yy,np.log(t/r),np.log((1-t)/(1-r))); cum=np.r_[0,np.cumsum(d)]; dif=cum[ends]-cum[starts]; print('paired diff zeta-base per gap',dif.mean())
    blocks=(n[ii[:-1]]-lo)//100_000
    bm=np.array([dif[blocks==k].mean() for k in np.unique(blocks)])
    print('block means min max',bm.min(),bm.max(),'positive blocks',np.count_nonzero(bm>0),'blocks',len(bm))
print('prime count',prime.sum())
print('probabilities test',[(name,float(pp[~train].min()),float(pp[~train].max())) for name,pp in [('baseline',base),('zeta',mod),('calibrated baseline',cal0),('calibrated zeta',cal1)]])
print('relative improvement', (1.3156752528267568-1.3156515358598853)/1.3156752528267568*100)
print('local resolution', 2*np.pi*5e6/zeros[-1],2*np.pi*1e7/zeros[-1],2*np.pi*7.5e6/16)
print('first candidate examples')
ii=np.flatnonzero(y & (n>=5_000_000)); a=ii[:-1]; j=np.argmax(np.diff(n[ii])); print(n[a[j]], n[a[j]+1],n[ii[j+1]],n[ii[j+1]]-n[a[j]],mod[a[j]+1],base[a[j]+1])
