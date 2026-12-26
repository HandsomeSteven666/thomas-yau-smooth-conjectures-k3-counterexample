"""Finite consistency tests for two-plane-rigidity. Requires numpy.
No test here verifies the analytic or categorical hypotheses.
"""
from itertools import product
from math import pi, sin, cos, sqrt
from cmath import exp, phase
import numpy as np

def steps(m):
    # Exact sphere recursion in integral units of pi/11.
    n=11
    cases=product(range(1,n),repeat=m) if m<=4 else (
        tuple(int(z) for z in rng.integers(1,n,m)) for _ in range(150))
    count=0
    for a in cases:
        l=u=a[0]
        for c in a[1:]:
            l,u=max(0,l-c,c-u),n-max(0,l-(n-c),n-c-u)
        even=odd=m*n
        for flips in product((0,1),repeat=m):
            d=sum(n-angle if f else angle for angle,f in zip(a,flips))
            if sum(flips)%2: odd=min(odd,d)
            else: even=min(even,d)
        assert (l,u)==(max(0,n-odd),min(n,even))
        if n<=sum(a)<=(m-1)*n:
            for eps,d in ((1,odd),(-1,even)):
                periodic=eps*cos(pi*sum(a)/n)
                if d<n: assert periodic < -cos(pi*d/n)-1e-10
                if abs(periodic-1)<1e-12:
                    assert d>=n
                    if d==n: assert sum(a) in (n,(m-1)*n)
        count+=1
    return count

def decomposition(m):
    err=0
    for _ in range(300):
        d=rng.uniform(0.1,pi-0.1)
        gamma=rng.uniform(0.05,2,m)
        gamma*=d/gamma.sum()
        a,b=rng.uniform(0.1,10,2)
        p=-phase(a-b*exp(1j*d))
        s=np.r_[0,np.cumsum(gamma)]
        c=a*sin(p)/np.sin(p+s)
        z=c*np.exp(1j*(s+p))
        w=z[:-1]-z[1:]
        assert min(w.real)>0 and 0<p<pi-d
        err=max(err,max(abs(w.imag)),abs(c[-1]-b),abs(sum(abs(w))-abs(a-b*exp(1j*d))))
        h=(1,)+tuple(rng.integers(1,16,m-1))+(2,)
        lengths=(np.array(h[:-1])*np.sin(p+s[:-1]))/(np.array(h[1:])*np.sin(p+s[1:]))
        assert abs(-phase(1-2*np.prod(lengths)*exp(1j*d))-p)<1e-11
    assert err<1e-10
    return err

def metrics(m):
    err=0
    for z in range(280):
        a=rng.uniform(0.25,2.0,m) if z%4 else np.ones(m)
        a*=pi/a.sum()
        i,j=rng.choice(m,2,replace=False)
        ci,cj=np.cos(a[[i,j]])
        t=rng.uniform(-0.0003,0.0003)
        v=np.array([[ci,t],[0,cj]])
        d=np.linalg.svd(v,compute_uv=False)
        d[-1]*=np.sign(ci*cj)
        assert abs(sum(d)-sqrt((ci+cj)**2+t*t))<1e-12
        assert abs(np.arccos(d).sum()-a[i]-a[j])<5e3*t*t+1e-12
        u,w=rng.normal(size=(2,m))
        vals=[]
        for tt in (t,-t):
            det=np.linalg.det(np.eye(m)+tt*(np.outer(u,w)+np.outer(w,u)))
            direct=(1+tt*u@w)**2-tt*tt*(u@u)*(w@w)
            err=max(err,abs(direct-det))
            vals.append(sqrt(det))
        assert sum(vals)<=2-t*t*(u@u)*(w@w)*0.5+1e-12
    assert err<1e-10
    return err

def subobjects(r,t):
    # All graphs and every coordinate choice of image/intersection.
    totals=[0,0,0]
    for graph in product(range(1<<t),repeat=r):
        fast=slow=2
        for i in range(1,1<<r):
            req=0
            for k in range(r):
                if i>>k&1: req|=graph[k]
            def score(j):
                if i==(1<<r)-1 and j==(1<<t)-1:return 2
                delta=r*j.bit_count()-t*i.bit_count()
                return 0 if delta<0 else (1 if delta==0 else 2)
            fast=min(fast,score(req))
            for j in range(1<<t):
                if j&req==req: slow=min(slow,score(j))
        assert fast==slow
        if all(x==(1<<t)-1 for x in graph): assert fast==2
        totals[fast]+=1
    return totals

rng=np.random.default_rng(14014949)
for m in range(3,9):
    c=steps(m)
    decomposition(m)
    metrics(m)
    print(f'm={m}  {c} angle lists  300 decompositions  280 metric pairs: OK')
for r,t in product(range(1,4),repeat=2):
    print(f'r={r} t={t}  unstable, strictly semistable, stable:',subobjects(r,t))
