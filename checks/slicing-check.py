"""Recompute finite instances of the identities used in torus-stability.
Does not verify any analytic theorem or prove any Fukaya comparison.
"""
from fractions import Fraction as Q
from random import Random
from math import cos,sin,prod,pi
from itertools import product
rng=Random(14014949)

def degrees(m):
    hits=0
    for s in (Q(k,12) for k in range(1,12*m)):
        hs=[h for h in range(1,m) if abs(s-h)<1]
        assert hs
        for h in hs:
            assert 0<h<m and 0<m-h<m
        for i,j in product(range(-5,6),repeat=2):
            for u,v,degree,alpha in ((i,j+s,i-j,s),(i+s,j,m+i-j,m-s)):
                assert degree==u-v+alpha
                assert u-v<degree<u-v+m
                if 1<=s<=m-1 and u>v:
                    assert degree>1
                if abs(u-v)<min(s,m-s)-1:
                    assert degree>1
                if degree==1 and u==v:
                    assert s in (1,m-1)
                hits+=1
    return hits

def coarea(m):
    hits=0
    for deg in (0,m):
        for _ in range(250):
            N=rng.randrange(1,32)
            low,high=-9,9
            shifts=list(range(low,high+1))
            counts={j:rng.randrange(13) for j in shifts}
            # cohomology degree k=deg-j. A filtered sum of generic probe groups.
            terms=sorted((j for j in shifts for _ in range(counts[j])),reverse=True)
            dims={}
            for j in terms:
                k=deg-j
                assert dims.get(k+1,0)==0
                dims[k]=dims.get(k,0)+N
            # choose differential ranks freely, add cancelling generator pairs
            d={deg-j:rng.randrange(15) for j in shifts[1:]}
            total=0
            extra={}
            for j in reversed(shifts):
                k=deg-j
                b=N*counts[j]
                assert b==dims.get(k,0)
                c=b+d.get(k-1,0)+d.get(k,0)
                extra[j]=Q(c,N)-counts[j]-extra.get(j+1,0)
                assert extra[j]==Q(d.get(k,0),N)
                total+=c
                hits+=1
            assert total==N*sum(counts.values())+2*sum(d.values())
            assert extra[low]==0
    return hits

def jacobian(m):
    hits=0
    for _ in range(4096):
        angles=[rng.uniform(0,pi/2) for _ in range(m)]
        a=prod(map(cos,angles))
        b=prod(map(sin,angles))
        assert 0<=a+b<=cos(angles[0]-angles[1])+1e-14<=1+2e-14
        hits+=1
    return hits

def factors(m):
    hits=0
    for _ in range(300):
        C=[[rng.randint(-23,23) for _ in range(m)] for _ in range(m)]
        b=[Q(rng.randrange(-127,128),31) for _ in range(m)]
        shift,p,q=[[rng.randrange(-90,91) for _ in range(m)] for _ in range(3)]
        def flux(r,n):
            return sum(r[i]*sum(C[i][j]*n[j] for j in range(m)) for i in range(m))
        for eps in (-1,1):
            val=[eps*sum(b[i]*C[i][j] for i in range(m)) for j in range(m)]
            assert sum(val[j]*p[j] for j in range(m))==eps*flux(b,p)
            assert flux(b,[a+c for a,c in zip(p,q)])==flux(b,p)+flux(b,q)
            assert flux([a+c for a,c in zip(b,shift)],p)-flux(b,p)==flux(shift,p)
            hits+=1
    return hits

if __name__=="__main__":
    print("dim  shift-degree  adjacent-rank  projection  path-factors")
    for m in range(3,10):
        print("%3d %13d %14d %11d %13d"%(m,degrees(m),coarea(m),jacobian(m),factors(m)))
