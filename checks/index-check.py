"""Finite arithmetic checks of the multiplier and Heisenberg extension; no analytic proof is delegated to this program."""
from itertools import product
from random import Random
from pathlib import Path
import csv

def dot(a, b):
    return sum(x*y for x, y in zip(a,b))

def add(a, b, d=0):
    return tuple((x+y)%d if d else x+y for x,y in zip(a,b))

def mul(s,a):
    return tuple(s*x for x in a)

def pairing(a,b):
    # coefficient list of a^t D b for a matrix of independent variables
    return tuple(x*y for x in a for y in b)

def group(x,y,d):
    # normal form U_a S_n c^b
    a,n,b=x
    p,r,s=y
    return add(a,p,d),add(n,r,d),(b+s+dot(n,p))%d

def action(x,v,d):
    # phase exponent and basis index
    a,n,b=x
    v2=add(v,mul(-1,n),d)
    return (b+dot(a,v2))%d,v2

def check(m,d,rs):
    rnd=lambda:tuple(rs.randrange(-3*d,3*d) for j in range(m))
    H=lambda:(rnd(),rnd(),rs.randrange(0,d))
    for _ in range(180):
        x,y,z=H(),H(),H()
        assert group(group(x,y,d),z,d)==group(x,group(y,z,d),d)
        v=rnd()
        i,u=action(y,v,d)
        j,w=action(x,u,d)
        assert action(group(x,y,d),v,d)==((i+j)%d,w)
        n,p,h=rnd(),rnd(),rnd()
        # group cocycle; compare coefficients after clearing the common 1/d
        assert add(pairing(n,p),pairing(add(n,p),h))==add(pairing(n,add(p,h)),pairing(p,h))
        for delta in (-1,1):
            # new multiplier after coordinate d-th root and monomial lift
            fact=add(mul(delta,pairing(n,p)),pairing(mul(-delta,n),p))
            assert not any(fact)
            # L_n U_a / U_a L_n from w^(-delta n), then restrict to dZ^m
            a=rnd()
            assert dot(mul(-delta,n),a)%d==(-delta*dot(n,a))%d
            assert dot(mul(-delta*d,n),a)%d==0
    if d**m<=500:
        V=list(product(range(d),repeat=m))
        for v in V:
            assert len({add(v,mul(-1,n),d) for n in V})==d**m

if __name__ == '__main__':
    rs=Random(60427)
    for m in (3,4,5,6):
        for d in (2,3,4,5,6,7):
            check(m,d,rs)
        print('dimension',m,'symbolic multiplier, descent exponents, Heisenberg multiplication and representation OK')
    p=Path(__file__).parent
    def rows(name):
        with (p/('index-'+name+'.tsv')).open() as f:
            return list(csv.DictReader(f,delimiter='\t'))
    q,a,g=rows('arxiv-queries'),rows('arxiv'),rows('github')
    assert len(set(e['id'] for e in a))==len(a)
    assert sum(int(e['retrieved']) for e in q)==sum(len(e['queries'].split(',')) for e in a)
    print('arXiv attempts, parsed responses, distinct identifiers',len(q),sum(e['reported']!='-' for e in q),len(a))
    print('GitHub queries, distinct visible URLs',len(set((e['query'],e['organization']) for e in g)),len(set(e['visible_url'] for e in g if e['visible_url'])))
