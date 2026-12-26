"""Exact finite checks of the lattice formulas. These are not proofs of the geometric results."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import csv
from pathlib import Path

def wedge(left, right):
    out = {}
    for a, x in left.items():
        for b, y in right.items():
            if set(a).intersection(b):
                continue
            s = (-1)**sum(i > j for i in a for j in b)
            ab = tuple(sorted(a + b))
            out[ab] = out.get(ab, F(0)) + s*x*y
    return {a:x for a,x in out.items() if x}

def linear(a, b, x, y):
    t = {i:x*a.get(i,0) + y*b.get(i,0) for i in set(a).union(b)}
    return {i:F(v) for i,v in t.items() if v}

def vector(i):
    return {(i,):F(1)}

def product_wedge(*args):
    out = {():F(1)}
    for a in args:
        out = wedge(out,a)
    return out

def contraction_check(m):
    # Rational u,v coordinates. A pair (one u,one v) together with the
    # residual basis wedge can have arisen from only one monomial.
    surviving, seen = set(),set()
    for a in combinations(range(2*m),m):
        hits = set()
        for i,j in product(range(m),range(m,2*m)):
            if i in a and j in a:
                hits.add((i,j,tuple(s for s in a if s not in (i,j))))
        if not hits:
            surviving.add(a)
        assert not seen.intersection(hits)
        seen.update(hits)
    assert surviving == {tuple(range(m)),tuple(range(m,2*m))}

def check(m,d):
    u = [vector(i) for i in range(m)]
    h = [vector(i+m) for i in range(m)]
    v = [linear(h[i],u[i],d,-1) for i in range(m)]
    A,B = product_wedge(*u),product_wedge(*v)
    s = (-1)**m
    assert len(B)==2**m and B[tuple(range(m))]==s
    # The gcd of the two-column minors equals the index in the saturation.
    g = gcd(*(int(x) for key,x in B.items() if key not in A))
    assert g==d
    w = linear(A,B,F(1,d),F(-s,d))
    assert all(x.denominator==1 for x in w.values())
    assert gcd(*(int(x) for x in w.values()))==1
    assert not wedge(A,A) and not wedge(B,B)
    def top(a,b):
        return wedge(a,b).get(tuple(range(2*m)),0)
    assert top(A,B)==d**m
    assert abs(top(w,A))==abs(top(w,B))==d**(m-1)
    assert top(w,w)==-(1+s)*d**(m-2)
    for a,b in product(range(-2*d,2*d+1),range(-2,3)):
        x,y = F(a,2*d),F(b,d)
        t = linear(A,B,x,y)
        assert (all(z.denominator==1 for z in t.values()) ==
                ((x+s*y).denominator==1 and (d*y).denominator==1))

if __name__ == '__main__':
    for m in range(3,9):
        contraction_check(m)
        for d in (1,2,3,4,5,6,9,11):
            check(m,d)
        print('m =',m,'mixed contractions, saturated index, primitive vector, pairings and test classes OK')
    folder = Path(__file__).parent
    def rows(name):
        with (folder/('classes-'+name+'.tsv')).open() as f:
            return list(csv.DictReader(f,delimiter='\t'))
    aq,ar,gh=rows('arxiv-queries'),rows('arxiv'),rows('github')
    assert len(set(e['id'] for e in ar)) == len(ar)
    assert sum(int(e['retrieved']) for e in aq)==sum(len(e['queries'].split(',')) for e in ar)
    print('arXiv attempts, parsed responses, distinct identifiers',len(aq),
        sum(e['reported']!='-' for e in aq),len(ar))
    print('GitHub queries and distinct visible URLs',
        len(set((e['query'],e['organization']) for e in gh)),
        len(set(e['visible_url'] for e in gh if e['visible_url'])))
