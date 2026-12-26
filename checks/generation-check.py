"""Finite tests for the two lattice identities. No analytic conclusion follows from the tests alone."""
from itertools import combinations
from pathlib import Path
from random import Random
from collections import defaultdict
from math import comb
import csv

def add(u,v):
    return tuple(x+y for x,y in zip(u,v))

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def transpose(M):
    return tuple(zip(*M))

def apply(M,x):
    return tuple(dot(row,x) for row in M)

def det(M):
    if not M:
        return 1
    return sum((-1)**j*b*det(tuple(r[:j]+r[j+1:] for r in M[1:])) for j,b in enumerate(M[0]))

def minor(M,I,J):
    return det(tuple(tuple(M[i][j] for j in J) for i in I))

def shuffle(I,J,i,j):
    if i in I or j not in J:
        return None
    return (tuple(sorted(I+(i,))),tuple(t for t in J if t!=j)),(-1)**(sum(t<i for t in I)+J.index(j))

def test_shuffle(m,q):
    indices=range(m)
    b=list(combinations(indices,q))
    hits=defaultdict(int)
    for i in indices:
        for j in indices:
            seen=set()
            for I in b:
                for J in b:
                    s=shuffle(I,J,i,j)
                    if s is None:
                        continue
                    (L,R),sign=s
                    assert (L,R) not in seen and abs(sign)==1
                    seen.add((L,R))
                    hits[I,J]+=1
            assert len(seen)==comb(m-1,q)*comb(m-1,q-1)
    assert len(hits)==len(b)**2 and set(hits.values())=={(m-q)*q}

def test_signs(m,q,rng):
    indices=range(m)
    mat=lambda l:tuple(tuple(rng.randint(-5,5) for _ in range(l)) for i in indices)
    for _ in range(10):
        D=mat(m)
        U=mat(q)
        X=tuple(apply(transpose(U),row) for row in D)
        b=list(combinations(indices,q))
        full=tuple(range(q))
        W={I:minor(X,I,full) for I in b}
        V={J:minor(U,J,full) for J in b}
        out=defaultdict(int)
        # Evaluate the mixed derivation on wedge(DU) tensor wedge(U).
        for I in b:
            for J in b:
                for i in indices:
                    for j in J:
                        s=shuffle(I,J,i,j)
                        if s:
                            h,sign=s
                            out[h]+=D[i][j]*W[I]*V[J]*sign
        assert not any(out.values())

def test_factor(m,rng):
    vec=lambda:tuple(rng.randint(-21,21) for i in range(m))
    for _ in range(300):
        B=tuple(vec() for _ in range(m))
        x=(vec(),vec())
        g,h=(vec(),vec()),(vec(),vec())
        def move(x,g):
            y,v=x
            n,p=g
            return add(y,apply(B,n)),add(v,apply(transpose(B),p))
        def order(x,g):
            y,v=x
            n,p=g
            return dot(v,n)+dot(y,p)+dot(p,apply(B,n))
        gh=(add(g[0],h[0]),add(g[1],h[1]))
        assert move(move(x,g),h)==move(x,gh)
        assert order(x,g)+order(move(x,g),h)==order(x,gh)
        assert order(x,h)+order(move(x,h),g)==order(x,gh)
        a,b=vec(),vec()
        r=[vec() for i in range(5)]
        s=[vec() for i in range(6)]
        assert min(dot(a,u)+dot(b,v) for u in r for v in s)==min(dot(a,u) for u in r)+min(dot(b,v) for v in s)

if __name__=='__main__':
    rng=Random(260632)
    for m in range(2,9):
        for q in range(1,m):
            test_shuffle(m,q)
            if m<=5:
                test_signs(m,q,rng)
        test_factor(m,rng)
        print(m,'all mixed basis supports and product fan factors OK'+(', wedge signs OK' if m<=5 else ''))
    def rows(name):
        with (Path(__file__).parent/f'generation-{name}.tsv').open() as f:
            return list(csv.DictReader(f,delimiter='\t'))
    q,a,g=rows('arxiv-queries'),rows('arxiv'),rows('github')
    assert len(set(e['id'] for e in a))==len(a)
    assert sum(int(e['retrieved']) for e in q)==sum(len(e['queries'].split(',')) for e in a)
    print('arXiv attempts, parsed responses, distinct identifiers',len(q),sum(e['reported']!='-' for e in q),len(a))
    print('GitHub queries, distinct visible URLs',len(set((e['query'],e['organization']) for e in g)),len(set(e['visible_url'] for e in g if e['visible_url'])))
