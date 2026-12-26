"""Arithmetic and source checks for the lift manuscript. No GMT proof is automated."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import re,csv

top=Path(__file__).resolve().parents[1]
def recover(loss):
    b=[0]
    for d in loss:
        b.append(d-b[-1])
    assert b[-1]==0
    return tuple(b[1:-1])

total=0
for b in product(range(4),repeat=7):
    n=tuple(x+y for x,y in zip((0,)+b,b+(0,)))
    assert recover(n)==b
    assert sum(((-1)**j)*w for j,w in enumerate(n))==0
    assert sum(n)==2*sum(b)
    first=tuple(w*Q((j+1)%4,4) for j,w in enumerate(b))
    part=tuple(x+y for x,y in zip((0,)+first,first+(0,)))
    rest=tuple(x-y for x,y in zip(n,part))
    assert recover(part)==first
    assert all(x>=0 and y>=0 and x+y==z for x,y,z in zip(recover(part),recover(rest),b))
    total+=1
print("Pair loss and rational intermediate weights, exact cases",total)
# The first variation square after embedding.
# q=(y-x)^perp/(2(t-s)), H tangent to the ambient X, E normal to X.
for a,b,c,d in product(range(-3,4),repeat=4):
    H=(a,0); E=(0,b); q=(c,d)
    bar=(a,b); W=(a+c,b+d); F=(0,-b)
    dot=lambda h,k:sum(x*y for x,y in zip(h,k))
    assert -dot(q,q)-dot(q,H)-dot(q,bar)-dot(H,H)==-dot(W,W)-dot(W,F)
    assert -4*dot(W,W)-4*dot(W,F)<=dot(E,E)
print("Embedded Gaussian square and error, exact cases",7**4)
source=top/'source'
parts="intro static compact time traces angles limits classical".split()
def read(lang):
    main=(source/f'lifted-flows-{lang}.tex').read_text()
    assert f'\\input{{lift/classical-{lang}}}' in (source/'lift'/f'limits-{lang}.tex').read_text()
    for name in parts:
        assert name=="classical" or f'\\input{{lift/{name}-{lang}}}' in main
    return '\n'.join((source/'lift'/f'{name}-{lang}.tex').read_text() for name in parts)
en,zh=map(read,('en','zh'))
for command in ['label','begin','end']:
    pattern=r'\\'+command+r'\{([^}]*)\}'
    assert re.findall(pattern,en)==re.findall(pattern,zh)
for doc in en,zh:
    labels=re.findall(r'\\label\{([^}]+)\}',doc)
    assert len(set(labels))==len(labels)
    assert set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}',doc))<=set(labels)
    assert doc.count(r'\begin{proof}')==doc.count(r'\end{proof}')
print("Matching labels, all environments and internal targets",len(labels))
for name in ("arxiv-queries","arxiv","github"):
    with (top/"checks"/f"lift-{name}.tsv").open() as f:
        table=list(csv.reader(f,delimiter="\t"))
    assert all(len(t)==len(table[0]) for t in table)
    print("Metadata table",name,len(table)-1)
