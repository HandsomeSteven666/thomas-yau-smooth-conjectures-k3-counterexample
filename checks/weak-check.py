"""Check the explicit families with exact integer and rational arithmetic."""
import csv
import math
from fractions import Fraction as Q
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
def mul(p,q):
    ans=[0]*(len(p)+len(q)-1)
    for j,a in enumerate(p):
        for k,b in enumerate(q):
            ans[j+k]+=a*b
    return ans
def verify(D,k):
    a,b,c = D*D-1,2*D,D*D+1
    assert c*c==a*a+b*b and a>0 and 4*(2*k+3)<3*D
    # 2*atan(1/D) < 2/D, so (2k+3)*theta < 3/2 < pi/2.
    p=[1,-1]
    for _ in range(k+1):p=mul(p,[c,-2*a,c])
    assert len(p)==2*k+4 and sum(p)==0
    z=[]
    u,v=1,0
    for j,s in enumerate(p):
        assert s*(-1)**j>0
        assert math.gcd(u,v)==1 and u%2==1 and v%2==0
        z.append((u,v))
        u,v=a*u-b*v,b*u+a*v
    moments=[]
    for r in range(k+2):
        h=tuple(sum(Q(s*j**r*z[j][comp],c**j) for j,s in enumerate(p)) for comp in range(2))
        assert (h==(0,0))==(r<=k)
        moments.append(h)
    return p
print("D=10, k=1, signed multiplicities",verify(10,1))
for k in range(1,25):
    for D in range(100,140,2):
        verify(D,k)
print("480 further examples: parity, primitivity, exact moments 0..k vanish, k+1 does not")
assert all((2*u)%3 for u in (1,2))
print("triple overlap: no integer shift for oriented, unoriented or doubled phase")

# Kernel of contraction in the exterior algebra. Monomial support is enough
# after imposing vanishing of the contractions by each independent coordinate pair.
from itertools import combinations
for m in range(2,11):
    bad=[(0,2),(0,3),(1,2),(1,3)]+[(2*i,2*i+1)for i in range(2,m)]
    words={t for t in combinations(range(2*m),m) if not any(i in t and j in t for i,j in bad)}
    tails={t[2:] for t in words}
    assert all({(0,1)+tail,(2,3)+tail}<=words for tail in tails)
    assert len(words)==2*len(tails)==2**(m-1)
print("flat products m=2..10: the final paired contraction leaves 2^(m-2) independent columns")

def read(tag):
    with (ROOT/"checks"/f"weak-{tag}.tsv").open() as f:
        return list(csv.DictReader(f,delimiter="\t"))
ar,qs,gh=read("arxiv"),read("arxiv-queries"),read("github")
assert sum(len(x["queries"].split(",")) for x in ar)==sum(int(x["retrieved"]) for x in qs)
print("arXiv",len(qs),"queries,",len(ar),"versioned IDs")
print("GitHub",len({(a['query'],a['organization']) for a in gh}),"queries,",len({a["visible_url"] for a in gh if a['visible_url']}),"distinct links")
totals={}
for lang in ("zh","en"):
    tex=(ROOT/"source"/f"weak-grading-{lang}.tex").read_text()
    def expand(t):
        return re.sub(r"\\input\{weak/([^}]+)\}",lambda m:expand((ROOT/"source"/"weak"/(m[1]+".tex")).read_text()),t)
    tex=expand(tex)
    keys=lambda k:re.findall(r"\\"+k+r"\{([^}]+)\}",tex)
    labels=keys("label")
    assert len(labels)==len(set(labels))
    assert set(keys("ref")+keys("eqref"))<=set(labels)
    bib=set(re.findall(r"\\bibitem\[[^]]*\]\{([^}]+)\}",tex))
    assert bib=={item for a in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}",tex) for item in a.split(",")}
    totals[lang]=labels,bib,keys("begin")
assert totals["zh"]==totals["en"]
print("source consistency OK")
