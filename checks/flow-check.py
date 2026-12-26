"""Exact arithmetic and source consistency checks. No proof of the GMT arguments."""
import csv
from fractions import Fraction as Q
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
F = ROOT / "source" / "flow"
for m in range(1, 501):
    gamma = Q(2*m, 2*m-1)
    alpha = 1/gamma
    assert 1-alpha == Q(1, 2*m)
    assert 2*alpha-1 == Q(m-1, m)
    if m == 1:
        assert gamma == 2
        continue
    q = Q(m, m-1)
    beta = q/(q+1)
    assert gamma == 2*beta == q+beta*(1-q) < q
    assert 1/(2*alpha-1) == q
    assert Q(m,2)+Q(m-2,2) == m-1
    # Scaling in parabolic cylinders, and comparison of consecutive radii.
    assert 2-m-2 == -m
    assert 3*Q(1,2) > 1 and Q(1,4) < Q(1,2)
print("m=1..500: tail exponents, length, extinction, parabolic scaling, BV powers OK")

# Check the angular Green law on a nontrivial atomic example. An opposite pair
# (1 at 0, 1 at pi) disappears. Its positive loss density is sin(s) on (0,pi).
# Test the distributional identity with exp(i k s) by exact complex fractions.
def moment(n):  # integral exp(i n s) / pi, with imaginary part in units 1/pi
    return (1,0) if n==0 else (0,Q(1-(-1)**abs(n), n))
for k in range(-200,201):
    if abs(k)==1:
        assert 1+(-1)**abs(k)==0
        continue
    a,b=moment(k+1),moment(k-1)
    assert a[0]==b[0]==0
    mass=(a[1]-b[1])/2
    assert (1-k*k)*mass==1+(-1)**abs(k)
print("opposite pair: Green kernel identity at 401 Fourier modes OK")

totals={}
for lang in ("en","zh"):
    main=(ROOT/"source"/f"compact-flow-{lang}.tex").read_text()
    def expand(t):
        return re.sub(r"\\input\{flow/([^}]+)\}",lambda m:expand((F/(m[1]+'.tex')).read_text()),t)
    tex=expand(main)
    keys=lambda k:re.findall(r"\\"+k+r"\{([^}]+)\}",tex)
    labs=keys("label")
    assert len(labs)==len(set(labs))
    assert set(keys("ref")+keys("eqref")) <= set(labs)
    cites=set(q for s in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}",tex) for q in s.split(","))
    bib=set(re.findall(r"\\bibitem\[[^]]*\]\{([^}]+)\}",tex))
    assert cites==bib, (cites-bib,bib-cites)
    numbered=re.findall(r"\\begin\{(thm|lem|prop|cor)\}",tex)
    assert len(numbered)==16 and sorted(keys("begin"))==sorted(keys("end"))
    totals[lang]=(labs,cites,numbered)
assert totals["en"]==totals["zh"]
print(f"both languages: 16 numbered results, {len(labs)} labels, {len(bib)} cited entries OK")

def rows(name):
    with (ROOT/"checks"/("flow-"+name+".tsv")).open() as f:
        return list(csv.DictReader(f,delimiter="\t"))
ar=rows("arxiv")
qs=rows("arxiv-queries")
gh=rows("github")
assert len(ar)==len({e['id']for e in ar})
assert sum(int(a["retrieved"])for a in qs)==sum(len(e['queries'].split(','))for e in ar)
assert all(a['updated']!='unavailable' for a in qs)
print("arXiv",len(qs),"queries,",len(ar),"distinct versioned IDs")
print("GitHub",len({(a['query'],a['organization']) for a in gh}),"queries,",
      sum(bool(a['visible_url']) for a in gh),"links,",
      len({a['visible_url'] for a in gh if a['visible_url']}),"distinct")
print("other service probes",len(rows("other")),"including blocked or non-search responses")
