"""Auxiliary exact arithmetic for the two examples. No Floer or PDE proof."""
from fractions import Fraction as F
from pathlib import Path
import csv
import re


def sample_parameters():
    for j in range(1, 13):
        a = F(1, 2**j)
        b = 2*a
        for h in (2, 3, 9, 101):
            r = a+(b-a)/h
            # A strictly intermediate cutoff bound is available on compact support.
            C = (1/(4*r)+1/(4*a))/2
            yield a, b, r, C


def form_check():
    for a, b, r, C in sample_parameters():
        assert 0 < a < r < b and C*2*r > F(1,2)
        assert 1 + 1/C**2 > 1 + 16*a**2
        for j in range(-10, 11):
            s = F(j,10)*C
            horizontal = C**2/(1+C**2)
            vertical = s/(1+C**2)
            assert horizontal**2+vertical**2 <= C**2/(1+C**2)
            # Uniform lower bound for the trace test, with D substituting exp(-2B).
            for D in (F(1), F(1,3), F(1,999)):
                k = min(D/2, 1/(2*C**2+1))
                assert D-k >= 0 and D*s*s+1-k >= 0
                # Determinant of diag(D,1) after the shear, minus k times I.
                assert (D-k)*(D*s*s+1-k) - D**2*s*s >= 0
        # Cut ray on the sheared cylinder and agreement of the two circle values.
        assert (F(1,2)+a/(4*a))-(-a/(4*a)) == 1
        for eps in (a/100, a/10, a):
            h = a+eps
            slope = 4*h
            assert -h+slope*F(1,2) == h
            assert F(1,2)**2+(2*h)**2 == (1+16*h*h)/4
    print("48 parameter choices, 1,008 form values and 3,024 Hessian matrices verified")


def sampling_identity():
    # Sample gamma_0 at t=0, pi/4, pi/2, ..., 2pi. The polygon has
    # rational coordinates after replacing sqrt(2)/2 by 7/10.
    x = F(7,10)
    R = [(0,0), (x,1), (1,0), (x,-1), (0,0)]
    L = [(-u, v) for u,v in R]
    def winding(vertices, abscissa):
        result = 0
        for (u,v),(s,t) in zip(vertices,vertices[1:]):
            if min(t,v) <= 0 < max(t,v):
                if u - F(v,t-v)*(s-u) > abscissa:
                    result += 1 if v<t else -1
        return result
    assert [(winding(V,F(-1,2)),winding(V,F(1,2))) for V in (L,R)] == [(1,0),(0,-1)]
    print("polygonal winding vectors (1, 0), (0, -1) verified")


def records_check():
    root=Path(__file__).resolve().parent
    load=lambda tag:list(csv.DictReader((root/f"liouville-{tag}.tsv").open(encoding='utf8'),delimiter='\t'))
    queries,results,gh=map(load,["arxiv-queries","arxiv","github"])
    for row in queries:
        assert int(row['retrieved']) == sum(row['key'] in paper['queries'].split(',') for paper in results)
    assert all(re.fullmatch(r"(?:[0-9]{4}\.[0-9]{4,5}|[a-z.-]+/[0-9]{7})v[0-9]+", r["id"]) for r in results)
    assert all(r['visible_url'].startswith('https://github.com/') for r in gh if r['visible_url'])
    print(len(queries),"arXiv queries,",len(results),"distinct IDs with version,",len(set((r['query'],r['organization']) for r in gh)),"GitHub searches")


if __name__ == "__main__":
    form_check()
    sampling_identity()
    records_check()
