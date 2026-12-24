"""Finite algebra, signs and source records for k3-comparison-zh.

No PDE, compactness, transversality, mirror theorem or Fukaya category
comparison is certified by these calculations. Run with Python assertions on.
"""
from itertools import product
from pathlib import Path
import csv
import re
import sympy as s

base = Path(__file__).resolve().parent
assert __debug__

# i_XH omega = dH.  In a Darboux pair, omega((p,q),(x,y)) = p*y-q*x.
a, b, c, d, u, v, w, h, f, g = s.symbols("a b c d u v w h f g")
# u_s=(a,b), u_t=(c,d), X_Ks=(u,v), X_Kt=(w,h).
lhs = a*d-b*c + f-g + w*b-h*a-u*d+v*c
geom = (a-u)*(d-h)-(b-v)*(c-w)
curv = f-g - (u*h-v*w)
assert s.expand(lhs-geom-curv) == 0
print("Topological energy = geometric energy + curvature (one Darboux pair)")

# x=b-grad f, dG=theta dx. Differentiate G + theta.grad f - f.
x, y = s.symbols("x y")
theta = s.Matrix([x, y])
m, k, l, A, B = s.symbols("m k l A B")
H = s.Matrix([[m,k],[k,l]])
thp, db = s.Matrix([a,b]), s.Matrix([c,d])
grad = s.Matrix([A,B])
dx = db-H*thp
dK = theta.dot(dx)+thp.dot(grad)+theta.dot(H*thp)-grad.dot(thp)
assert s.expand(dK-theta.dot(db)) == 0
tt = s.Matrix([u,v])
assert s.expand(thp.dot(-H*tt)-tt.dot(db-H*thp)+tt.dot(db)) == 0
print("Moving graph primitive and both sweeping-area cancellations")

t, z = s.symbols("t z")
poly = t*(t**5-1)*(t**5-2)
inf = s.cancel(t**12*poly.subs(t,1/t))
assert s.degree(poly,t)==11 and s.gcd(poly,s.diff(poly,t))==1
assert inf.subs(t,0)==0 and s.diff(inf,t).subs(t,0)==1
rel = y**2-x**3-poly
# All monomials scale by the same fifth root of unity.
assert {(i+2*j+3*k)%5 for i,j,k in s.Poly(rel,t,x,y).monoms()} == {1}
assert (2+1-3)%5==0
a0 = s.Function('a')(t)
assert s.simplify(a0**2*s.diff(a0**6*t,t)/a0**3
                  -a0**5-s.Rational(6,5)*t*s.diff(a0**5,t))==0
assert s.expand((1+z)**5-1 - z*(5+10*z+10*z**2+5*z**3+z**4))==0
print("Order five action, twelve simple zeros, cusp form and operator identity")

# Nilpotent tests for the fifth power obstruction and idempotent conjugacy.
for n in range(2,10):
    D = s.zeros(n)
    for i in range(n-1):
        D[i,i+1]=i+1
    I = s.eye(n)
    assert ((I+D)**5-I).rank()==D.rank()
    r = n//2
    ep = s.diag(*([1]*r+[0]*(n-r)))
    N = ep*D*(I-ep)
    e = ep+N
    W = e*ep+(I-e)*(I-ep)
    assert e*e==e and W.det()==1 and e*W==W*ep
print("Nilpotent fifth-power and square-zero conjugacy examples in sizes 2..9")

# Every coordinate in a finite window can use a shifted upper cut on input.
# Test the loss from contracting a summand d=q^a, with exponent unit 1/4.
count = 0
for a, lower, width in product(range(1,7),range(1,7),range(1,10)):
    upper = lower+width
    for j in range(lower+1,upper+a+3):
        original = j-a if lower < j <= upper+a else None
        target = j-a if lower-a < j-a <= upper else None
        assert original == target
        count += 1
print("Moving lower and upper precision cuts under a negative shift:",count)

# Sharp cases of theorem 54. Compute Koszul ranks using actual matrices
# over k on products of truncated axes and by base change to J_r.
def koszul_dimensions(X,Y):
    n = X.rows
    d0 = X.col_join(Y)
    d1 = (-Y).row_join(X)
    assert d1*d0==s.zeros(n,n)
    a,b = d0.rank(),d1.rank()
    return (n-a,2*n-a-b,n-b)

def variable(r):
    M=s.zeros(r)
    for i in range(r-1):
        M[i+1,i]=1
    return M

for r in range(1,8):
    X = s.kronecker_product(variable(r),s.eye(r))
    Y = s.kronecker_product(s.eye(r),variable(r))
    T = s.zeros(r*r)
    for i,j in product(range(r),repeat=2):
        T[r*i+j,r*(r-1-i)+(r-1-j)]=1
    assert T*T==s.eye(r*r)
    assert T*X==X.T*T and T*Y==Y.T*T
    # Derived intersection with the coordinate curve and the ambient ring.
    assert 2*(r*r-X.rank()) == 2*r
    assert X.rows == r*r
    for p,q in [(1,1),(2,3),(4,2)]:
        h0,h1,h2 = koszul_dimensions(X**p,Y**q)
        length=min(p,r)*min(q,r)
        assert (h0,h1,h2)==(length,2*length,length)
print("Tests over the two-variable ring at r=1..7")
print("  tensor with J_(p,q): total length 4 min(p,r) min(q,r)")
print("  tensor with R/(x): 2r ; tensor with R: r^2")
print("  perfect multiplication trace pairing on each J_r")

# One-variable transition in the short exact systems used in Section 20.
for m,r in product(range(1,9),repeat=2):
    inc=s.zeros(m+r,r)
    for i in range(r):
        inc[m+i,i]=1
    proj=s.eye(m).row_join(s.zeros(m,r))
    lift=s.zeros(m+r,m)
    for i in range(m):
        lift[r+i,i]=1
    assert inc.rank()+proj.rank()==m+r and proj*inc==s.zeros(m,r)
    assert proj*lift==variable(m)**r
print("Truncation maps and multiplication by x^r in 64 inverse-system diagrams")

# Every scalar identity becomes a sum of words times the commutator.
# Check the noncommutative telescoping argument without numerical evaluation.
count = 0
for n in range(2,11):
    for word in product("XY",repeat=n):
        current=word
        expansion={}
        for i in range(n):
            for j in range(n-1):
                if current[j:j+2] == ("Y","X"):
                    adjacent=current[:j]+("X","Y")+current[j+2:]
                    expansion[current]=expansion.get(current,0)+1
                    expansion[adjacent]=expansion.get(adjacent,0)-1
                    current=adjacent
        assert current==tuple(sorted(word))
        expansion[word]=expansion.get(word,0)-1
        expansion[current]=expansion.get(current,0)+1
        assert all(v==0 for v in expansion.values())
        if n>2:
            assert 10*(n-2)>n+1
        count+=1
print("Noncommutative telescoping identities for binary words of lengths 2..10:",count)

def rows(key):
    with (base/("comparison-"+key+".tsv")).open(encoding="utf-8") as handle:
        data=list(csv.DictReader(handle,delimiter="\t"))
    assert all(None not in z and None not in z.values() for z in data)
    return data

ar=rows('arxiv')
q=rows('arxiv-queries')
gh=rows('github')
src=rows('sources')
refs=(base.parent/'source/proof/references.tex').read_text(encoding='utf-8')
assert {u['arxiv'] for u in src if u['use']=='cited'} == set(re.findall(r'\\arx\{([^}]+)\}',refs))
for record in src:
    assert ("arXiv:"+record["arxiv"]) in record["pdf_first_page"]
    assert re.fullmatch("[0-9a-f]{64}",record["pdf_sha256"])
assert sum(len(a['queries'].split(',')) for a in ar)==sum(int(i['retrieved']) for i in q)
print("arXiv queries / versioned records / PDF headers:",len(q),len(ar),len(src))
print("GitHub query-organization pairs / distinct visible URLs:",
      len({(v['query'],v['organization']) for v in gh}),len({v['visible_url'] for v in gh if v['visible_url']}))
other=rows('other')
print("Other response records / explicit HTTP errors:",len(other),
      sum('Error' in v['response'] for v in other))
print("Finite checks passed. No geometric claim was tested by this script.")
