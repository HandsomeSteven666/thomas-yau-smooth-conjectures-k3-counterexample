"""Finite checks for the fibre-detection manuscript. This is not a Floer verifier."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import csv
import sympy as s

# Internal faces and deconcatenation, in degree minus the length.
def add(d, key, n):
    d[key] = d.get(key, 0) + n
    if not d[key]:
        del d[key]

def partial(a):
    for i in range(1, len(a)-1):
        yield a[:i]+a[i+1:], (-1)**i

def split(a):
    for i in range(len(a)):
        yield a[:i+1], a[i:]

cases=0
for r in range(1, 11):
    for a in combinations(range(10),r):
        err, sq = {}, {}
        for w, m in partial(a):
            for u, v in split(w):
                add(err, (u,v), m)
            for b, n in partial(w):
                add(sq,b,m*n)
        for u,v in split(a):
            for b,n in partial(u):
                add(err, (b,v), -n)
            for b,n in partial(v):
                add(err, (u,b), -n*(-1)**(len(u)-1))
        assert not err and not sq
        cases+=1
print("Ordered path coalgebra, square zero and coderivation, strings checked", cases)

# Nonnegative integers represent numbers of arrows of positive Cech length.
for n in (1,5):
    U = s.Matrix(n,n,lambda i,j:1 if i<j else 0)
    assert U**n == s.zeros(n)
    assert (U**(n-1))[0,n-1] == 1
print("Positive Cech lengths, sharp nilpotence indices 1 and 5")

# An exact Koszul complex, with cohomology k in degree two.
a,b,c,d=s.symbols("a b c d")
f=s.Matrix([a,b])
g=s.Matrix([[-b,a]])
assert g*f==s.zeros(1,1)
H=s.Matrix([[c,d]])
J=s.Matrix([-d,c])
assert (H*f)[0] == (g*J)[0] == a*c+b*d
assert f*H+J*g==(a*c+b*d)*s.eye(2)
print("Koszul differential and contracting homotopies for the two parameters")

# Write all five functions on each chart and check that denominators are monomials.
x,y=s.symbols("x y")
for i in range(5):
    t={i:x,(i+1)%5:y}
    for j in range(1,4):
        t[(i+j+1)%5]=s.cancel((1+t[(i+j)%5])/t[(i+j-1)%5])
    for j in range(5):
        assert s.cancel(t[(j-1)%5]*t[(j+1)%5]-1-t[j])==0
        den=s.fraction(t[j])[1]
        assert len(s.Poly(den,x,y).terms())==1
print("All 25 type-II coordinate restrictions are Laurent polynomials")

# The lower endpoint is open. A closed lower endpoint would miss the correct
# upper endpoint if the window were simply replaced by [0,b).
count=0
for b0 in [F(1,7),F(1,3),F(1),F(4)]:
    for lab in [F(i,21) for i in range(-9,107)]+[b0, F(0)]:
        for low in (-F(1,1000),-F(1,10**6)):
            assert (0<lab+low<=b0)==(0<lab<=b0)
            assert not (0<lab+1000<=b0)
            count+=1
print("Open-left energy windows, eventual membership samples",count)

# Upper gap approaching zero. Choose an increasing radius after the slope is known.
for i in range(1,61):
    gap=F(1,2**i)
    length=F(i)
    slope=length+gap
    beta=gap/8
    width=gap/(8*length)
    assert 0<gap-beta-width*length<1
    radius=F(i+1)/gap
    assert radius*(slope-length)-beta-width*length>i
print("Upper chord gap tending to zero, 60 enlarged-radius lower bounds")

# Primitive in the moving chart. G'(x)=theta at the intersection and x=b-f'(theta).
v=s.symbols("v")
th=s.Function("theta")(v)
pot=s.Function("f")
G=s.Function("G")
p=s.diff(pot(th),th)
q=v-p
K=G(q)+th*p-pot(th)
deriv=s.diff(K,v)
term,=deriv.atoms(s.Subs)
var,=term.variables
assert term.expr==s.diff(G(var),var) and term.point==(q,)
assert s.simplify(deriv.xreplace({term:th})-th)==0
print("Moving-source action, derivative of K equals theta")

# For r^(6/5), the two eigenvalues are 6/25 and 6/5 times r^(-4/5).
r=s.symbols("r",positive=True)
psi=r**s.Rational(6,5)
assert s.diff(psi,r,2).simplify()==s.Rational(6,25)*r**(-s.Rational(4,5))
assert s.diff(psi,r)/r==s.Rational(6,5)*r**(-s.Rational(4,5))
print("Conical Hessian coefficients 6/25 and 6/5")

# Basic integrity of saved search tables.
path=Path(__file__).resolve().parent
for key,count in [("arxiv-queries",11),("arxiv",311),("github",189),("other",23)]:
    with (path/("detection-"+key+".tsv")).open() as h:
        header,*rows=csv.reader(h,delimiter="\t")
    assert len(rows)==count and all(len(row)==len(header) for row in rows)
    if key=="github":
        assert len({tuple(t[:2]) for t in rows})==23
        assert len(set(t[3] for t in rows if t[3]))==155
print("Search tables have the stated numbers of rows and fields")
