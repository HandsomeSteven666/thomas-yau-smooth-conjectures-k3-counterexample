"""Exact checks for the algebra in joyce-intrinsic-zh.tex. No Floer counts."""
from itertools import product
from sympy import Matrix, symbols, zeros, eye, cancel, expand

a, b, u, v, q, x, y = symbols("a b u v q x y")
t = (a, b, (1+b)/a, (1+a+b)/(a*b), (1+a)/b)
for i in range(5):
    assert cancel(t[i-1]*t[(i+1) % 5]-1-t[i]) == 0
    assert cancel(t[i]*t[(i+1) % 5]*t[(i+3) % 5]-1-t[i]-t[(i+1) % 5]) == 0
print("Five cyclic relations and five affine presentations agree over Q(a,b).")

def lines(point):
    a, b, d = point
    assert a*b*d == 1+a+b
    return a,b,b*d-1,d,a*d-1

def covers(point):
    t=lines(point)
    return {i for i in range(5) if t[i]*t[(i+1)%5] != 0}

# The two points missed by the initial chart and its two neighbors.
for point,index in [((0,-1,-1),3),((-1,0,-1),2)]:
    assert covers(point)=={index}
print("Two missing points of the first three charts verified in (t1,t2,t4).")
for p in (2,3,5,7,11,13,17,19,23):
    count=0
    for a0,b0,d0 in product(range(p),repeat=3):
        if (a0*b0*d0-1-a0-b0)%p:
            continue
        count+=1
        t0=(a0,b0,b0*d0-1,d0,a0*d0-1)
        assert any(t0[i]*t0[i-1]%p for i in range(5))
    assert count==(p-1)**2+2*p
print("Five-chart coverage and point counts checked in nine prime fields.")

# Both derivatives at a common point and contraction of the mixed Koszul complex.
B=Matrix([[a,b],[u,v]])
f=B*Matrix([x,y])
g=Matrix([[-f[1],f[0]]])
assert (g*f).applyfunc(expand) == zeros(1,1)
assert (g.diff(y)*f.diff(x))[0]==-B.det()
assert (g.diff(x)*f.diff(y))[0]== B.det()
d=zeros(4)
d[1,0]=x
d[2,0]=y
d[3,1]=-y
d[3,2]=x
assert d*d==zeros(4)
for s in (x,y):
    h=d.diff(s).T/s
    assert (d*h+h*d).applyfunc(cancel)==eye(4)
print("Mixed Koszul signs, determinant and contracting homotopies verified.")

# A unit pivot added to a minimal column and row, followed by two shears.
F=Matrix([[f[0],0],[f[1],0],[0,1]])
G=Matrix([[g[0],g[1],0]])
L=Matrix([[1,0,u],[0,1,v],[0,0,1]])
R=Matrix([[1,0],[b,1]])
Ft=L*F*R
Gt=G*L.inv()
assert (Gt*Ft).applyfunc(expand)==zeros(1,2)
assert Ft[:2,0]-Ft[:2,1]*Ft[2,0]/Ft[2,1]==f
assert Gt[:,:2]==g
print("Cancellation preserves the residual two-equation system.")

# A nonlinear example over Q[q]/q^18. This is a test equation, not a disk count.
def truncate(expr,n=18):
    return expand(expr).as_poly(q).rem((q**n).as_poly(q)).as_expr()

s,t0=q+q**2,2*q
for k in (1,2,4,7):
    X=Y=0
    for _ in range(20):
        X,Y=truncate(s-q**k*(1+X*Y)),truncate(t0-q**k*(Y+X**2))
    assert truncate(X+q**k*(1+X*Y)-s)==0
    assert truncate(Y+q**k*(Y+X**2)-t0)==0
    assert truncate(X-s,k)==truncate(Y-t0,k)==0
print("Four nonlinear lift examples pass modulo q^18.")

# Naturality and inverse substitution on nontrivial, commuting nilpotent matrices.
N=Matrix([[0,1,0],[0,0,1],[0,0,0]])
M=N+N*N
E=Matrix([[0,0],[1,0],[0,1]]).T
T=Matrix([[0,1],[0,0]])
assert E*N==T*E and E*M==T*E
def jet(A,B):
    return (A+B**2, B+(A+B**2)**3)
X,Y=jet(N,M)
U,V=jet(T,T)
assert E*X==U*E and E*Y==V*E
assert Y-X**3==M and X-(Y-X**3)**2==N
print("A finite-length change of coordinates commutes with a quotient map.")
