"""Independent algebra and quadrature checks.  These checks do not replace the proof.
Run with Python 3, mpmath and SymPy.  No network or input files are required.
"""
import mpmath as mp
import sympy as sp

# Exact Jacobian and the intersection form on (G,F,u0,v0).
x, y = sp.symbols("x y")
q = sp.Function("q")(x, y)
weight = lambda f: 2*x*sp.diff(f,x)+3*y*sp.diff(f,y)
Jac = sp.Matrix([x*q**2, y*q**3]).jacobian([x,y]).det()
assert sp.simplify(Jac - q**5 - weight(q**5)/5) == 0
assert sp.simplify((y*q**3)**2 - (x*q**2)**3 - q**6*(y*y-x**3)) == 0
G,F,u0,v0 = [sp.eye(4).col(i) for i in range(4)]
form = sp.Matrix([[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]])
pair = lambda v,w: sp.simplify((v.T*form*w)[0])
u,v = u0+sp.sqrt(3)*F,v0
a,h = G+2*F-sp.sqrt(3)*u,G+F
triple = sp.Matrix.hstack(a,u,v)
assert triple.T*form*triple == sp.eye(3)
assert (pair(F,a),pair(F,u),pair(F,v),pair(h,h),pair(h,a),pair(h,v)) == (1,0,0,2,0,0)
assert a + sp.sqrt(3)*u == G + 2*F
m = sp.symbols("m", integer=True)
S,ap = G-F,G+m*F
assert (pair(ap,S),pair(ap,F+S),pair(ap,ap),pair(F,S)) == (m-1,m,2*m,1)
print("Symbolic tests passed: weighted Jacobian, cusp, K3 periods, integral variant.")

# Quaternionic linear algebra with columns giving the images of (1,i,j,k).
I = sp.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
J = sp.Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
K = I*J
assert K == -J*I and K*J == -I
for A in (I,J,K):
    assert A.T == -A and A*A == -sp.eye(4)
# A 2-form is represented here by g(A v,w) = v^T A^T w.
Omega = I.T - sp.I*K.T
assert J.T*Omega == sp.I*Omega
a1, a2 = sp.symbols('a1 a2', real=True)
R = a1*J + a2*K
Q = -a2*J + a1*K
sympart = lambda M: (M + M.T)/2
assert sympart(J.T*R) == a1*sp.eye(4)
assert sympart(Q.T*R) == sp.zeros(4)
print("Symbolic tests passed: type of Omega, tameness, and vanishing on complex lines.")

# For the analytic branch in the text, integrate via the two segments.
mp.mp.dps = 55
def B(c):
    a = c**mp.mpf("1.5")*mp.quad(lambda t:mp.sqrt((1-t)*(1+c*c*t*t)), [0,1])
    b = mp.quad(lambda t:mp.sqrt(c+1j*t).imag * mp.sqrt(1-t*t), [0,1])
    return a-b

assert B(0) < 0 and B(1) >= mp.mpf("0.5")
c = mp.findroot(B,(mp.mpf(".2"),mp.mpf(".6")))
assert 0<c<1 and abs(B(c)) < mp.mpf("1e-48")
print("B(0) =",mp.nstr(B(0),22), " B(1) =",mp.nstr(B(1),22))
print("c =",mp.nstr(c,43))
# Check along two different straight paths, using the factored cubic on the
# line segment. Check that the real part of the radicand has positive
# sign on 0 < t < 1 for the principal branch used in this quadrature.
t, b = sp.symbols("t b", real=True)
z = -b+(b+sp.I)*t
assert sp.simplify(sp.re((z+b)*(z*z+1)) - b*t*(1-t)*(1+b*b+(3-b*b)*t)) == 0
for sign in (1,-1):
    t1=sign*mp.j
    def integrand(t):
        z = -c+(c+t1)*t
        return (c+t1)*mp.sqrt((z+c)*(z-t1)*(z+t1))
    p = 2*mp.quad(integrand,[0,mp.mpf("0.5"),1])
    print("Double integral along chord to",str(sign)+"i:",mp.nstr(p,27))
    assert abs(p.real) < mp.mpf("1e-46") and abs(p.imag)>1
print("Real periods below 1e-46 at 55 decimal digits. Numerical diagnostic only.")
