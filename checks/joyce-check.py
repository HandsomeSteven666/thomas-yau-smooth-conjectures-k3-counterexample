"""Finite algebra checks for the two Joyce notes. Run with Python 3 and SymPy."""
from itertools import permutations
from collections import deque
from sympy import Matrix, diag, eye, ones, symbols, diff, expand

D, P = diag(1, -1), Matrix([[0, 1], [1, 0]])
H = Matrix([[1, 1], [1, -1]])
assert D*H == H*P and P*H == H*D and H*H == 2*eye(2)
assert [j for j in range(2) if D[j, j]] == [0, 1]
assert [j for j in range(2) if P[j, j]] == []
print("Double covers: different sheet permutations, HD=PH, HP=DH, H^2=2I.")

# In F2^3 the points of the projective plane are the nonzero bit vectors.
# A plane is the kernel of a nonzero covector. Its label is the covector.
points = tuple(range(1, 8))
def incidence(i, j):
    return (i & j).bit_count() % 2 == 0

def cyclic(i):
    return (i << 1) % 8 + (i >> 2)

def shear(i):
    return i ^ ((i >> 1) & 1)

def action_on_planes(perm):
    kernels = {frozenset(i for i in points if incidence(i, j)): j for j in points}
    return tuple(kernels[frozenset(perm[i-1] for i in points if incidence(i, j))]
                 for j in points)

def compose(p, q):
    return tuple(p[i-1] for i in q)

generators = [tuple(f(i) for i in points) for f in (cyclic, shear)]
queue = deque([points])
group = {points}
while queue:
    p = queue.popleft()
    for q in generators:
        r = compose(p, q)
        if r not in group:
            queue.append(r)
            group.add(r)
assert len(group) == 168
dual = {p: action_on_planes(p) for p in group}
assert all({p[0] for p in action} == set(points) for action in (group, dual.values()))
assert not any(all(compose(f, p) == compose(dual[p], f) for p in generators)
               for f in permutations(points))
assert not any(all(dual[p][i-1] == i for p in group if p[0] == 1) for i in points)
print("Sevenfold covers: group order 168, both transitive, no equivariant bijection among 7! maps.")

N = Matrix([[int(incidence(i, j)) for i in points] for j in points])
assert N.T*N == 2*eye(7)+ones(7)
assert abs(N.det()) == 24
for perm, dualperm in dual.items():
    for i in points:
        for j in points:
            assert incidence(i, j) == incidence(perm[i-1], dualperm[j-1])
print("Incidence intertwiner: all 168 group elements checked, N^t N=2I+J, |det N|=24.")

# The complex primitive is lambda=A dX+B dY. Check before taking real parts.
x, y, s, w = symbols("x y s w")
A, B = -3*y/5, 2*x/5
assert diff(B,x)-diff(A,y) == 1
assert expand(A.subs(y,w**3)*2*w+B.subs(x,w**2)*3*w**2) == 0
assert s**2*A.subs(y,s**3*y) == s**5*A
assert s**3*B.subs(x,s**2*x) == s**5*B
print("Cusp primitive: d lambda=dX wedge dY, vanishing on the cusp, weight 5.")
