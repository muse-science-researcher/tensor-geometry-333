"""Exact checks for 8336_defect_three.md. Run with Python 3 and SymPy."""
from itertools import combinations, product
from math import prod
import sympy as S

M, E, O = S.Matrix, S.eye, S.zeros
def mat(d):
    return M(3, 3, d)
def check(test, label):
    if not test:
        raise AssertionError(label)

# (2) uses U = -Q_s C_s^{-1}
A = list(map(mat, [
    [-1,0,0,1,0,0,0,0,-1], [-1,0,0,1,0,0,0,1,0],
    [0,0,0,0,-1,1,0,0,0], [0,-1,-1,0,0,0,0,0,0]]))
B = list(map(mat, [
    [1,0,0,0,0,0,0,-1,0], [0,0,1,0,-1,0,0,0,0],
    [0,0,0,-1,0,0,0,0,-1], [0,0,0,1,0,0,0,0,-1]]))
V = list(map(mat, [
    [-1,0,0,0,-1,0,0,0,0], [-1,0,0,0,1,0,0,0,0],
    [0,0,1,0,0,0,0,1,0], [0,0,0,0,0,-1,1,0,0]]))
U = list(map(mat, [
    [0,0,1,0,0,1,0,0,0], [1,0,0,-1,0,0,0,0,0],
    [0,0,0,0,1,0,1,0,1], [0,-1,0,0,0,0,1,0,1]]))
ids = range(4)
D = [A[s]*B[s]-V[s]*U[s] for s in ids]
check([d.det() for d in D] == [2]*4, 'det D')
C = [d.inv() for d in D]
Q = [-U[s]*C[s] for s in ids]
for s,t in product(ids, repeat=2):
    check(A[s]*B[t]-V[t]*U[s] == (D[s] if s==t else O(3)), 'eq 2')
    check(A[s]*B[t]*C[s]+V[t]*Q[s] == int(s==t)*E(3), 'eq 1')
defect = M.vstack(*V)*M.hstack(*Q)
check(defect.rank()==3, 'local defect rank')
print('PASS: 16 blocks in both conventions, det D = 2, local defect rank 3')

# 4.1: cubic minors of a 3 x 4 linear matrix and its associated conic.
x,y = S.symbols('x y')
P = -M([[y,-x,0,0],[0,y,-x,0],[0,0,y,-x]])
mu = M([(-1)**i * P[:,[j for j in ids if j!=i]].det() for i in ids])
check(mu==M([x**3,x**2*y,x*y**2,y**3]) and P*mu==O(3,1), 'minors')
col = M([x*x,x*y,y*y])
Pi = M([[-y,x,0],[0,-y,x]])
check(Pi*col==O(2,1), 'projection')
check((P*mu).jacobian([x,y]) == O(3,2), 'syzygy')
# Here M(mu) is the Jacobian of P*mu treating mu as constant.
check(M.hstack(P.diff(x)*mu,P.diff(y)*mu)==-col*M([[-y,x]]), 'conic')
t,a,b,c,i,j = S.symbols('t a b c i j')
aff = M([t**2,t,1])
project = Pi.subs({x:t,y:1})
F = M([[a,b],[1,0],[0,1]])
check((project*F*M([t,1])).expand() == M([t*t-a*t-b,0]), 'eq 11')
print('PASS: signed minors, conic, projection and affine formula')

# 4.4: classify the possible supports of the quadratic divisors.
def graph_type(roots):
    edges = set(combinations(roots,2))
    return list(combinations(sorted(edges),4))
shapes = [(1,1,1,1),(1,1,1,2),(1,1,2,2),(1,1,2,3),(1,2,3,4)]
check([len(graph_type(r)) for r in shapes]==[0,0,0,1,15], 'divisor count')
stars = squares = 0
for roots in shapes:
    for edges in graph_type(roots):
        deg = [sum(v in pair for pair in edges) for v in set(roots)]
        if max(deg)>=3:
            stars += 1
        else:
            check(deg==[2]*4, 'cycle shape')
            squares += 1
check((stars,squares)==(13,3), 'shape totals')
# At a common root, the coefficient vector is affine in j.
p0,p1,p2 = S.symbols('p0 p1 p2')
poly = prod(t-r for r in S.symbols('r0:4'))
expr = p0*poly-(t-i)*(t-j)*(p0*t**2+p1*t+p2)
check(S.diff(expr,j,2)==0, 'star relation')
r = M([[0,a,b,c],[a,0,b,c],[a,b,0,c],[a,b,c,0]])
pairs = [(0,1,2),(1,2,3),(2,3,0),(3,0,1)]
lhs = prod(r[k,l]/r[l,k] for k,l,i in pairs)
rhs = prod(r[i,k]/r[i,l] for k,l,i in pairs)
check(S.cancel(lhs)==a/c and S.cancel(rhs)==b/c, 'eq 14 products')
# Nonzero normalization a=1, b=a. Rotation by a scalar forces c=1.
zeta = S.Symbol('zeta')
gb = S.groebner([1+1+c,1-zeta,c-zeta,1-zeta*c],zeta,c)
check(gb.reduce(S.Integer(1))[1]==0, 'cycle contradiction')
print('PASS: 13 stars and 3 cycles, products a/c and b/c, no cycle')

# 5: test only the two-dimensional relation space in Lemma 3.
# This is not a solution of the five-block problem.
e1,e2,e3 = E(3).columnspace()
for m,n in [(1,1),(1,2),(1,3),(2,2)]:
    lam = M([[int(k<m),int(m<=k<m+n)] for k in ids])
    check(lam.rank()==2, 'two disjoint supports')
    Y = M.hstack(e1,e2)
    W = M.hstack(2*e1,3*e2)
    for idx in [0,1]:
        h = 2+idx
        vec = Y[:,idx]
        Fv = M.hstack(O(3,1),vec,W[:,idx])
        Fb = M.hstack(O(3,1),vec,e3)
        check((Fv.rank(),Fb.rank())==(1,2), 'eq 15')
        check(Fv[:,2]==h*Fv[:,1], 'two rows')
    for k in ids:
        piece = Y*S.diag(*list(lam[k,:]))
        check(M.hstack(M(Y).reshape(6,1),M(W).reshape(6,1),
                       piece.reshape(6,1)).rank()==2, 'coordinate split')
print('PASS: rank pattern (1,2) on all four support shapes')

# 6: check linear substitutions as polynomial identities in free variables.
def generic(name):
    return mat(S.symbols(name+'0:9'))
J = E(3)[:,:2]
u,v = E(2).columnspace()
for mixed in [False,True]:
    As,Bs,Vs,Us = [generic(s) for s in ('A','B','V','U')]
    As[0,0] = 0
    Bs0 = e1*e1.T
    if mixed:
        As0,Qs0,Vs0 = E(3),J,v*e2.T
        Vs[:,:2] = Bs[:,:2]
        Us[1,:] = As[1,0]*e1.T
    else:
        As0,Qs0,Vs0 = e1*e1.T,e1*v.T,v*e1.T
        Bs[0,0] = 0
        Vs[:,0] = Bs[0,1]*e1
        Us[0,:] = As[1,0]*e1.T
    check(As0*Bs*J == Vs*Qs0, 'left extension')
    check(J.T*As*Bs0 == Vs0*Us, 'right extension')
    check(J.T*As0*Bs0*J-Vs0*Qs0 == S.diag(1,-1), 'diagonal')
print('PASS: normal forms I and II, both off-diagonal directions')

# 7: exact obstruction to extending this particular core.
r,s,t = S.symbols('r s t')
def eval4(mats):
    return M.hstack(*[m*M([r,s,t]) for m in mats])
W = eval4(V)
check(W == M([[-r,-r,t,0],[-s,s,0,-t],[0,0,s,r]]), 'V evaluation')
cross = [W[:,i].cross(W[:,j]) for i,j in combinations(ids,2)]
for k in (r,s,t):
    gb = S.groebner([f for v in cross for f in v]+[k-1],r,s,t)
    check(gb.reduce(S.Integer(1))[1]==0, 'no common line')
Z = eval4(B)
check(Z == M([[r,t,0,0],[0,-s,-r,r],[-s,0,-t,-t]]), 'B evaluation')
check(all(w.rank()==2 for w in V), 'no singleton')
for i in (1,2,3):
    j,k = sorted(set(ids)-{0,i})
    tests = list(Z[:,0].cross(Z[:,i]))+list(Z[:,j].cross(Z[:,k]))
    for mon in (r,s,t):
        gb = S.groebner(tests+[mon-1],r,s,t)
        # A pair of vanishing columns would give a singleton in the kernel.
        if gb.reduce(S.Integer(1))[1]!=0:
            for col in range(4):
                if all(gb.reduce(f)[1]==0 for f in Z[:,col]):
                    break
            else:
                raise AssertionError('unexpected pairing')
print('PASS: this integer core cannot be extended by a rank-two block')
print('PASS: all exact checks. General statements use the written proofs.')
