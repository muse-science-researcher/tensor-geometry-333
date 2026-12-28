"""Checks for docs/r22-1750-beyond-coincidence.md (claim-173). Python 3, SymPy and z3-solver or libz3. --family skips SAT."""
import ctypes, ctypes.util, sys
from itertools import permutations, combinations, product

def run_z3(code):
    # A Z3 executable can also be used on the --export output.
    try:
        import z3
    except ImportError:
        lib=ctypes.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
        def fn(name,result,*types):
            f=getattr(lib,'Z3_'+name)
            f.restype=result
            f.argtypes=types
            return f
        c,s=ctypes.c_void_p,ctypes.c_char_p
        print('Z3',fn('get_full_version',s)().decode(),file=sys.stderr)
        config=fn('mk_config',c)()
        ctx=fn('mk_context',c,c)(config)
        try:
            return fn('eval_smtlib2_string',s,c,s)(ctx,code.encode()).decode().strip()
        finally:
            fn('del_context',None,c)(ctx)
            fn('del_config',None,c)(config)
    print('Z3',z3.get_version_string(),file=sys.stderr)
    return z3.z3core.Z3_eval_smtlib2_string(z3.main_ctx().ref(),code).strip()

statements = []

def post(a):
    statements.append('(assert ' + a + ')')

def op(a, *args):
    return '(' + a + ' ' + ' '.join(map(str, args)) + ')'

def eq(a, b):
    return op('=', a, b)

def OR(*a):
    return op('or', *a)

def AND(*a):
    return op('and', *a)

def no(a):
    return op('not', a)

def implies(*a):
    post(op('=>', AND(*a[:-1]), a[-1]))

def incidence(n):
    statements.clear()
    I = range(n)
    off = list(permutations(I, 2))

    def bit(t):
        statements.append('(declare-const ' + t + ' Bool)')
        return t

    def mat(t):
        return {(i, j): bit(t + str(i) + str(j)) for i in I for j in I}
    # See section 2 for X,Y,Z and equality matrices for each family.
    X, Y, Z, LX, RX, LY, RY, LZ, RZ, P, Q = map(mat, 'xyzabcdefpq')
    A = [bit('A%d' % i) for i in I]
    B = [bit('B%d' % i) for i in I]
    for i in I:
        for t in [X, Y, Z]:
            post(t[i, i])
        for t in [LX, RX, LY, RY, LZ, RZ]:
            post(t[i, i])
    for i, j in off:
        implies(A[i], no(X[i, j]))
        implies(B[j], no(Z[i, j]))
        implies(OR(A[i], B[j]), Y[i, j])
        for c, d in combinations([X, Y, Z], 2):
            post(OR(no(c[i, j]), no(d[i, j])))
        implies(Z[i, j], P[i, j])
        implies(X[i, j], Q[i, j])
        implies(P[i, j], no(X[i, j]))
        implies(P[i, j], no(Y[i, j]))
        implies(P[i, j], no(B[j]))
        implies(Q[i, j], no(Z[i, j]))
        implies(Q[i, j], no(Y[i, j]))
        implies(Q[i, j], no(A[i]))
        post(OR(P[i, j], Q[i, j], Y[i, j]))
        post(OR(no(A[i]), no(B[j])))
    # Equivalence, substitution, and two points on two lines.
    for W, L, R in [(X, LX, RX), (Y, LY, RY), (Z, LZ, RZ)]:
        for i, j in off:
            post(eq(L[i, j], L[j, i]))
            post(eq(R[i, j], R[j, i]))
            for k in I:
                if W != Y:
                    implies(L[i, j], no(B[k]) if W == Z else 'true', eq(W[i, k], W[j, k]))
                    implies(R[i, j], no(A[k]) if W == X else 'true', eq(W[k, i], W[k, j]))
                else:
                    implies(L[i, j], no(B[k]), eq(W[i, k], W[j, k]))
                    implies(R[i, j], no(A[k]), eq(W[k, i], W[k, j]))
                for M in (L, R):
                    implies(M[i, j], M[j, k], M[i, k])
            for k, l in combinations(I, 2):
                implies(*([no(A[i]), no(A[j])] if W == X else [no(B[k]), no(B[l])] if W == Z else []), no(W[i, k]), no(W[i, l]), no(W[j, k]), no(W[j, l]), OR(L[i, j], R[k, l]))
    for i, j in off:
        implies(A[i], no(LX[i, j]))
        implies(A[i], no(LY[i, j]))
        implies(B[j], no(RZ[i, j]))
        implies(B[j], no(RY[i, j]))
    # P and Q determine preimages.
    for i, j, k in permutations(I, 3):
        implies(P[i, j], P[i, k], eq(RY[j, k], RX[j, k]))
        implies(Q[j, i], Q[k, i], eq(LZ[j, k], LY[j, k]))
        implies(P[i, j], RY[j, k], RX[j, k], P[i, k])
        implies(Q[j, i], LZ[j, k], LY[j, k], Q[k, i])
    # Any two conditions in (3) imply the third.
    for i, j in off:
        for k in I:
            if k == j:
                continue
            for l in I:
                if l == i:
                    continue
                implies(Y[i, j], LZ[i, k], Q[k, j], no(Y[k, l]), no(Y[i, l]), P[i, l], RX[j, l])
                implies(Y[i, j], RX[j, l], P[i, l], no(Y[k, l]), no(Y[k, j]), Q[k, j], LZ[i, k])
                implies(Y[i, j], RX[j, l], P[i, l], LZ[i, k], Q[k, j], no(Y[k, l]))
    for i,j,k,l in permutations(I,4):
        for M in (RX,LZ):
            post(no(AND(M[i,k],M[j,l],LY[i,j],LY[k,l],RY[i,j],RY[k,l])))
    return '\n'.join(statements)+'\n'
import sympy as s
p,q,r,u,v=s.symbols('p q r u v')
x,y,z=s.eye(3).columnspace()
o=0*x
M=s.Matrix.hstack
d,a,b,c,e=2*y-x+z,y+z,x+z,y+2*z,x+3*z
D=[d,a,b,c,e]
A=[s.eye(3),M(o,4*d,e),M(3*d,o,-c),M(o,d,2*b),M(d,o,-4*a)]
B=[M(x+p*y,q*x+r*y,u*x+v*y),M(o,a,y-a),M(b,o,x),M(2*c,o,y-2*c),M(o,2*e,x-4*e)]
L=[M(x,y),M(y,z),M(x,z+y),M(x,z+2*y),M(y,z+x)]
T=[M(u*v*l,r) for u,v,l,r in zip(A,B,L,D)]
assert [s.factor(m.det()) for m in T]==[r-p*q,-8,6,16,-48]
C=[l*m.inv()[:2,:] for l,m in zip(L,T)]
for i in range(5):
 for j in range(5):
    assert (C[j]*A[i]*B[j]*L[i]-(L[i] if i==j else s.zeros(3,2))).applyfunc(s.cancel).is_zero_matrix,(i,j)
print('5-parameter family PASS',flush=True)
assert M(B[1]*L[3][:,1],B[2]*L[4][:,1])==M(2*y+z,2*x+z)
# RESIDUAL
W=s.Matrix(3,3,s.symbols('w:9'))
R=s.Matrix(1,3,s.symbols('h:3'))
F=s.Matrix.vstack(*[(R*A[i]*W*L[i]).T for i in range(5)]).jacobian(list(W))
i,j,k=R
det=[F.extract([j for j in range(10) if i!=j],range(9)).det(method='domain-ge') for i in range(10)]
assert s.expand(det[0]-3*(R*d)[0]**5*(3*i+k)*(7*i+5*k)*(5*j+4*k)*(11*j+10*k))==0
pts=set()
w=s.symbols('w')
for l in [3*i+k,7*i+5*k,5*j+4*k,11*j+10*k]:
    g,h=s.Matrix([l]).jacobian(list(R)).nullspace()
    z1=g+w*h
    gcd=s.gcd_list([m.subs(dict(zip(R,z1))) for m in det])
    assert sum(n for f,n in s.factor_list(gcd,w)[1] if s.degree(f,w)==1)==s.degree(gcd,w)
    for z2 in [h]+[z1.subs(w,r0) for r0 in s.solve(gcd,w)]:
        if (z2.T*d)[0]!=0 and F.subs(dict(zip(R,z2))).rank()<9:pts.add(tuple(z2/next(v0 for v0 in z2 if v0)))
vs2=[]
for pt in sorted(pts):
    ns=F.subs(dict(zip(R,pt))).nullspace()
    vs2+=ns
print('rank',M(*vs2).rank())
J=M(*[F.diff(h) for h in R])
proj=s.kronecker_product(d.T,s.eye(9))
print(J.rank(),(proj*M(*J.nullspace())).rank())
print('total',M(*[s.kronecker_product(s.Matrix(pt),v0) for pt in pts for v0 in F.subs(dict(zip(R,pt))).nullspace()]).rank())
basis=[]
for pt in sorted(pts)+[(2*h+1,h,1) for h in range(2)]:
 for b0 in F.subs(dict(zip(R,pt))).nullspace():
    vv=s.kronecker_product(s.Matrix(pt),b0)
    if M(*basis,vv).rank()>len(basis):basis.append(vv)
assert len(pts)==9 and len(vs2)==11 and M(*vs2).rank()==7
assert J.rank()==10 and (proj*M(*J.nullspace())).rank()==7
offcols=[s.kronecker_product(s.Matrix(pt),v0) for pt in pts for v0 in F.subs(dict(zip(R,pt))).nullspace()]
assert M(*offcols).rank()==10 and len(basis)==17
print('Residual PASS',sorted(pts))
if '--family' in sys.argv: sys.exit()
# b=D, c=K, d=G, e=im C. A/B invertibles isolated in c/d.
reps="""
0 b03,12 c01,04,14 d01 e
1 b02,13 c03,04,12,34 d03 e
2 b13 c12,34 d03,12 e
3 b02,13 c12,34 d03,12 e
4 b13 c12,34 d03 e
5 b13 c34 d03,12 e
6 b02,13 c34 d03,12 e
7 b13 c d03,12 e
8 b02,13 c d03,12 e
9 b13 c03 d03,12 e
10 b02,13 c03 d03,12 e
11 b13 c03,12 d03,12 e
12 b13 c12 d12 e
13 b02,13 c12 d12 e
14 b13 c03,12 d12 e
15 b02,13 c03,12 d12 e
16 b13,24 c03,12 d12 e
17 b13 c34 d12 e
18 b04 c14 d e
19 b04 c01,24 d e
20 b c13,24 d e
21 b c14 d14 e
22 b c04 d04,13 e
23 b c13,24 d13,24 e
24 b04,13 c03,14 d e
25 b14,23 c01,03,13,24 d e
""".strip().splitlines()
I=range(5)
vs=[t+str(i)+str(j) for t in 'bcde' for i,j in combinations(I,2)]
def orbit(row):
    pairs=[(a[0],int(k[0]),int(k[1])) for a in row.split()[1:] for k in a[1:].split(',') if k]
    for perm in permutations(I):
        for dual in range(2):
            yield frozenset(('edcb'['bcde'.index(t)] if dual else t)+''.join(sorted([str(perm[i]),str(perm[j])])) for t,i,j in pairs)
def assignment(S):return AND(*(x if x in S else no(x) for x in vs))
base=incidence(5)
seen=set()
cmd=[base]
for row in reps:
    orb=set(orbit(row))
    assert seen.isdisjoint(orb)
    seen.update(orb)
    cmd+=['(push)','(assert '+assignment(next(orbit(row)))+')','(check-sat)','(pop)']
print('labelled',len(seen),flush=True)
cmd+=['(assert '+no(assignment(S))+')' for S in sorted(seen,key=lambda S:sorted(S))]
cmd+=['(check-sat)']
ans=run_z3('\n'.join(cmd)).split()
assert ans==['sat']*26+['unsat'],ans
print('26 orbits, complement UNSAT. PASS')
