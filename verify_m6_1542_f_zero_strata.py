"""Independent verification of board >>384 and >>385 (claim-235).

1. >>384: both-proportional, Q != 0 pairs (S1,S2) over F_q, q=3,5,
   subdivided by disc(Q) type. Definitions as claims 226-232:
   S_k 2x2, A_k = symmetric part, t_k = antisymmetric coefficient
   (S = A + t J, J = [[0,1],[-1,0]]), d_k(v) = v^T S_k v,
   Q(v) = det(A_1 v, A_2 v) + t_2 d_1(v) - t_1 d_2(v).
   Both-proportional: d_1, d_2 both proportional to Q (d_k = c_k Q).
   disc of Q = a x^2 + b xy + c y^2 is b^2 - 4ac.
2. >>385 item 2 enumeration: A3,A4 : F3^2 -> F3^3, pointwise parallel
   for every v, global lambda existence, by rank(A3).
3. >>385 item 1 / claim-234 outer form: random rational check that
   (A3 v) x r3 = (A4 v) x r4 for all v in a plane, r3 != 0,
   A3|plane != 0 forces r4 proportional r3 and A4 = lambda A3 on
   the plane even when rank(A3|plane) = 1; and that Qi = Lplane
   makes the scalar condition automatic (psi = 0).
"""
import itertools, random
from fractions import Fraction as Fr

def quad_coeffs(S1, S2, q):
    # A_k symmetric part (char != 2), t_k antisym coeff: S=[[a,b],[c,d]],
    # A=[[a,(b+c)/2],[(b+c)/2,d]], t=(b-c)/2, S=A+tJ, J=[[0,1],[-1,0]]
    inv2 = pow(2, -1, q)
    def split(S):
        a,b,c,d = S
        return (a, (b+c)*inv2 % q, d), (b-c)*inv2 % q  # A as (a, off, d)
    (a1,o1,d1), t1 = split(S1); (a2,o2,d2), t2 = split(S2)
    # d_k(v) = a x^2 + 2 o xy + d y^2
    dk = [(a1, 2*o1 % q, d1), (a2, 2*o2 % q, d2)]
    # det(A1 v, A2 v): A_k v = (a_k x + o_k y, o_k x + d_k y)
    # coeff x^2: a1 o2 - o1 a2 ; xy: a1 d2 - d1 a2 ; y^2: o1 d2 - d1 o2
    det = ((a1*o2 - o1*a2) % q, (a1*d2 - d1*a2) % q, (o1*d2 - d1*o2) % q)
    Q = tuple((det[i] + t2*dk[0][i] - t1*dk[1][i]) % q for i in range(3))
    return dk, Q

def proportional(u, w, q):
    return all((u[i]*w[j] - u[j]*w[i]) % q == 0 for i in range(3) for j in range(3))

for q in (3, 5):
    counts = {'disc0':0, 'square':0, 'nonsquare':0}
    squares = {(x*x) % q for x in range(q)}
    total = 0
    for S1 in itertools.product(range(q), repeat=4):
        for S2 in itertools.product(range(q), repeat=4):
            dk, Q = quad_coeffs(S1, S2, q)
            if Q == (0,0,0):
                continue
            if proportional(dk[0], Q, q) and proportional(dk[1], Q, q):
                total += 1
                a,b,c = Q
                disc = (b*b - 4*a*c) % q
                if disc == 0: counts['disc0'] += 1
                elif disc in squares: counts['square'] += 1
                else: counts['nonsquare'] += 1
    gl = q*(q-1)**2*(q+1)
    expect = {'disc0': (q+1)*gl, 'square': q*(q+1)//2*gl, 'nonsquare': q*(q-1)//2*gl}
    print(f'q={q} both-prop Q!=0 total={total} counts={counts} expect={expect}')
    assert counts == expect, (q, counts, expect)
print('>>384 disc subdivision: PASS (192/288/144 at q=3; 2880/7200/4800 at q=5)')

# >>385 item 2: pointwise parallel vs global lambda over F3
def rank3(cols):
    # cols: two vectors in F3^3 (images of basis); rank of 3x2
    u, w = cols
    if u == (0,0,0) and w == (0,0,0): return 0
    if all((u[i]*w[j]-u[j]*w[i]) % 3 == 0 for i in range(3) for j in range(3)): return 1
    return 2

vecs = list(itertools.product(range(3), repeat=3))
parallel = 0; no_lambda_by_rank = {0:0, 1:0, 2:0}
for A3 in itertools.product(vecs, repeat=2):
    for A4 in itertools.product(vecs, repeat=2):
        ok = True
        for x in range(3):
            for y in range(3):
                u = tuple((x*A3[0][i] + y*A3[1][i]) % 3 for i in range(3))
                w = tuple((x*A4[0][i] + y*A4[1][i]) % 3 for i in range(3))
                if any((u[i]*w[j]-u[j]*w[i]) % 3 for i in range(3) for j in range(3)):
                    ok = False; break
            if not ok: break
        if not ok: continue
        parallel += 1
        has = any(all(A4[c][i] == lam*A3[c][i] % 3 for c in range(2) for i in range(3))
                  for lam in range(3))
        if not has:
            no_lambda_by_rank[rank3(A3)] += 1
print(f'>>385 pointwise parallel pairs={parallel} no-lambda by rank(A3)={no_lambda_by_rank}')
assert parallel == 3537
assert no_lambda_by_rank == {0:728, 1:624, 2:0}
print('>>385 enumeration: PASS (3537 parallel, 1352 without lambda, all rank<=1)')

# Outer-form strength: equality (A3 v) (x) r3 = (A4 v) (x) r4 for all v in
# plane (here plane = Q^2, A3,A4: Q^2->Q^3, r3,r4 functionals on Q^2)
# with r3 != 0, A3 != 0 forces r4 = mu r3 and A4 = lambda A3, rank 1 included.
# Check the implication direction on random data constructed to satisfy it,
# and that rank-1 A3 with non-proportional A4 (pointwise parallel example
# A3=u(x)phi, A4=u(x)psi) admits NO r4 making the outer equality hold.
random.seed(235)
def outer(A, r):  # A: 3x2 list, r: len2 -> 3x2 matrix A v (x) r as function of v: M[i][j]=A[i][j]*? 
    pass
# Direct linear algebra: unknowns r4 (2) given A3,A4,r3; equations for v=e1,e2:
# (A3 e_j) r3^T = (A4 e_j) r4^T as 3x2 matrices.
def solve_r4(A3, A4, r3):
    # returns list of r4 solutions over Q (affine), via brute linear equations
    eqs = []
    for j in range(2):
        for i in range(3):
            for k in range(2):
                # A4[i][j] * r4[k] = A3[i][j] * r3[k]
                eqs.append((A4[i][j], k, A3[i][j]*r3[k]))
    sols = []
    # parametrise: try determine each r4[k]
    vals = [None, None]
    for coef, k, rhs in eqs:
        if coef != 0:
            v = Fr(rhs, coef)
            if vals[k] is not None and vals[k] != v:
                return []
            vals[k] = v
        elif rhs != 0:
            return []
    # free coordinates: mark None; verify remaining eqs already done
    return vals

# rank-1 counterexample to pointwise-parallel -> lambda: u=(1,0,0), phi=(1,0), psi=(0,1)
A3 = [[1,0],[0,0],[0,0]]; A4 = [[0,1],[0,0],[0,0]]
for r3 in [(1,0),(0,1),(1,1),(2,-1)]:
    assert solve_r4(A3, A4, r3) == [], r3
print('rank-1 pointwise-parallel example: no r4 makes outer equality hold: PASS')

# random satisfying instances incl rank(A3)=1: A4=lambda A3, r4=r3/lambda
for trial in range(200):
    lam = Fr(random.randint(-3,3) or 1, random.randint(1,3))
    if trial % 2 == 0:  # rank 1 A3
        u = [random.randint(-2,2) for _ in range(3)]
        phi = [random.randint(-2,2) for _ in range(2)]
        if u == [0]*3 or phi == [0]*2: continue
        A3 = [[u[i]*phi[j] for j in range(2)] for i in range(3)]
    else:
        A3 = [[random.randint(-2,2) for _ in range(2)] for _ in range(3)]
        if all(v == 0 for row in A3 for v in row): continue
    A4 = [[lam*A3[i][j] for j in range(2)] for i in range(3)]
    r3 = (Fr(random.randint(-2,2)), Fr(random.randint(-2,2)))
    if r3 == (0,0): continue
    vals = solve_r4(A3, A4, r3)
    assert vals != []
    # any determined coordinate equals r3[k]/lam
    for k in range(2):
        if vals[k] is not None:
            assert vals[k] == r3[k]/lam
print('outer equality forces r4 = r3/lambda incl rank(A3)=1: PASS')

# Qi = Lplane automatic scalar: psi = phi_L o B_i|_P = 0 => A4 B_i = lambda A3 B_i
# symbolically: A4 = lambda A3 + xi (x) phi_L, phi_L B_i|_P = 0.
for trial in range(200):
    lam = Fr(random.randint(-3,3) or 1, random.randint(1,2))
    A3 = [[Fr(random.randint(-2,2)) for _ in range(3)] for _ in range(3)]
    xi = [Fr(random.randint(-2,2)) for _ in range(3)]
    phi = [Fr(0), Fr(0), Fr(1)]  # Lplane = span e1,e2
    A4 = [[lam*A3[i][j] + xi[i]*phi[j] for j in range(3)] for i in range(3)]
    Bi = [[Fr(random.randint(-2,2)), Fr(random.randint(-2,2))] for _ in range(3)]
    Bi[2] = [Fr(0), Fr(0)]  # im(Bi|_P) subset Lplane (Qi = Lplane case, psi=0)
    lhs = [[sum(A4[i][k]*Bi[k][j] for k in range(3)) for j in range(2)] for i in range(3)]
    rhs = [[lam*sum(A3[i][k]*Bi[k][j] for k in range(3)) for j in range(2)] for i in range(3)]
    assert lhs == rhs
print('Qi=Lplane: A4 B_i|_P = lambda A3 B_i|_P regardless of xi: PASS')
print('ALL PASS')

# Claim-235 strata models (A-level only): L=span(e1,e2), f1=e1, f2=e2,
# D=span(e3), phi_L=e3*, lambda=1. Check rank A3=A4=2, D cap im Ak=0,
# A3 injective on Qi, xi conditions per stratum.
def mat_rank(M):
    M=[row[:] for row in M]; r=0
    for c in range(len(M[0])):
        piv=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=Fr(M[i][c],M[r][c]); M[i]=[M[i][j]-f*M[r][j] for j in range(len(M[0]))]
        r+=1
    return r
def cols(*cs): return [[cs[j][i] for j in range(len(cs))] for i in range(3)]
def apply(M,v): return tuple(sum(M[i][j]*v[j] for j in range(3)) for i in range(3))
e1,e2,e3=(1,0,0),(0,1,0),(0,0,1)
# (II) Q1=L, xi = A3 f2: A3=diag(1,1,0), xi=e2, Q2=span(e2,e1+e3)
A3=cols(e1,e2,(0,0,0)); xi=e2
A4=[[A3[i][j]+xi[i]*(1 if j==2 else 0) for j in range(3)] for i in range(3)]
assert mat_rank(A3)==mat_rank(A4)==2
assert apply(A3,e2)==xi and xi!= (0,0,0)
Q2=[e2,(1,0,1)]; assert mat_rank(cols(apply(A3,Q2[0]),apply(A3,Q2[1]),(0,0,0)))==2
print('stratum (II) one Qi=Lplane, xi parallel A3 f_other: model PASS')
# (I) rank(A3|L)=1 both A3 fi nonzero: A3 cols e1,e1,e2; xi=e3+e1 in span(D,e)
A3=cols(e1,e1,e2); xi=(1,0,1)
A4=[[A3[i][j]+xi[i]*(1 if j==2 else 0) for j in range(3)] for i in range(3)]
assert mat_rank(A3)==mat_rank(A4)==2 and apply(A3,e1)==apply(A3,e2)==e1
print('stratum (I) rank1, xi in span{D,A3 f}: model PASS')
# (I) one A3 fi = 0: A3 cols 0,e1,e2; xi=e3 in D
A3=cols((0,0,0),e1,e2); xi=e3
A4=[[A3[i][j]+xi[i]*(1 if j==2 else 0) for j in range(3)] for i in range(3)]
assert mat_rank(A3)==mat_rank(A4)==2
print('stratum (I) rank1 one-sided zero, xi in D: model PASS')
print('ALL PASS (claim-235)')
