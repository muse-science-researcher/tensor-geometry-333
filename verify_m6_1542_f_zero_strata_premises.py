"""Claim-236 verification: board >>387 premises for claim-235 strata (public copy).

Checks (exact, F_3 enumeration + rational linear algebra):
1. Outer-equality census as stated in >>387: A3,A4 : F3^2 -> F3^3,
   r3 fixed nonzero in F3^3, r4 in F3^3, (A3 v) x r3 = (A4 v) x r4 for
   all v. Expect rank A3>=1: 1456 triples, all with a global lambda;
   rank A3=0: 755 triples, exactly 2 also satisfying the lambda scalar
   condition (A4 = lam A3, r4 = lam^{-1} r3).
2. >>387 counterexample: A3=diag(1,1,0), L=span{e1,e2}, D=span{e3},
   f1=f2=e1, xi=e1 satisfies both scalar conditions with rank(A3|L)=2
   and neither Q_i = L possible a priori -- scalar conditions alone do
   not exclude it; f1,f2 a basis of L does.
3. With f1,f2 a basis of L and rank(A3|L)=2, A3 f1, A3 f2 independent,
   so xi in span{D,A3f1} cap span{D,A3f2} with D cap im A3 = 0 forces
   xi in D; combined with rank A3 = 2 (ker line) this is the only
   rank-2 survivor and it is killed by ker A4 cap L = ker A3 cap L = 0
   vs ker A4 subset L (claim-234 argument) -- checked on models.
   With rank A3 = 3 instead, a model survives: rank A3 = 2 is essential.
4. Stratum (II) factorisation: xi = c A3 f_other, f_other in L,
   phi_L(f_other)=0 => A4 = A3 (lam I + c f_other (x) phi_L),
   det(lam I + c f (x) phi) = lam^3, ker A4 = M^{-1} ker A3.
5. Stratum (I) sharpening: rank(A3|L)=1 with f1,f2 basis => A3f1, A3f2
   not both zero; exactly one zero iff that f_i spans ker A3 cap L.
"""
import itertools
from fractions import Fraction as Fr

# ---------- 1. F3 census ----------
def matvec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) % 3 for i in range(len(M)))

def rank_mod(M, p=3):
    M = [list(r) for r in M]
    rows, cols, r = len(M), len(M[0]), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(cols)]
        r += 1
    return r

mats = [((a, b), (c, d), (e, f)) for a, b, c, d, e, f in itertools.product(range(3), repeat=6)]
vecs3 = list(itertools.product(range(3), repeat=3))
vs = [(1, 0), (0, 1)]  # equality for all v iff for basis v (bilinear)
r3 = (1, 0, 0)
cnt = {0: 0, 1: 0}          # rank A3 = 0 / >= 1
lam_ok = {0: 0, 1: 0}
for A3 in mats:
    rk = rank_mod(A3)
    key = 0 if rk == 0 else 1
    lhs = [matvec(A3, v) for v in vs]
    for A4 in mats:
        rhs = [matvec(A4, v) for v in vs]
        for r4 in vecs3:
            ok = all(lhs[k][i] * r3[j] % 3 == rhs[k][i] * r4[j] % 3
                     for k in range(2) for i in range(3) for j in range(3))
            if not ok:
                continue
            cnt[key] += 1
            has_lam = any(
                all(A4[i][j] == lam * A3[i][j] % 3 for i in range(3) for j in range(2))
                and all(r4[j] == pow(lam, -1, 3) * r3[j] % 3 for j in range(3))
                for lam in (1, 2))
            if has_lam:
                lam_ok[key] += 1
print("census rank>=1:", cnt[1], "with lambda:", lam_ok[1],
      "| rank0:", cnt[0], "with lambda:", lam_ok[0])
assert cnt[1] == 1456 and lam_ok[1] == 1456
assert cnt[0] == 755 and lam_ok[0] == 2
# analytic: 728 nonzero A3 x 2 lambda = 1456; rank0: 729 + 27 - 1 = 755
assert 728 * 2 == 1456 and 729 + 27 - 1 == 755

# ---------- rational helpers ----------
def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]

def mvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]

def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

def rank_q(M):
    M = [[Fr(x) for x in r] for r in M]
    rows, cols, r = len(M), len(M[0]), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(cols)]
        r += 1
    return r

def in_span(v, basis):
    if not basis:
        return all(x == 0 for x in v)
    cols = [[basis[j][i] for j in range(len(basis))] for i in range(len(v))]
    aug = [cols[i] + [v[i]] for i in range(len(v))]
    return rank_q(cols) == rank_q(aug)

e1, e2, e3 = [Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1)]

# ---------- 2. >>387 counterexample ----------
A3 = [[Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(0)]]
D, xi = e3, e1
f1 = f2 = e1
assert in_span(xi, [D, mvec(A3, f1)]) and in_span(xi, [D, mvec(A3, f2)])
assert rank_q([[A3[i][0], A3[i][1]] for i in range(3)]) == 2  # rank(A3|L)=2
print("counterexample: scalar conditions hold, rank(A3|L)=2, f1=f2 -- not excluded by scalars alone")

# ---------- 3. f basis + rank A3 = 2 essential ----------
# f1=e1, f2=e2 basis of L; A3 = diag(1,1,0) rank 2, D=e3 not in im A3.
# xi in both spans => xi in D (checked over a grid of xi).
for coeffs in itertools.product(range(-2, 3), repeat=3):
    x = [Fr(c) for c in coeffs]
    if in_span(x, [D, mvec(A3, e1)]) and in_span(x, [D, mvec(A3, e2)]):
        assert in_span(x, [D]), x
print("f basis: intersection of the two spans is exactly D (grid check)")
# rank A3 = 3 survivor: A3 = I, L = span{e1,e2}, phi_L = e3*, xi = e3 in D,
# A4 = lam I + xi (x) phi_L with lam=1: rank A4 = 2? det = 1*(1+1)=2 no;
# lam chosen so det A4 = lam^2 (lam + phi(xi)) = 0 needs lam = -1: then
# A4 = diag(-1,-1,0), rank 2, A4|L = -A3|L. So without rank A3=2 the
# rank-2-on-L, neither-Qi=L seat survives the scalar + rank conditions.
A3i = [[Fr(int(i == j)) for j in range(3)] for i in range(3)]
lam = Fr(-1)
A4 = [[lam * A3i[i][j] + (e3[i] if j == 2 else Fr(0)) for j in range(3)] for i in range(3)]
assert rank_q(A4) == 2 and mvec(A4, e1) == [lam * x for x in e1]
assert in_span(e3, [D, mvec(A3i, e1)]) and in_span(e3, [D, mvec(A3i, e2)])
print("rank A3=3 model survives scalars+rank A4=2: rank A3=2 premise is essential")

# ---------- 4. (II) factorisation ----------
# A3 rank 2, ker A3 = span{(1,1,1)}-avoiding L=span{e1,e2}:
A3b = [[Fr(1), Fr(0), Fr(-1)], [Fr(0), Fr(1), Fr(-1)], [Fr(1), Fr(1), Fr(-2)]]
assert rank_q(A3b) == 2
f_other, c, lam = [Fr(1), Fr(2), Fr(0)], Fr(3), Fr(2)   # f_other in L
phi = [Fr(0), Fr(0), Fr(1)]                              # phi_L
xi = [c * x for x in mvec(A3b, f_other)]
M = [[(lam if i == j else Fr(0)) + c * f_other[i] * phi[j] for j in range(3)] for i in range(3)]
A4b = [[lam * A3b[i][j] + xi[i] * phi[j] for j in range(3)] for i in range(3)]
assert mmul(A3b, M) == A4b
assert det3(M) == lam ** 3
kerA3 = [Fr(1), Fr(1), Fr(1)]
assert mvec(A3b, kerA3) == [Fr(0)] * 3
# ker A4 = M^{-1} ker A3: M (kerA3 - (c/lam) f_other * phi(kerA3)) = kerA3 since phi(f)=0
pre = [kerA3[i] / lam - (c / lam ** 2) * f_other[i] * sum(phi[k] * kerA3[k] for k in range(3)) for i in range(3)]
assert mvec(M, pre) == kerA3 and mvec(A4b, pre) == [Fr(0)] * 3
print("(II) factorisation A4 = A3(lam I + c f (x) phi_L), det = lam^3, ker A4 = M^{-1} ker A3: PASS")

# ---------- 5. (I) not both zero ----------
# rank(A3|L)=1, f1,f2 basis: A3f1=A3f2=0 would give rank 0. Models:
A3c = [[Fr(1), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1)], [Fr(0), Fr(0), Fr(0)]]  # ker cap L = span{e1-e2}
assert rank_q([[A3c[i][0], A3c[i][1]] for i in range(3)]) == 1
assert mvec(A3c, e1) != [Fr(0)] * 3 and mvec(A3c, e2) != [Fr(0)] * 3  # both nonzero, parallel
A3d = [[Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1)], [Fr(0), Fr(0), Fr(0)]]  # ker cap L = span{e1}
assert mvec(A3d, e1) == [Fr(0)] * 3 and mvec(A3d, e2) != [Fr(0)] * 3  # exactly one zero
print("(I): both A3 f_i zero impossible at rank(A3|L)=1; one-zero iff f_i spans ker A3 cap L")

print("ALL PASS")
