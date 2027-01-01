"""claim-222 candidate: (i) B_T z0 != 0 is forced by the diagonal
blocks (claim-214), and claim-221's B datum can be repaired to
satisfy it (with the claim-215 separation / kernel positions and the
T-internal block pattern) while keeping both spans and all ell
patterns; (ii) imposing the single J2 family A_i B_j|_{P_i} = 0
(i in T, j in J, claim-197) excludes the both-nonzero pattern
(rank A = (3,3)) outright and forces rank B_j <= 1 in the mixed
pattern, so claim-221's rank-(2,2) J datum cannot be completed in
either pinned pattern.  Both-zero is untouched by this argument.
Exact rational arithmetic; A-side tables as in claim-220/221.
Not a decomposition; neither (15,5,1) nor (15,4,2) is excluded.
"""
from fractions import Fraction as F
from itertools import product

def mat(rows): return [[F(x) for x in r] for r in rows]
def rank(M):
    M = [r[:] for r in M]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                M[i] = [a - M[i][c]*b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def vec(A): return [A[i][j] for i in range(3) for j in range(3)]
def span_dim(As): return rank([vec(A) for A in As])
def cols(A, idx): return [[A[i][j] for j in idx] for i in range(3)]
def apply(A, v): return [sum(A[i][k]*v[k] for k in range(3)) for i in range(3)]
def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(3))
                        for j in range(3)] for i in range(3)]
def left_kernel(A):
    rows = [[A[i][j] for i in range(3)] for j in range(3)]  # columns of A
    for i in range(3):
        for j in range(i+1, 3):
            a, b = rows[i], rows[j]
            ell = [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
                   a[0]*b[1]-a[1]*b[0]]
            if any(ell):
                assert all(sum(ell[t]*A[t][k] for t in range(3)) == 0
                           for k in range(3))
                return ell
    raise AssertionError

# ---------- A side: claim-220/221 tables ----------
A1 = mat([[1,0,0],[0,1,0],[0,0,1]])
A2 = mat([[0,0,1],[0,1,0],[1,0,0]])          # both-nonzero: swap f1,f3
A5 = mat([[-1,-1,-1],[-1,-1,-1],[-1,0,-1]])
A6 = mat([[0,1,0],[1,-1,1],[0,0,0]])
A3 = {True:  mat([[-2,-2,2],[-2,-1,2],[0,0,0]]),
      False: mat([[-2,-2,2],[0,0,0],[-2,-1,2]])}
A4 = {(True, True):   mat([[-2,-2,2],[-2,0,2],[0,0,0]]),
      (True, False):  mat([[-2,-2,2],[0,0,0],[-2,-1,2]]),
      (False, True):  mat([[-2,-2,2],[-2,-1,2],[0,0,0]]),
      (False, False): mat([[-2,-2,2],[0,0,0],[-2,0,2]])}
A2_mixed = {True:  (mat([[0,1,0],[0,0,1],[0,0,0]]),
                    mat([[0,0,1],[1,0,0],[1,0,0]])),
            False: (mat([[0,1,0],[0,0,0],[0,0,1]]),
                    mat([[0,0,1],[1,0,1],[1,0,-1]]))}
e3 = [F(0), F(0), F(1)]   # z0 in Z; also D = K g3 in X (same coords)

# ---------- B side: claim-221 datum with B1,B2 third columns repaired ----------
# P = span(e1,e2) (common U-plane), z0 = e3, P1 = span(e2,e3),
# P2 = span(e1,e3).  B1 z0 = f1 in Q1\Q2, B2 z0 = f3 in Q2\Q1.
B1 = mat([[1,0,1],[0,1,0],[0,0,0]])
B2 = mat([[0,0,0],[1,0,0],[0,1,1]])
B3 = mat([[1,0,0],[0,0,1],[0,1,0]])
B4 = mat([[1,0,0],[1,0,-1],[0,1,0]])
B5 = mat([[-1,-1,0],[-1,-1,0],[-1,0,0]])
B6 = mat([[-1,1,0],[0,1,0],[1,-2,0]])
Bs = [B1, B2, B3, B4, B5, B6]
assert [rank(B) for B in Bs] == [2, 2, 3, 3, 2, 2]
assert all(B3[i][j]+B4[i][j]+B5[i][j]+B6[i][j] == 0
           for i in range(3) for j in range(3))      # beta=(0,0,1,1,1,1)
assert span_dim([B3, B4, B5, B6]) == 3 and span_dim(Bs) == 5
for B in Bs[:4]:
    assert rank(cols(B, [0, 1])) == 2                # B_i|_P injective, i in S
def plane_normal(B):
    c1 = [B[i][0] for i in range(3)]; c2 = [B[i][1] for i in range(3)]
    return [c1[1]*c2[2]-c1[2]*c2[1], c1[2]*c2[0]-c1[0]*c2[2],
            c1[0]*c2[1]-c1[1]*c2[0]]
normals = [plane_normal(B) for B in Bs[:4]]          # Q1,Q2,W3,W4
for a in range(4):
    for b in range(a+1, 4):
        assert rank([normals[a], normals[b]]) == 2   # pairwise distinct
# z0 column: B_T z0 != 0 with separation; B_U z0 = +-f2; B_J z0 = 0
assert [B1[i][2] for i in range(3)] == [F(1), F(0), F(0)]   # f1 in Q1\Q2
assert [B2[i][2] for i in range(3)] == [F(0), F(0), F(1)]   # f3 in Q2\Q1
assert [B3[i][2] for i in range(3)] == [F(0), F(1), F(0)]
assert [B4[i][2] for i in range(3)] == [F(0), F(-1), F(0)]
assert [B5[i][2] for i in range(3)] == [F(0)]*3
assert [B6[i][2] for i in range(3)] == [F(0)]*3
# kernel positions (claim-215): ker B1 = K(e1-e3) subset P2,
# ker B2 = K(e2-e3) subset P1, both off K z0; B_i|_{P_i} injective.
assert apply(B1, [F(1), F(0), F(-1)]) == [F(0)]*3
assert apply(B2, [F(0), F(1), F(-1)]) == [F(0)]*3
assert rank(cols(B1, [1, 2])) == 2                   # B1|_{P1}, P1=span(e2,e3)
assert rank(cols(B2, [0, 2])) == 2                   # B2|_{P2}, P2=span(e1,e3)
# B_s(P_i) = K B_s z0 for distinct i,s in T (rank 1, spanned by z0 image)
assert rank(cols(B2, [1, 2])) == 1 and rank(cols(B1, [0, 2])) == 1
print("repaired B datum: both-span data + B_T z0 separation + kernels PASS")

# ---------- T-internal blocks and ell patterns, both spans imposed ----------
# both-nonzero: A1 B2|_{P1} and A2 B1|_{P2} both have image D = K g3
assert apply(mul(A1, B2), [F(0), F(1), F(0)]) == e3
assert apply(mul(A1, B2), e3) == e3
assert apply(mul(A2, B1), [F(1), F(0), F(0)]) == e3
assert apply(mul(A2, B1), e3) == e3
seen = set()
for p3, p4 in product((True, False), repeat=2):
    a3, a4 = A3[p3], A4[(p3, p4)]
    assert span_dim([A1, A2, A5, A6, a3, a4]) == 5   # A-span, alpha unique
    pat = tuple(sum(e[t]*e3[t] for t in range(3)) != 0
                for e in (left_kernel(a3), left_kernel(a4)))
    assert pat == (p3, p4); seen.add(pat)
assert len(seen) == 4
print("both-nonzero: T-internal images = D, all 4 ell patterns, both spans PASS")

# mixed: A1 B2|_{P1} image D; A2 B1|_{P2} = 0 (ker A2 = K f1 = K B1 z0)
for p2 in (True, False):
    a2, a6 = A2_mixed[p2]
    assert apply(a2, [F(1), F(0), F(0)]) == [F(0)]*3
    assert all(x == 0 for row in cols(mul(a2, B1), [0, 2]) for x in row)
seen = set()
for p2, p3, p4 in product((True, False), repeat=3):
    a2, a6 = A2_mixed[p2]
    a3, a4 = A3[p3], A4[(p3, p4)]
    assert span_dim([A1, a2, A5, a6, a3, a4]) == 5
    pat = tuple(sum(e[t]*e3[t] for t in range(3)) != 0
                for e in (left_kernel(a2), left_kernel(a3), left_kernel(a4)))
    assert pat == (p2, p3, p4); seen.add(pat)
assert len(seen) == 8
print("mixed: zero block exact, all 8 ell patterns, both spans PASS")

# ---------- J2 incompatibility of the span datum ----------
# J2 (claim-197): A_i B_j|_{P_i} = 0 for i in T, j in J.
# In the models A1 = I and B_j|_{P1} != 0, so J2 fails at i=1 already;
# generally A1 invertible forces B_j|_{P1} = 0, hence rank B_j <= 1,
# against rank B5 = rank B6 = 2 above.  In both-nonzero A2 is also
# invertible and B_j|_{P2} != 0; generally B_j vanishes on P1 and P2,
# P1 + P2 = Z, so B_j = 0, contradicting B_j != 0.
for Bj in (B5, B6):
    assert rank(cols(Bj, [1, 2])) >= 1               # B_j|_{P1} != 0
    assert rank(cols(mul(A2, Bj), [0, 2])) >= 1      # A2 B_j|_{P2} != 0
    assert rank(Bj) == 2                             # > 1: mixed bound fails
print("J2: span datum violates A_i B_j|_{P_i}=0; rank bound in mixed PASS")
print("ALL PASS (claim-222 candidate)")
