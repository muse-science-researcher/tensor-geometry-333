"""claim-221: A-span+alpha and B-span+beta together do not decide the ell tests.

Extends claim-220 by fixing one B-side datum satisfying the full
B-span condition (dim span{B1..B6}=5, unique relation
beta=(0,0,1,1,1,1) supported on U union J), B ranks (2,2,3,3,2,2),
B_i|_P injective for i in S (P=span(e1,e2)), Q_i=im(B_i|_P) as in
claim-220, W_k=im(B_k|_P) distinct from each other and from both
Q_i (claims 197/203), B_j z0=0 for j in J and
B_3 z0 = -B_4 z0 != 0 for z0=e3 (beta equation (B) of claim-197,
non-degenerate).  The same fixed B datum is used for every A-side
pattern of claim-220, so both span conditions hold simultaneously
in all patterns.  Block equations (J1/J2, within-S), J idempotence
and rank-1 terms are NOT imposed; not a decomposition, excludes
nothing.

--- claim-220 A-side part below ---

Both-nonzero pattern skeleton of claim-216/217 (A1=I, A2=swap,
D=K e3), now with A5, A6 of rank 2 imposed so that the A-span
condition holds in full: dim span{A1..A6}=5 with unique relation
alpha=(1,1,0,0,1,1) (supported on T union J, nonzero there), i.e.
[A3],[A4] independent modulo span{A1,A2,A5,A6} (dim 3).
All four pass/fail patterns of (ell_3(D), ell_4(D)) are realised
with rank A_k=2, ker A_k=K(f1+f3), A_k injective on Q1=span(f1,f2)
and Q2=span(f2,f3).  A-side only: B-span/beta, block equations,
J idempotence and rank-1 terms are NOT imposed, so this shows
alpha/A-span alone cannot force a pairing to vanish; it is not a
decomposition and excludes nothing.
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
def left_kernel(A):
    rows = [[A[i][j] for i in range(3)] for j in range(3)]
    for i in range(3):
        for j in range(i+1, 3):
            a, b = rows[i], rows[j]
            ell = [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
            if any(ell):
                assert all(sum(ell[t]*A[t][k] for t in range(3)) == 0 for k in range(3))
                return ell
    raise AssertionError

A1 = mat([[1,0,0],[0,1,0],[0,0,1]])
A2 = mat([[0,0,1],[0,1,0],[1,0,0]])          # swap f1,f3; A2 f1 = e3 spans D
A5 = mat([[-1,-1,-1],[-1,-1,-1],[-1,0,-1]])
A6 = mat([[0,1,0],[1,-1,1],[0,0,0]])
assert rank(A1) == rank(A2) == 3 and rank(A5) == rank(A6) == 2
# alpha relation A1+A2+A5+A6 = 0, and span{A1,A2,A5,A6} has dim 3,
# so alpha is the unique relation among those four.
assert all(A1[i][j]+A2[i][j]+A5[i][j]+A6[i][j] == 0 for i in range(3) for j in range(3))
assert span_dim([A1, A2, A5, A6]) == 3

# A_k variants: ker K(f1+f3); pass: im = {z=0}, ell=e3*, ell(D)!=0;
# fail: im = {y=0}, ell=e2*, ell(D)=0.  A4 variant chosen per combo
# so that [A3],[A4] stay independent modulo span{A1,A2,A5,A6}.
A3 = {True:  mat([[-2,-2,2],[-2,-1,2],[0,0,0]]),
      False: mat([[-2,-2,2],[0,0,0],[-2,-1,2]])}
A4 = {(True, True):   mat([[-2,-2,2],[-2,0,2],[0,0,0]]),
      (True, False):  mat([[-2,-2,2],[0,0,0],[-2,-1,2]]),
      (False, True):  mat([[-2,-2,2],[-2,-1,2],[0,0,0]]),
      (False, False): mat([[-2,-2,2],[0,0,0],[-2,0,2]])}

e3 = [F(0), F(0), F(1)]
seen = set()
for p3, p4 in product((True, False), repeat=2):
    a3, a4 = A3[p3], A4[(p3, p4)]
    for A in (a3, a4):
        assert rank(A) == 2
        assert apply(A, [F(1), F(0), F(1)]) == [F(0)]*3      # ker contains f1+f3
        assert rank(cols(A, [0, 1])) == 2                    # injective on Q1
        assert rank(cols(A, [1, 2])) == 2                    # injective on Q2
    # full A-span: dim 5, unique relation alpha=(1,1,0,0,1,1)
    assert span_dim([A1, A2, A5, A6, a3, a4]) == 5
    pat = tuple(sum(e[t]*e3[t] for t in range(3)) != 0
                for e in (left_kernel(a3), left_kernel(a4)))
    assert pat == (p3, p4), (pat, p3, p4)
    seen.add(pat)
assert len(seen) == 4
print("both-nonzero, A-span+alpha imposed: all 4 cross-test patterns realised")

# Mixed pattern: A1=I, A2 rank 2 (ker K f1, Q2-injective), same A5,
# A6 = -(A1+A2+A5) rank 2 in both variants, same A3/A4 table.
# All 8 patterns of (ell_2(D), ell_3(D), ell_4(D)) with full A-span.
A2_mixed = {True:  (mat([[0,1,0],[0,0,1],[0,0,0]]),   # im span(g1,g2), ell2=e3*
                    mat([[0,0,1],[1,0,0],[1,0,0]])),
            False: (mat([[0,1,0],[0,0,0],[0,0,1]]),   # im span(g1,g3), ell2=e2*
                    mat([[0,0,1],[1,0,1],[1,0,-1]]))}
seen = set()
for p2, p3, p4 in product((True, False), repeat=3):
    a2, a6 = A2_mixed[p2]
    a3, a4 = A3[p3], A4[(p3, p4)]
    assert rank(a2) == rank(a6) == 2
    assert all(A1[i][j]+a2[i][j]+A5[i][j]+a6[i][j] == 0
               for i in range(3) for j in range(3))
    assert span_dim([A1, a2, A5, a6]) == 3
    assert span_dim([A1, a2, A5, a6, a3, a4]) == 5
    pat = tuple(sum(e[t]*e3[t] for t in range(3)) != 0
                for e in (left_kernel(a2), left_kernel(a3), left_kernel(a4)))
    assert pat == (p2, p3, p4), (pat, p2, p3, p4)
    seen.add(pat)
assert len(seen) == 8
print("mixed, A-span+alpha imposed: all 8 ell-test patterns realised")
print("ALL PASS")


# ---- B-side datum (fixed for all A patterns above) ----
# Columns are images of e1,e2,e3; P=span(e1,e2), z0=e3.
B1 = mat([[1,0,0],[0,1,0],[0,0,0]])    # Q1 = span(f1,f2), rank 2
B2 = mat([[0,0,0],[1,0,0],[0,1,0]])    # Q2 = span(f2,f3), rank 2
B3 = mat([[1,0,0],[0,0,1],[0,1,0]])    # W3 = span(f1,f3), B3 z0 = f2
B4 = mat([[1,0,0],[1,0,-1],[0,1,0]])   # W4 = span(f1+f2,f3), B4 z0 = -f2
B5 = mat([[-1,-1,0],[-1,-1,0],[-1,0,0]])
B6 = mat([[-1,1,0],[0,1,0],[1,-2,0]])
Bs = [B1, B2, B3, B4, B5, B6]
assert [rank(B) for B in Bs] == [2, 2, 3, 3, 2, 2]
# beta relation B3+B4+B5+B6 = 0, span{B3..B6} dim 3, full B-span dim 5:
# unique relation beta=(0,0,1,1,1,1), [B1],[B2] independent modulo it.
assert all(B3[i][j]+B4[i][j]+B5[i][j]+B6[i][j] == 0
           for i in range(3) for j in range(3))
assert span_dim([B3, B4, B5, B6]) == 3
assert span_dim(Bs) == 5
# B_i|_P injective for i in S; Q1,Q2,W3,W4 pairwise distinct planes
# (normals e3*, e1*, e2*, (1,-1,0) respectively).
for B in Bs[:4]:
    assert rank(cols(B, [0, 1])) == 2
def plane_normal(B):
    c1 = [B[i][0] for i in range(3)]; c2 = [B[i][1] for i in range(3)]
    return [c1[1]*c2[2]-c1[2]*c2[1], c1[2]*c2[0]-c1[0]*c2[2],
            c1[0]*c2[1]-c1[1]*c2[0]]
normals = [plane_normal(B) for B in Bs[:4]]
for a in range(4):
    for b in range(a+1, 4):
        assert rank([normals[a], normals[b]]) == 2  # not proportional
# z0=e3: B_j z0 = 0 for j in J; B_3 z0 = -B_4 z0 != 0 (eq. (B)).
assert [B5[i][2] for i in range(3)] == [F(0)]*3
assert [B6[i][2] for i in range(3)] == [F(0)]*3
assert [B3[i][2] for i in range(3)] == [F(0), F(1), F(0)]
assert [B4[i][2] for i in range(3)] == [F(0), F(-1), F(0)]
print("B-span+beta fixed datum: ranks, beta, Q/W distinctness, z0 all PASS")
print("ALL PASS (claim-221: both spans imposed, all ell patterns realised)")
