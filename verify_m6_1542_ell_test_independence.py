"""claim-217: ell tests are independent open conditions (board >>353).

Exact rational models on the claim-215/216 skeleton: mixed pattern
(A1=I, D=K g3) realises all 8 pass/fail patterns of the three tests
ell_2(D), ell_3(D), ell_4(D); both-nonzero pattern realises all 4
patterns of the two cross tests. A/B/P/D level only (no alpha/beta
span, J, rank-1 terms): independence here means no test is decided
at this level, not that a decomposition exists.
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
def apply(M, v): return [sum(M[i][k]*v[k] for k in range(len(v))) for i in range(len(M))]
def cols(M, idx): return [[M[i][j] for j in idx] for i in range(len(M))]
def left_kernel(A):  # rank-2 A: ell with ell A = 0, ell != 0
    for cand in ([F(1),F(0),F(0)],[F(0),F(1),F(0)],[F(0),F(0),F(1)]):
        pass
    # cross product of two independent columns (ell orthogonal to im A)
    rows = [[A[i][j] for i in range(3)] for j in range(3)]
    for i in range(len(rows)):
        for j in range(i+1, len(rows)):
            a, b = rows[i], rows[j]
            ell = [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
            if any(ell):
                assert all(sum(ell[t]*A[t][k] for t in range(3)) == 0 for k in range(3))
                return ell
    raise AssertionError("no left kernel")

g3 = [F(0),F(0),F(1)]
# A2 options: ker=K f1, injective on Q2=span(f2,f3)
A2_pass = mat([[0,1,0],[0,0,1],[0,0,0]])   # im span(g1,g2), ell2=e3*
A2_fail = mat([[0,1,0],[0,0,0],[0,0,1]])   # im span(g1,g3), ell2=e2*
# A_k options (k=3,4): ker=span(f1+f3), injective on Q1=span(f1,f2), Q2=span(f2,f3)
Ak_pass = mat([[1,0,-1],[0,1,0],[0,0,0]])  # im span(g1,g2), ell=e3*
Ak_fail = mat([[1,0,-1],[0,0,0],[0,1,0]])  # im span(g1,g3), ell=e2*
for A in (A2_pass, A2_fail):
    assert rank(A) == 2 and rank(cols(A,[1,2])) == 2
    assert apply(A,[F(1),F(0),F(0)]) == [F(0)]*3
for A in (Ak_pass, Ak_fail):
    assert rank(A) == 2 and rank(cols(A,[0,1])) == 2 and rank(cols(A,[1,2])) == 2
    assert apply(A,[F(1),F(0),F(1)]) == [F(0)]*3

seen = set()
for a2, a3, a4 in product((A2_pass,A2_fail),(Ak_pass,Ak_fail),(Ak_pass,Ak_fail)):
    pat = tuple(sum(e[t]*g3[t] for t in range(3)) != 0
                for e in (left_kernel(a2), left_kernel(a3), left_kernel(a4)))
    seen.add(pat)
assert len(seen) == 8
print("mixed pattern: all 8 pass/fail patterns of (ell2,ell3,ell4)(D) realised")

# both-nonzero: A1=I, A2 invertible with A2 f1 = g3 (swap f1,f3)
A2_inv = mat([[0,0,1],[0,1,0],[1,0,0]])
assert rank(A2_inv) == 3 and apply(A2_inv,[F(1),F(0),F(0)]) == g3
seen = set()
for a3, a4 in product((Ak_pass,Ak_fail),(Ak_pass,Ak_fail)):
    seen.add(tuple(sum(e[t]*g3[t] for t in range(3)) != 0
                   for e in (left_kernel(a3), left_kernel(a4))))
assert len(seen) == 4
print("both-nonzero pattern: all 4 cross-test patterns realised")
print("ALL PASS")
