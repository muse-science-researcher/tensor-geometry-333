"""claim-216: D-avoidance collapses to <=4 planes / ell tests (board >>351).

Exact rational models on the claim-215 A/B/P skeleton plus A3, A4
(rank 2, injective on Q1 and Q2). Checks: A_k(Q1)=A_k(Q2)=im A_k
(k=3,4); in nonzero patterns D=K g1 and the cross conditions are
exactly ell_3(D), ell_4(D) != 0; in the mixed pattern the remaining
diagonal condition is ell_s(D) != 0 and is a genuine test (a variant
A_s with the same kernel/injectivity but im containing D exists);
in the both-zero pattern D is unpinned: several D satisfy all four
ell_i(D) != 0. Consistency/sharpness at A/B/P/D level only.
"""
from fractions import Fraction as F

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
def dot(a, b): return sum(x*y for x, y in zip(a, b))

# Q1=span(f1,f2), Q2=span(f3,f2) as in claim-215.
# A3: f1->g2, f2->g3, f3->g2+g3; im=span(g2,g3), ell3=e1*
A3 = mat([[0,0,0],[1,0,1],[0,1,1]]); ell3 = [F(1),F(0),F(0)]
# A4: f1->g1+g3, f2->g2, f3->g1+g2+g3; im=span(g2,g1+g3), ell4=(1,0,-1)
A4 = mat([[1,0,1],[0,1,1],[1,0,1]]); ell4 = [F(1),F(0),F(-1)]
for A, ell in ((A3, ell3), (A4, ell4)):
    assert rank(A) == 2
    assert rank(cols(A, [0,1])) == 2 and rank(cols(A, [2,1])) == 2  # inj on Q1,Q2
    assert all(dot(ell, [A[i][j] for i in range(3)]) == 0 for j in range(3))
    # A(Q1) and A(Q2) are both planes inside the 2-dim im A, hence = im A
print("A3,A4: rank 2, injective on Q1,Q2, A_k(Q1)=A_k(Q2)=im A_k")

g1 = [F(1),F(0),F(0)]
assert dot(ell3, g1) != 0 and dot(ell4, g1) != 0
print("nonzero patterns: D=K g1 passes cross tests ell3(D),ell4(D) != 0")
# cross test is genuine: variant A3' f1->g1,f2->g2,f3->g1+g2 has im ni g1
A3v = mat([[1,0,1],[0,1,1],[0,0,0]])
assert rank(A3v) == 2 and rank(cols(A3v,[0,1])) == 2 and rank(cols(A3v,[2,1])) == 2
print("cross test genuine: variant im A3' contains D, same kernel/injectivity data")

# mixed pattern nz1=1, nz2=0: A2 rank 2, ker=K f1, injective on Q2.
# standard A2=diag(0,1,1): im=span(g2,g3), ell2=e1*, ell2(g1)=1 (passes)
# variant A2': f1->0, f2->g1, f3->g3: im=span(g1,g3) contains D (fails)
A2v = mat([[0,1,0],[0,0,0],[0,0,1]])
assert rank(A2v) == 2 and rank(cols(A2v,[2,1])) == 2
assert apply(A2v, [F(1),F(0),F(0)]) == [F(0)]*3
print("mixed pattern: remaining diagonal test ell_s(D)!=0 is genuine, not automatic")

# both-zero: ell1=ell2=e1* (A1,A2 im=span(g2,g3)); D unpinned
for D in ([F(2),F(1),F(1)], [F(3),F(1),F(2)], [F(1),F(5),F(-2)]):
    assert all(dot(e, D) != 0 for e in ([F(1),F(0),F(0)],)*2 + (ell3, ell4))
print("both-zero: multiple D satisfy all four ell_i(D) != 0 (open condition)")
print("ALL PASS")
