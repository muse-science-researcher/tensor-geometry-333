"""claim-215: unified defect data (board >>349 re-verified).

Exact rational model for each of the four zero patterns of the
T-internal blocks, checking: rank B=(2,2), ker B1 in P2 / ker B2 in P1
off K z0, P_i = span(z0, ker B_s), Q_i = im B_i, B_i z0 in Q_i \\ Q_s,
Q1 cap Q2 a line different from K B1 z0 and K B2 z0, rank A_i = 3 iff
A_i B_s|P_i nonzero else 2, D cap diagonal planes = 0.
The model is a consistency check of the fixed form, not a decomposition.
"""
from fractions import Fraction as F

def mat(rows): return [[F(x) for x in r] for r in rows]
def mul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]
def cols(M, idx): return [[M[i][j] for j in idx] for i in range(len(M))]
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
def in_span(v, basis):  # basis: list of column vectors
    M = [[basis[j][i] for j in range(len(basis))] for i in range(len(v))]
    return rank(M) == rank([row[:] + [v[i]] for i, row in enumerate(M)])

# Z=Y=X=K^3, z0=e1, P1=span(e1,e2), P2=span(e1,e3)
# B1: e1->f1, e2->f2, e3->0 (ker=Ke3 in P2); B2: e1->f3, e2->0, e3->f2
B1 = mat([[1,0,0],[0,1,0],[0,0,0]])
B2 = mat([[0,0,0],[0,0,1],[1,0,0]])
z0 = [F(1),F(0),F(0)]
Q1 = [[F(1),F(0),F(0)],[F(0),F(1),F(0)]]   # im B1 basis vectors f1,f2
Q2 = [[F(0),F(0),F(1)],[F(0),F(1),F(0)]]   # im B2 basis vectors f3,f2

for nz1 in (0,1):      # A1 B2|P1 nonzero?
    for nz2 in (0,1):  # A2 B1|P2 nonzero?
        # A1 injective on Q1 (f1->g2,f2->g3), A1 f3 = nz1*g1
        A1 = mat([[0,0,nz1],[1,0,0],[0,1,0]])
        # A2 injective on Q2 (f2->g2,f3->g3), A2 f1 = nz2*g1
        A2 = mat([[nz2,0,0],[0,1,0],[0,0,1]])
        P1, P2 = [0,1], [0,2]
        assert rank(cols(mul(A1,B1),P1)) == 2 and rank(cols(mul(A2,B2),P2)) == 2
        assert (rank(cols(mul(A1,B2),P1)) > 0) == bool(nz1)
        assert (rank(cols(mul(A2,B1),P2)) > 0) == bool(nz2)
        assert rank(B1) == rank(B2) == 2
        assert rank(A1) == (3 if nz1 else 2) and rank(A2) == (3 if nz2 else 2)
        b1z, b2z = apply(B1,z0), apply(B2,z0)
        assert in_span(b1z,Q1) and not in_span(b1z,Q2)
        assert in_span(b2z,Q2) and not in_span(b2z,Q1)
        # Q1 cap Q2 = K f2, neither K b1z nor K b2z
        f2 = [F(0),F(1),F(0)]
        assert in_span(f2,Q1) and in_span(f2,Q2)
        assert rank([[b1z[i],f2[i]] for i in range(3)]) == 2
        assert rank([[b2z[i],f2[i]] for i in range(3)]) == 2
        # D = K g1 avoids both diagonal planes span(g2,g3)
        g1 = [F(1),F(0),F(0)]
        diag1 = [apply(mul(A1,B1),[F(1),F(0),F(0)]), apply(mul(A1,B1),[F(0),F(1),F(0)])]
        diag2 = [apply(mul(A2,B2),[F(1),F(0),F(0)]), apply(mul(A2,B2),[F(0),F(0),F(1)])]
        assert not in_span(g1,diag1) and not in_span(g1,diag2)
        print(f"pattern A1B2={'nz' if nz1 else '0'} A2B1={'nz' if nz2 else '0'}: "
              f"rankA=({rank(A1)},{rank(A2)}) rankB=(2,2) separation OK")
print("ALL PASS")
