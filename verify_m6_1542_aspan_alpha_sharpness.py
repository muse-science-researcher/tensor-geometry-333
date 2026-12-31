"""Claim-209 check: plane package + B-span + A-span + alpha + ell
conditions together still do not decide Q_1 = Q_2.

Exact rational model. Same A package in both alternatives; only B_2
changes (claim-205 B matrices). Block equations tying R, L are NOT
imposed; this is a sharpness model, not a decomposition.
"""
from fractions import Fraction as F

def rank(M):
    M = [[F(x) for x in row] for row in M]
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def flat(M):
    return [x for row in M for x in row]

def span_dim(mats):
    return rank([flat(m) for m in mats])

def cols(*cs):
    return tuple(tuple(cs[j][i] for j in range(3)) for i in range(3))

def add(*Ms):
    return tuple(tuple(sum(M[i][j] for M in Ms) for j in range(3))
                 for i in range(3))

def neg(M):
    return tuple(tuple(-x for x in row) for row in M)

def matmul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))

def cross(v):
    a, b, c = v
    return ((0, -c, b), (c, 0, -a), (-b, a, 0))

# A package (same in both alternatives). ell = e_3^*.
A1 = ((2, 0, 1), (0, -2, 0), (-2, 1, -1))
A2 = ((2, -1, -1), (0, 0, 1), (2, -1, 1))
A3 = cross((1, 0, 1))
A4 = cross((1, 1, 0))
A5 = ((0, -2, -2), (-1, 0, 0), (0, 0, 0))
A6 = neg(add(A1, A2, A5))
As = [A1, A2, A3, A4, A5, A6]
alpha = (1, 1, 0, 0, 1, 1)

assert [rank(A) for A in As] == [2, 2, 2, 2, 2, 2], [rank(A) for A in As]
assert add(A1, A2, A5, A6) == ((0, 0, 0),) * 3  # alpha relation
assert span_dim([A1, A2, A5, A6]) == 3
assert span_dim(As) == 5  # A-span 5, unique relation = alpha
assert A5[2] == A6[2] == (0, 0, 0)  # ell A_j = 0 for j in J
assert tuple(a + b for a, b in zip(A1[2], A2[2])) == (0, 0, 0)
# alpha_1 ell A_1 + alpha_2 ell A_2 = 0, both ell A_i nonzero
assert A1[2] != (0, 0, 0) and A2[2] != (0, 0, 0)
print("A package: ranks 2, A-span 5, alpha=(1,1,0,0,1,1), ell conditions OK")

# B package (claim-205), beta = (0,0,1,1,1,1).
B1 = cols((0, 1, 0), (0, 0, 1), (1, 0, 0))
B3 = cols((1, 0, 0), (0, 1, 0), (0, 0, 1))
B4 = cols((1, 0, 0), (0, 0, 1), (0, 1, 0))
B5 = cols((1, 1, 0), (0, 1, 1), (-2, -2, -2))
B6 = neg(add(B3, B4, B5))
alternatives = {
    "equal  Q2=Q1": cols((0, 0, 1), (0, 1, 0), (1, 1, 0)),
    "unequal Q2={x+y+z=0}": cols((1, -1, 0), (1, 0, -1), (0, 1, 1)),
}
for name, B2 in alternatives.items():
    Bs = [B1, B2, B3, B4, B5, B6]
    assert [rank(B) for B in Bs] == [3] * 6
    assert span_dim(Bs[2:]) == 3 and span_dim(Bs) == 5  # B-span, beta
    # plane rank table: A_k on Q_1, Q_2, W_3, W_4 (first two columns)
    table = [[rank([row[:2] for row in matmul(A, B)])
              for B in (B1, B2, B3, B4)] for A in (A3, A4)]
    assert table == [[2, 2, 2, 1], [2, 2, 1, 2]], table
    # planes from first two columns: combined rank 2 iff equal, 3 iff not
    def combined(Ba, Bb):
        return rank([[Ba[i][0], Ba[i][1], Bb[i][0], Bb[i][1]]
                     for i in range(3)])
    assert combined(B1, B3) == combined(B1, B4) == 3
    assert combined(B2, B3) == combined(B2, B4) == 3  # Q_i != W_k
    expect = 2 if name.startswith("equal") else 3
    assert combined(B1, B2) == expect, (name, combined(B1, B2))
    print(f"{name}: B-span 5, beta OK, plane rank table {table}")

print("ALL PASS: same A package + B-span/plane package admits both")
print("Q_1=Q_2 and Q_1!=Q_2; A-span/alpha/ell alone do not decide.")
print("Block equations (R, L) not imposed; no decomposition claimed.")
