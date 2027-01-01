#!/usr/bin/env python3
"""claim-223 sanity checks (board >>362, re-verified).

Configuration: (15,4,2) equality case, (5,5) branch, support (2,2,0),
both-sides branch-A z=2 overlap. T={1,2}, U={3,4}, J={5,6},
P1 cap P2 = K z0, (J2) A_i B_j|_{P_i} = 0 for i in T, j in J.

Checks, in the model P1=span(e1,e2), P2=span(e1,e3), z0=e1:
(1) mixed pattern (rank A1=3, A2 rank 2, ker A2 = K f1 = K B1 z0):
    the (J2) solution space for a J-column B is 1-dimensional,
    spanned by R = f1 (x) phi1 with phi1 = e3^* (vanishes on P1).
    Enumerated over F2, F3 and computed by exact rational nullspace.
(2) both-zero pattern (ker A1 = K f2, ker A2 = K f1):
    (J2) solution space is exactly 2-dimensional (F2: 4, F3: 9).
(3) span bookkeeping: with beta the unique relation among B1..B6,
    beta_1=beta_2=0, beta_3,beta_4 != 0, one has
    dim span{B3,B4,B5,B6} = 3; but in the mixed pattern
    B5,B6 in K R and beta gives B4 in span{B3,R}, so
    span{B3,B4,B5,B6} subset span{B3,R}, dim <= 2. Contradiction.
    Checked on random rational data satisfying the mixed constraints
    plus a beta relation: the resulting six B's always have a second
    independent relation (span dim <= 4), i.e. the (5,5) B-span
    condition cannot hold.
"""
import itertools
import random
from fractions import Fraction

def matvec(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]

def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]

def rank_frac(rows):
    M = [[Fraction(x) for x in r] for r in rows if any(r)]
    r = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def nullspace_dim_frac(rows, ncols):
    return ncols - rank_frac(rows)

# P1 = span(e1,e2) -> columns 0,1 ; P2 = span(e1,e3) -> columns 0,2
# (J2) A_i B|_{P_i}=0 : A_i times the two indicated columns of B = 0.
def j2_rows(A1, A2):
    rows = []
    for A, cols in ((A1, (0, 1)), (A2, (0, 2))):
        for c in cols:
            for i in range(3):
                row = [0] * 9
                for k in range(3):
                    row[k * 3 + c] = A[i][k]  # B entries row-major: B[k][c]
                rows.append(row)
    return rows

I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
# mixed: A1 = I (rank 3), A2 rank 2 with ker A2 = K f1
A2_mixed = [[0, 0, 0], [0, 1, 0], [0, 0, 1]]
# both-zero: ker A1 = K f2, ker A2 = K f1
A1_bz = [[1, 0, 0], [0, 0, 0], [0, 0, 1]]
A2_bz = A2_mixed

assert nullspace_dim_frac(j2_rows(I3, A2_mixed), 9) == 1, "mixed sol dim"
assert nullspace_dim_frac(j2_rows(A1_bz, A2_bz), 9) == 2, "both-zero sol dim"
print("rational nullspace dims: mixed=1, both-zero=2  OK")

# finite-field enumeration, all 3x3 matrices
for q, want_mixed, want_bz in ((2, 2, 4), (3, 3, 9)):
    cnt_m = cnt_b = 0
    for entries in itertools.product(range(q), repeat=9):
        B = [list(entries[0:3]), list(entries[3:6]), list(entries[6:9])]
        def ok(A1, A2):
            for A, cols in ((A1, (0, 1)), (A2, (0, 2))):
                AB = matmul(A, B)
                for c in cols:
                    if any(AB[i][c] % q for i in range(3)):
                        return False
            return True
        if ok(I3, A2_mixed):
            cnt_m += 1
        if ok(A1_bz, A2_bz):
            cnt_b += 1
    assert cnt_m == want_mixed and cnt_b == want_bz, (q, cnt_m, cnt_b)
    print(f"F{q} enumeration: mixed solutions={cnt_m}, both-zero={cnt_b}  OK")

# span bookkeeping on random rational data in the mixed pattern:
# B5 = s R, B6 = t R (R = f1 (x) e3^*), B3 arbitrary, B4 from beta
# with beta = (0,0,b3,b4,b5,b6), b3,b4 != 0; B1,B2 arbitrary.
# Then span{B3,B4,B5,B6} <= 2 and span{B1..B6} <= 4 < 5 always.
rng = random.Random(20270102)
R = [[0, 0, 1], [0, 0, 0], [0, 0, 0]]
for trial in range(200):
    B3 = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
    s, t = rng.randint(-3, 3), rng.randint(-3, 3)
    B5 = [[s * R[i][j] for j in range(3)] for i in range(3)]
    B6 = [[t * R[i][j] for j in range(3)] for i in range(3)]
    b3, b4, b5, b6 = (rng.choice([-2, -1, 1, 2]), rng.choice([-2, -1, 1, 2]),
                      rng.randint(-2, 2), rng.randint(-2, 2))
    B4 = [[Fraction(-(b3 * B3[i][j] + b5 * B5[i][j] + b6 * B6[i][j]), b4)
           for j in range(3)] for i in range(3)]
    B1 = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
    B2 = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
    flat = lambda B: [B[i][j] for i in range(3) for j in range(3)]
    assert rank_frac([flat(B3), flat(B4), flat(B5), flat(B6)]) <= 2
    assert rank_frac([flat(B) for B in (B1, B2, B3, B4, B5, B6)]) <= 4
print("random mixed+beta data: span{B3..B6}<=2, span{B1..B6}<=4 always  OK")
print("ALL PASS")
