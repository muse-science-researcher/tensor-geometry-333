"""Claim-197 sanity checks (exact rational arithmetic).

1. Explicit A_i, B_i, C_i (i=1..6) satisfying the translated
   complementary-case block conditions among the six high terms:
   diagonal R_s A_s B_s L_s = I on S={1,2,3,4} (T={1,2}, U={3,4}),
   row-U and col-T Delta block vanishings, (J1) im(A_j B_k) in D_k,
   (J2) A_i B_j|_{P_i} = 0, distinct im(B_k|_P), ell A_j = 0,
   B_j z_0 = 0, T x U block rank 2.
   This example does NOT satisfy the alpha/beta relations or (5,5)
   span conditions and is not a decomposition.
2. Abstract Delta = V U^T with V_U = 0, U_T = 0, idempotent of
   rank 2, idempotence carried by J alone, S x S block supported
   on T rows x U columns of rank 2.
"""
from fractions import Fraction as F

def mat(rows):
    return [[F(x) for x in r] for r in rows]

def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]

def rank(A):
    A = [row[:] for row in A]
    r = 0
    for c in range(len(A[0])):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r

def is_zero(A):
    return all(x == 0 for row in A for x in row)

# Coordinates: X = <f1,f2,f3>, Y = <y1,y2,y3>, Z = <e1,e2,e3>.
# C1: ker f1, P1=<e1,e2>; C2: ker f1, P2=<e1,e3>;
# C3: ker f2, P=<e2,e3>;  C4: ker f3, P=<e2,e3>; C5=C6=I.
# L_s: basis of P_s as columns in Z; R_s: quotient coords X/D_s.
L = {1: mat([[1, 0], [0, 1], [0, 0]]),
     2: mat([[1, 0], [0, 0], [0, 1]]),
     3: mat([[0, 0], [1, 0], [0, 1]]),
     4: mat([[0, 0], [1, 0], [0, 1]]),
     5: mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
     6: mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]])}
R = {1: mat([[0, 1, 0], [0, 0, 1]]),          # mod f1, basis f2,f3
     2: mat([[0, 1, 0], [0, 0, 1]]),
     3: mat([[1, 0, 0], [0, 0, 1]]),          # mod f2, basis f1,f3
     4: mat([[1, 0, 0], [0, 1, 0]]),          # mod f3, basis f1,f2
     5: mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
     6: mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]])}
# A_i: Y -> X (columns = images of y1,y2,y3)
A = {1: mat([[0, 0, 0], [0, 1, 0], [0, 0, 1]]),   # ker y1
     2: mat([[0, 0, 0], [1, 0, 0], [0, 0, 1]]),   # ker y2
     3: mat([[1, 0, 0], [0, 0, 0], [0, 1, 0]]),
     4: mat([[0, 0, 1], [0, 1, 0], [0, 0, 0]]),
     5: mat([[0, 0, 0], [1, 0, 0], [0, 0, 1]]),
     6: mat([[0, 0, 0], [2, 0, 0], [0, 0, -1]])}
# B_i: Z -> Y (columns = images of e1,e2,e3)
B = {1: mat([[0, 0, 0], [1, 0, 1], [0, 1, 0]]),
     2: mat([[1, 1, 0], [0, 0, 0], [0, 0, 1]]),
     3: mat([[0, 1, 0], [0, 0, 1], [0, 0, 0]]),
     4: mat([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
     5: mat([[0, 1, 0], [0, 0, 1], [0, 0, 0]]),
     6: mat([[0, 2, 0], [0, 0, -1], [0, 0, 0]])}

T, U, J, S = [1, 2], [3, 4], [5, 6], [1, 2, 3, 4]

def delta(s, t):
    blk = mm(mm(R[s], mm(A[t], B[s])), L[t])
    if s == t:
        n = len(blk)
        blk = [[(F(1) if i == j else F(0)) - blk[i][j]
                for j in range(n)] for i in range(n)]
    else:
        blk = [[-x for x in row] for row in blk]
    return blk

# diagonal on S: R_s A_s B_s L_s = I  <=>  Delta_{s,s} = 0
for s in S:
    assert is_zero(delta(s, s)), f"diagonal {s}"
    assert rank(mm(A[s], mm(B[s], L[s]))) == 2
# row U and col T vanishings among the six high terms
for k in U:
    for t in range(1, 7):
        assert is_zero(delta(k, t)), f"row U {k} {t}"
for i in T:
    for s in range(1, 7):
        assert is_zero(delta(s, i)), f"col T {s} {i}"
# (J1) R_k A_j B_k = 0 on all of Z; (J2) A_i B_j L_i = 0
for k in U:
    for j in J:
        assert is_zero(mm(R[k], mm(A[j], B[k])))
for i in T:
    for j in J:
        assert is_zero(mm(A[i], mm(B[j], L[i])))
# distinct planes im(B_k|_P), k in U (columns of B_k L_k)
planes = []
for k in U:
    M = mm(B[k], L[k])
    assert rank(M) == 2
    planes.append(M)
both = [planes[0][i] + planes[1][i] for i in range(3)]
assert rank(both) == 3, "im(B_3|_P) and im(B_4|_P) must span Y"
# ell = f1^* annihilates D_3=<f2>, D_4=<f3>; ell A_j = 0
ell = mat([[1, 0, 0]])
for j in J:
    assert is_zero(mm(ell, A[j]))
    assert rank(B[j]) <= 2
    # B_j z_0 = 0 with z_0 = e1 (first column of B_j)
    assert all(B[j][i][0] == 0 for i in range(3))
# T x U block rank 2
tu = []
for i in T:
    row = []
    for k in U:
        row.append(delta(i, k))
    tu.append([row[0][r] + row[1][r] for r in range(2)])
tu_flat = tu[0] + tu[1]
assert rank(tu_flat) == 2, f"T x U rank {rank(tu_flat)}"
print("explicit six-term example: PASS")

# Abstract Delta: widths S=2x4, J=3x2 (total 14)
# V_T rank-1 distinct lines, V_U = 0, V_J = [I;0]; U_T = 0,
# U_U rank-1 distinct lines, U_J = [I;0].
Vblk = {1: mat([[1, 0], [0, 0]]), 2: mat([[0, 1], [0, 0]]),
        3: mat([[0, 0], [0, 0]]), 4: mat([[0, 0], [0, 0]]),
        5: mat([[1, 0], [0, 1], [0, 0]]), 6: mat([[0, 0], [0, 0], [0, 0]])}
Ublk = {1: mat([[0, 0], [0, 0]]), 2: mat([[0, 0], [0, 0]]),
        3: mat([[1, 0], [0, 0]]), 4: mat([[0, 1], [0, 0]]),
        5: mat([[1, 0], [0, 1], [0, 0]]), 6: mat([[0, 0], [0, 0], [0, 0]])}
order = [1, 2, 3, 4, 5, 6]
V = [row for s in order for row in Vblk[s]]
Uu = [row for s in order for row in Ublk[s]]
Ut = [[Uu[i][j] for i in range(len(Uu))] for j in range(2)]
UtV = mm(Ut, V)
assert UtV == mat([[1, 0], [0, 1]]), "U^T V = I"
# idempotence carried by J alone
jpart = [[F(0), F(0)], [F(0), F(0)]]
for j in J:
    UjT = [[Ublk[j][i][c] for i in range(len(Ublk[j]))] for c in range(2)]
    prod = mm(UjT, Vblk[j])
    jpart = [[jpart[a][b] + prod[a][b] for b in range(2)] for a in range(2)]
assert jpart == mat([[1, 0], [0, 1]])
Delta = mm(V, Ut)
assert mm(Delta, Delta) == Delta and rank(Delta) == 2
# S x S block: only T rows x U cols, rank 2
ss = [row[:8] for row in Delta[:8]]
assert rank(ss) == 2
for r in range(8):
    for c in range(8):
        if r // 2 in (2, 3) or c // 2 in (0, 1):  # U rows, T cols
            assert ss[r][c] == 0
print("abstract Delta: PASS")
print("ALL PASS")
