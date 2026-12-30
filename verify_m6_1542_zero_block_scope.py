"""Claim-198 / board >>317 recheck (exact rational arithmetic).

1. Support-pair combinatorics: 6 pairs, 36 ordered pairs (T,U),
   intersection sizes 2/1/0 in 6/24/6 cases.
2. Complementary abstract Delta (as claim-197): rank Delta_SS =
   rank Delta_SJ = rank Delta_JS = 2, rank V_T = rank U_U = 2.
3. Strictness of the weakened hypotheses at abstract level:
   (z_V, z_U) = (2,1) with V-dropping count 1, U-dropping count 0,
   and the symmetric (1,2) example; both idempotent rank-2 Delta.
4. ell A_j = 0 does not force ell = 0: A_j (j in J) is 3x3 but only
   C_j is invertible; explicit rank-2 A_5 with ell A_5 = 0, ell != 0.
5. Case (ii) of claim-197 is not killed by distinct planes alone:
   B_3|_P, B_4|_P injective with distinct image planes, yet
   (B_3+B_4)|_P has rank 1 with image in a line K, and rank-1
   B_5, B_6 with image in K satisfy the beta relation on Z.
   (No A_i / diagonal / cross conditions imposed; consistency at
   this level only.)
6. Type (1,1,1) zero-block locations: T={1,2}, U={2,3} forces
   zero V-blocks inside {3,4} and zero U-blocks inside {1,4}.
"""
from fractions import Fraction as F
from itertools import combinations

def mat(rows):
    return [[F(x) for x in r] for r in rows]

def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]

def rank(A):
    A = [row[:] for row in A]
    if not A or not A[0]:
        return 0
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

# 1. combinatorics
pairs = [set(p) for p in combinations([1, 2, 3, 4], 2)]
assert len(pairs) == 6
from collections import Counter
cnt = Counter(len(t & u) for t in pairs for u in pairs)
assert cnt == Counter({2: 6, 1: 24, 0: 6}), cnt
print("support-pair combinatorics 6/24/6: PASS")

# helpers for abstract Delta, widths S=2 each, J=3 each
def stack(blk, order):
    return [row for s in order for row in blk[s]]

def dropping_count(blk):
    S = [1, 2, 3, 4]
    return sum(1 for i in S
               if rank(stack(blk, [s for s in S if s != i])) < 2)

def zero_count(blk):
    return sum(1 for s in [1, 2, 3, 4] if is_zero(blk[s]))

def check_delta(Vblk, Ublk):
    order = [1, 2, 3, 4, 5, 6]
    V, U = stack(Vblk, order), stack(Ublk, order)
    Ut = [[U[i][j] for i in range(len(U))] for j in range(2)]
    assert mm(Ut, V) == mat([[1, 0], [0, 1]]), "U^T V = I"
    D = mm(V, Ut)
    assert mm(D, D) == D and rank(D) == 2
    return D

I2 = mat([[1, 0], [0, 1]])
E11 = mat([[1, 0], [0, 0]])
Z2 = mat([[0, 0], [0, 0]])
Z3 = mat([[0, 0], [0, 0], [0, 0]])

# 2. complementary abstract Delta: block ranks
Vblk = {1: mat([[1, 0], [0, 0]]), 2: mat([[0, 1], [0, 0]]),
        3: Z2, 4: Z2, 5: mat([[1, 0], [0, 1], [0, 0]]), 6: Z3}
Ublk = {1: Z2, 2: Z2, 3: mat([[1, 0], [0, 0]]),
        4: mat([[0, 1], [0, 0]]), 5: mat([[1, 0], [0, 1], [0, 0]]), 6: Z3}
D = check_delta(Vblk, Ublk)
assert rank(stack(Vblk, [1, 2])) == 2      # rank V_T
assert rank(stack(Ublk, [3, 4])) == 2      # rank U_U
assert rank([row[:8] for row in D[:8]]) == 2          # Delta_SS
assert rank([row[8:] for row in D[:8]]) == 2          # Delta_SJ
assert rank([row[:8] for row in D[8:]]) == 2          # Delta_JS
print("complementary block ranks SS/SJ/JS = 2: PASS")

# 3a. (z_V, z_U) = (2,1), dropping counts (1,0)
Va = {1: I2, 2: E11, 3: Z2, 4: Z2, 5: Z3, 6: Z3}
Ua = {1: I2, 2: Z2, 3: I2, 4: E11, 5: Z3, 6: Z3}
check_delta(Va, Ua)
assert (zero_count(Va), zero_count(Ua)) == (2, 1)
assert (dropping_count(Va), dropping_count(Ua)) == (1, 0)
# 3b. symmetric (1,2), dropping counts (0,1)
Vb = {1: I2, 2: Z2, 3: I2, 4: E11, 5: Z3, 6: Z3}
Ub = {1: I2, 2: E11, 3: Z2, 4: Z2, 5: Z3, 6: Z3}
check_delta(Vb, Ub)
assert (zero_count(Vb), zero_count(Ub)) == (1, 2)
assert (dropping_count(Vb), dropping_count(Ub)) == (0, 1)
print("weakened-hypothesis strictness examples: PASS")

# 4. ell != 0, A_5 rank 2, ell A_5 = 0 (A_j need not be invertible)
ell = mat([[1, 0, 0]])
A5 = mat([[0, 0, 0], [1, 0, 0], [0, 0, 1]])
assert rank(A5) == 2 and is_zero(mm(ell, A5))
print("ell A_j = 0 with ell != 0, rank A_j = 2: PASS")

# 5. case (ii) vs distinct planes, beta relation on Z, K = <y3>
# P = <e1,e2>; B3|_P cols y1,y2; B4|_P cols -y1+y3,-y2; e3 -> 0.
B3 = mat([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
B4 = mat([[-1, 0, 0], [0, -1, 0], [1, 0, 0]])
B5 = mat([[0, 0, 0], [0, 0, 0], [-2, 0, 0]])
B6 = mat([[0, 0, 0], [0, 0, 0], [1, 0, 0]])
Pcols = mat([[1, 0], [0, 1], [0, 0]])
W3, W4 = mm(B3, Pcols), mm(B4, Pcols)
assert rank(W3) == rank(W4) == 2
assert rank([W3[i] + W4[i] for i in range(3)]) == 3   # distinct planes
Ssum = [[B3[i][j] + B4[i][j] for j in range(3)] for i in range(3)]
assert rank(mm(Ssum, Pcols)) == 1                     # (B3+B4)|_P rank 1
assert all(Ssum[i][j] == 0 for i in (0, 1) for j in range(3))  # im in K
assert rank(B5) == rank(B6) == 1
tot = [[B3[i][j] + B4[i][j] + B5[i][j] + B6[i][j]
        for j in range(3)] for i in range(3)]
assert is_zero(tot)                                   # beta relation
print("case (ii) distinct-planes consistency: PASS")

# 6. (1,1,1): T={1,2}, U={2,3}; zero V in S\T={3,4}, zero U in S\U={1,4}
T, U = {1, 2}, {2, 3}
assert {1, 2, 3, 4} - T == {3, 4} and {1, 2, 3, 4} - U == {1, 4}
print("(1,1,1) zero-block locations: PASS")
print("ALL PASS")
