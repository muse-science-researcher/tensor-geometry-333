"""Claim-210 checks: board >>339 correction to claim-208, and when
D = ker R_1 = ker R_2 is pinned by T-internal blocks.
Exact rational arithmetic (fractions)."""
from fractions import Fraction as F

def mat(rows): return [[F(x) for x in r] for r in rows]
def mul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]
def rank(A):
    A = [row[:] for row in A]; r = 0
    for c in range(len(A[0])):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                A[i] = [x - A[i][c]*y for x, y in zip(A[i], A[r])]
        r += 1
    return r

# --- >>339 example: F_3(x,y)=(x,y,0), F_4(x,y)=(x,0,y) ---
F3 = mat([[1,0],[0,1],[0,0]])
F4 = mat([[1,0],[0,0],[0,1]])
# R_1 with kernel D=span(0,1,1): R(x,y,z)=(x, y-z); D=span(0,1,-1): R=(x,y+z)
for R, expect, name in [
    (mat([[1,0,0],[0,1,-1]]), mat([[1,0],[0,-1]]), "D=span(0,1,1)"),
    (mat([[1,0,0],[0,1,1]]),  mat([[1,0],[0,1]]),  "D=span(0,1,-1)"),
]:
    X3, X4 = mul(R, F3), mul(R, F4)
    # X4^{-1} X3 via solving: X4 is diag(1,+-1) here, inverse = itself
    rel = mul(X4, X3)  # X4^{-1}=X4 since diag(1,+-1)
    assert mul(X4, X4) == mat([[1,0],[0,1]])
    assert rel == expect, (name, rel)
    print(name, "X4^-1 X3 =", [[str(x) for x in row] for row in rel], "OK")

# Same F_3,F_4, different D gives different relative conjugator:
# R_1 does NOT cancel. Projection form: X4^-1X3 = F4^{-1} proj_{im F4 along D} F3.
# proj onto xz-plane along (0,1,1): (x,y,z)->(x,0,z-y); along (0,1,-1): (x,y,z)->(x,0,z+y)
for proj, expect in [
    (mat([[1,0,0],[0,0,0],[0,-1,1]]), mat([[1,0],[0,-1]])),
    (mat([[1,0,0],[0,0,0],[0,1,1]]),  mat([[1,0],[0,1]])),
]:
    # F4^{-1}: xz-plane -> (x,z); as matrix [[1,0,0],[0,0,1]] on im F4
    rel = mul(mat([[1,0,0],[0,0,1]]), mul(proj, F3))
    assert rel == expect
print("projection formula OK")

# --- Both-zero T-internal case is rigid but not vacuous at block level ---
# P_1 = span(e1,e2) (columns), B_2 rank 2, ker B_2 = span(e2) in P_1,
# im(B_2|P_1) = span(e1) = ker A_1, A_1 rank 2. Then A_1 B_2|P_1 = 0.
P1 = mat([[1,0],[0,1],[0,0]])
B2 = mat([[1,0,0],[0,0,0],[0,0,1]])
A1 = mat([[0,0,0],[0,1,0],[0,0,1]])
assert rank(A1) == 2 and rank(B2) == 2
assert mul(A1, mul(B2, P1)) == mat([[0,0],[0,0],[0,0]])
assert rank(mul(B2, P1)) == 1  # im is a line, killed by A_1
print("both-zero rigid block example OK (rank A_1=rank B_2=2, ker A_1=im B_2|P_1)")

# Dimension logic used in the proof (integers):
# rank B_i>=2 => dim ker B_i<=1 => dim im(B_s|P_i)>=1 (P_i plane);
# rank A_i>=2 => dim ker A_i<=1; A_i B_s|P_i=0 forces equality throughout.
for rB in (2, 3):
    for rA in (2, 3):
        dim_im_min = 2 - (3 - rB)
        dim_kerA = 3 - rA
        feasible_zero = dim_im_min <= dim_kerA
        print(f"rankA={rA} rankB={rB}: dim im(B|P_i)>={dim_im_min}, "
              f"dim ker A={dim_kerA}, zero possible only if ranks 2,2: {feasible_zero}")
        assert feasible_zero == (rA == 2 and rB == 2)
print("ALL PASS")
