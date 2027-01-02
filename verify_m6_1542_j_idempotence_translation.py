"""claim-233: J-idempotence translation, both-zero pattern.

Checks, exact rational arithmetic:
1. Abstract 29-width Delta = V U^T, idempotent rank 2, supports
   V_U = 0, U_T = 0, V_T / U_U blocks invertible, V_J / U_J rank 2,
   but sum_J U_j^T V_j = I - G with G != 0 (rank-1 summands), for
   several G including G = I. So claim-197 item 4 as stated for the
   full Delta is incomplete.
2. Explicit S-block model (both-zero pattern) satisfying diagonal,
   within-T, within-U, invertible cross blocks, rank X = 2 for the
   T x U block matrix, W_3 != W_4, D_3 != D_4, in which the
   j-independent linear map
     F(B) = A_3 B L_3 (R_1 A_3 B_1 L_3)^{-1}
          - A_4 B L_4 (R_1 A_4 B_1 L_4)^{-1}
   restricted to the (J2) space (basis B^(1,0), B^(0,1)) has rank 2.
   Hence F|_{J2} = 0 is not an identity from the S block conditions.
   Alpha/beta spans, J terms and rank-1 terms are not imposed.
3. (J1) solution space for A_j has dimension 2 for generic
   W_3, W_4, D_3, D_4.
"""
import sympy as sp

# ---- 1. abstract Delta, widths: 15 rank-1, T={1,2}, U={3,4}, J={5,6}
def abstract(G):
    G = sp.Matrix(G)
    Vblk, Ublk = {}, {}
    for i in (1, 2):
        Vblk[i] = sp.eye(2); Ublk[i] = sp.zeros(2, 2)
    for k in (3, 4):
        Vblk[k] = sp.zeros(2, 2); Ublk[k] = sp.eye(2)
    Vblk[5] = sp.Matrix([[1, 0], [0, 1], [0, 0]])
    Vblk[6] = sp.Matrix([[1, 0], [0, 0], [0, 1]])
    # U_J^T V_J = I - G, both U_5, U_6 nonzero, rank U_J = 2
    Ublk[6] = sp.Matrix([[0, 0], [0, 0], [0, 1]])
    top = ((sp.eye(2) - G) - Ublk[6].T * Vblk[6]).T  # U5^T V5 = top^T
    Ublk[5] = sp.Matrix.vstack(top, sp.Matrix([[1, 1]]))
    # rank-1 terms: two of them realise G, rest zero
    Vr = [sp.zeros(1, 2) for _ in range(15)]
    Ur = [sp.zeros(1, 2) for _ in range(15)]
    Ur[0] = sp.Matrix([[1, 0]]); Vr[0] = G[0, :]
    Ur[1] = sp.Matrix([[0, 1]]); Vr[1] = G[1, :]
    order = list(range(15))
    V = sp.Matrix.vstack(*(Vr + [Vblk[s] for s in (1, 2, 3, 4, 5, 6)]))
    U = sp.Matrix.vstack(*(Ur + [Ublk[s] for s in (1, 2, 3, 4, 5, 6)]))
    assert V.shape == (29, 2) and U.shape == (29, 2)
    assert U.T * V == sp.eye(2)
    Delta = V * U.T
    assert Delta * Delta == Delta and Delta.rank() == 2
    sumJ = sum((Ublk[j].T * Vblk[j] for j in (5, 6)), sp.zeros(2, 2))
    assert sumJ == sp.eye(2) - G
    assert sp.Matrix.vstack(Vblk[5], Vblk[6]).rank() == 2
    assert sp.Matrix.vstack(Ublk[5], Ublk[6]).rank() == 2
    # row U zero, col T zero in Delta blocks
    rows = {}
    pos = 15
    for s, w in ((1, 2), (2, 2), (3, 2), (4, 2), (5, 3), (6, 3)):
        rows[s] = (pos, pos + w); pos += w
    for k in (3, 4):
        a, b = rows[k]
        assert Delta[a:b, :] == sp.zeros(2, 29)
    for i in (1, 2):
        a, b = rows[i]
        assert Delta[:, a:b] == sp.zeros(29, 2)
    return sumJ

for G in ([[1, 0], [0, 1]], [[1, 2], [0, -1]], [[0, 1], [1, 0]]):
    s = abstract(G)
    print('G =', G, 'sum_J =', s.tolist())
print('abstract Delta: PASS (sum_J != I when G != 0)')

# ---- 2. explicit S-block model, both-zero pattern
# z0=e1, P1=span(e1,e2), P2=span(e1,e3), B1z0=f1, B2z0=f3
B1 = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
B2 = sp.Matrix([[0, 0, 0], [0, 0, 1], [1, 0, 0]])
A1 = sp.Matrix([[0, 0, 0], [1, 0, 0], [0, 1, 0]])   # ker = K f3 = K B2 z0
A2 = sp.Matrix([[0, 0, 0], [0, 1, 0], [0, 0, 1]])   # ker = K f1 = K B1 z0
R = sp.Matrix([[0, 1, 0], [0, 0, 1]])                # R1, ker = D = K g1
R2 = sp.Matrix([[0, 0, 1], [0, 1, 0]])               # R2, same ker D
L1 = sp.Matrix([[1, 0], [0, 1], [0, 0]])
L2 = sp.Matrix([[1, 0], [0, 0], [0, 1]])
L = sp.Matrix([[-1, 0], [-2, -1], [2, 1]])          # L3 = L4 = L, im = P
A3 = sp.Matrix([[4, -2, 0], [0, 1, 1], [2, -2, -1]])
A4 = sp.Matrix([[-1, 1, -1],
                [sp.Rational(-9, 2), sp.Rational(1, 2), sp.Rational(-5, 2)],
                [-5, -1, -2]])
W3 = sp.Matrix([[0, -1], [-1, 1], [-2, 2]])
W4 = sp.Matrix([[sp.Rational(-1, 2), -1], [-1, 1], [1, -1]])
# B3 L = W3, B4 L = W4, B3 z0 = t, B4 z0 = -t != 0
# z0 = e1 lies in P in this model, so B3 z0, B4 z0 are determined by
# B3|P, B4|P; beta relation is not imposed (see doc caveats).
basis = sp.Matrix.hstack(L, sp.Matrix([0, 1, 0]))
B3 = sp.Matrix.hstack(W3, sp.Matrix([1, 2, 3])) * basis.inv()
B4 = sp.Matrix.hstack(W4, sp.Matrix([3, 1, 2])) * basis.inv()
assert B3 * L == W3 and B4 * L == W4
# R3: ker = D3 = im(A4 W3) line, R3 A3 W3 = I; R4 symmetric
def make_R(Ak, Wk, Dline):
    M = sp.Matrix.hstack(Ak * Wk, Dline)
    assert M.det() != 0
    return M.inv()[:2, :]
D3 = A4 * W3; D4 = A3 * W4
assert D3.rank() == 1 and D4.rank() == 1
assert sp.Matrix.hstack(D3, D4).rank() == 2          # D3 != D4
R3 = make_R(A3, W3, D3[:, 0] if D3[:, 0] != sp.zeros(3, 1) else D3[:, 1])
R4 = make_R(A4, W4, D4[:, 0] if D4[:, 0] != sp.zeros(3, 1) else D4[:, 1])
# diagonal blocks
assert R * A1 * B1 * L1 == sp.eye(2) and R2 * A2 * B2 * L2 == sp.eye(2)
assert R3 * A3 * B3 * L == sp.eye(2) and R4 * A4 * B4 * L == sp.eye(2)
# within-T (both-zero): A1 B2|P1 = 0, A2 B1|P2 = 0
assert A1 * B2 * L1 == sp.zeros(3, 2) and A2 * B1 * L2 == sp.zeros(3, 2)
# within-U: im(A4 B3|P) subset D3, im(A3 B4|P) subset D4
assert R3 * A4 * B3 * L == sp.zeros(2, 2)
assert R4 * A3 * B4 * L == sp.zeros(2, 2)
# cross blocks invertible, T x U block matrix rank 2
X13, X14 = R * A3 * B1 * L, R * A4 * B1 * L
X23, X24 = R2 * A3 * B2 * L, R2 * A4 * B2 * L
for X in (X13, X14, X23, X24):
    assert X.det() != 0
X = sp.Matrix.vstack(sp.Matrix.hstack(X13, X14), sp.Matrix.hstack(X23, X24))
assert X.rank() == 2
# A3, A4 rank 2, kernels avoid Q1=span(f1,f2), Q2=span(f2,f3)
for A in (A3, A4):
    assert A.rank() == 2
    ker = A.nullspace()[0]
    assert ker[2] != 0 and ker[0] != 0
assert W3.rank() == W4.rank() == 2
assert sp.Matrix.hstack(W3, W4).rank() == 3          # W3 != W4
# F on (J2) basis: B^(1,0): e2 -> f3; B^(0,1): e3 -> f1; B z0 = 0
def F(B):
    return A3 * B * L * X13.inv() - A4 * B * L * X14.inv()
Ba = sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 1, 0]])
Bb = sp.Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]])
# (J2): A1 B|P1 = 0 and A2 B|P2 = 0 for both basis elements
for B in (Ba, Bb):
    assert A1 * B * L1 == sp.zeros(3, 2) and A2 * B * L2 == sp.zeros(3, 2)
    assert B[:, 0] == sp.zeros(3, 1)
Fa, Fb = F(Ba), F(Bb)
rankF = sp.Matrix.hstack(Fa.reshape(6, 1), Fb.reshape(6, 1)).rank()
print('F(B^(1,0)) =', Fa.tolist())
print('F(B^(0,1)) =', Fb.tolist())
print('rank F|J2 =', rankF)
assert rankF == 2
# S-consistency is only R F(B2) = 0, not F(B2) = 0
assert R * F(B2) == sp.zeros(2, 2) and F(B2) != sp.zeros(3, 2)
print('S-block model: PASS')

# ---- 3. (J1) space dimension 2 (generic W3, W4, D3, D4)
# W3=span(e1,e2), W4=span(e1,e3) in Y; D3=K f1, D4=K f2 in X
vars = sp.symbols('a0:9'); A = sp.Matrix(3, 3, vars)
eqs = []
for j in (0, 1):            # A(W3) subset D3: rows 2,3 of cols 1,2 vanish
    for i in (1, 2):
        eqs.append(A[i, j])
for j in (0, 2):            # A(W4) subset D4: rows 1,3 of cols 1,3 vanish
    for i in (0, 2):
        eqs.append(A[i, j])
M, _ = sp.linear_eq_to_matrix(eqs, vars)
assert len(M.nullspace()) == 2
print('(J1) space dim 2: PASS')
print('ALL PASS')
