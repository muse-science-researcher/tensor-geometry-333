"""Claim-159 checks: endpoints k=0,1 / rho=0, claim-158 counting table,
and dimension of the normal-form III common-point branch.

Exact rational arithmetic (SymPy).  This checks the algebraic facts used
in docs/r22-1750-endpoints-branch-dimension.md; it is not a formal proof.
"""
from fractions import Fraction

import sympy as sp

# --- 1. Endpoints are outside the normal-form domain (claim-154) -------
# Diagonal determinants [A_i B_i L_i | d_i] (pairs doc, section 4):
#   -m,  k*n,  rho*t^2*(a'-b')*(k-1)  [II]  /  (k-1)*(u-v)  [III],  l,  -h*k
# with m,n,l,h all nonzero.  k = b/a with a,b nonzero, so k != 0 already
# at the definition; k = 1 and (II) rho = 0 kill the middle determinant,
# i.e. the 5 terms do not satisfy the local equations there.
k, rho, m, n, l, h, t, ap, bp, u, v = sp.symbols("k rho m n l h t ap bp u v")
det_ii = [-m, k * n, rho * t**2 * (ap - bp) * (k - 1), l, -h * k]
det_iii = [-m, k * n, (k - 1) * (u - v), l, -h * k]
assert det_ii[1].subs(k, 0) == 0 and det_ii[4].subs(k, 0) == 0
assert det_iii[1].subs(k, 0) == 0 and det_iii[4].subs(k, 0) == 0
assert det_ii[2].subs(k, 1) == 0 and det_iii[2].subs(k, 1) == 0
assert det_ii[2].subs(rho, 0) == 0
print("endpoints: k=0 kills det2/det5, k=1 kills det3, rho=0 kills det3 (II)")

# --- 2. Claim-158 counting table ---------------------------------------
# Candidate points off the coordinate points: 12 ordinary intersections
# (kernel dim 1) + 1 common point (kernel dim 3) + 8 singles (kernel
# dim 1, killed only by the line factor).  Distinct points: 21.
assert 12 + 1 + 8 == 21
# Line bound: Bezout degree sum 3+3+2+2=10, singles on a line <= 3,
# intersections consume 2 each: floor((10+3)/2) = 6 distinct points.
assert (10 + 3) // 2 == 6
# Totals by number of nonzero entries among xi_1, xi_2:
# (coordinate cap, line distinct cap, multiplicity + off-line addition)
table = {2: (6, 6, 3), 1: (7, 4, 3), 0: (8, 2, 3)}
totals = {s: sum(row) for s, row in table.items()}
assert totals == {2: 15, 1: 14, 0: 13}, totals
assert all(total < 16 for total in totals.values())
print("counting: 21 candidate points; totals 15/14/13 < 16")

# --- 3. Common-point branch has dimension 8 ----------------------------
# Drawn coefficients of claim-158; Q, W from H=I=0, k from F=0.
mm, nn, ll, hh, a, b, c, d = 11, 24, 31, 42, 3, 32, 1, 34
Q = Fraction((c - d) * mm - (a - b) * ll, (c - d) * nn - (a - b) * hh)
W = Fraction((b - a) * Q, mm - nn * Q)
assert Q == Fraction(268, 213) and W == Fraction(-268, 141)
kk = (1 + Q) * (Fraction(1, 1) / (b + nn * W) + Q / (c * Q + ll * W)) - Q
assert kk == Fraction(-216309019, 146816640)

q, w, kv = sp.symbols("q w kv")
A = a * q + mm * w
B = b + nn * w
C = c * q + ll * w
D = d + hh * w
F = (1 + q) * (C + q * B) - (kv + q) * B * C
G = (1 + q) * (A + q * D) - (kv + q) * A * D
H = A - q * B
I = C - q * D
pt = {q: sp.Rational(Q.numerator, Q.denominator),
      w: sp.Rational(W.numerator, W.denominator),
      kv: sp.Rational(kk.numerator, kk.denominator)}
for name, expr in [("F", F), ("G", G), ("H", H), ("I", I)]:
    assert sp.simplify(expr.subs(pt)) == 0, name
# Jacobian of (H, I, F) w.r.t. (q, w, k) at the drawn point: nonzero,
# so (Q, W, k) are locally analytic/rational functions of the 8
# coefficients; the branch is a graph over an open set in coefficient
# space, hence 8-dimensional.  G=0 then follows from H=I=F=0 via
# alpha=beta, gamma=delta (claim-157 section 3.1), checked above at
# the point and proved in the doc.
jac = sp.Matrix([[sp.diff(e, var) for var in (q, w, kv)] for e in (H, I, F)])
det = sp.simplify(jac.det().subs(pt))
assert det != 0
print(f"branch: F=G=H=I=0 at drawn point; det d(H,I,F)/d(q,w,k) = {det} != 0")
print("PASS")
