"""claim-132 check: classification of the two alternatives in
docs/m6-f2-55.md equation (9), for r=21, m=6, f=2, (5,5),
(t,w,h)=(2,1,1), u=13.

Right alternative: with Delta = V F and the basis of im(Delta) chosen
so the second row of F is b (the left-kernel generator), write
F_k|_P = [f_k; b_k] as linear forms on the 2-dim plane P.
det[F_3 z, F_k z] = 0 for all z is the quadratic-form identity
f_3 b_k = b_3 f_k, with b_3 != 0.  Claim: either
  (i)  f_3 = c b_3 and f_k = c b_k, or
  (ii) f_3 not proportional to b_3, b_k = lam b_3, f_k = lam f_3.
Checked exhaustively over F_5 for all (f_3,b_3,f_k,b_k), b_3 != 0.

Left alternative: Phi_i = G_i V_i (2x2), det[r Phi_1; r Phi_2] = 0
for all rows r.  Claim: Phi_1 = 0, or Phi_2 = c Phi_1, or
(rank Phi_1 = 1 and rowspace Phi_2 subset rowspace Phi_1).
Checked exhaustively over F_5 for all pairs (Phi_1, Phi_2).

Finite-field exhaustion is a sanity check of the linear algebra;
the proof in docs/m6-f2-55-eq9.md is field-independent (char 0
setting of claim-129).  This script does not verify claim-129.
"""
from itertools import product

P = 5
forms = list(product(range(P), repeat=2))  # linear forms on K^2


def prod_coeffs(p, q):
    return (p[0] * q[0] % P, (p[0] * q[1] + p[1] * q[0]) % P,
            p[1] * q[1] % P)


def proportional(p, q):
    return p[0] * q[1] % P == p[1] * q[0] % P


def scale(c, p):
    return (c * p[0] % P, c * p[1] % P)


# --- right alternative, exhaustive over F_5 ---
n_right = 0
for b3 in forms:
    if b3 == (0, 0):
        continue
    for f3 in forms:
        for bk in forms:
            for fk in forms:
                if prod_coeffs(f3, bk) != prod_coeffs(b3, fk):
                    continue
                n_right += 1
                if proportional(f3, b3):
                    # case (i): f3 = c b3 forces fk = c bk
                    c = next(c for c in range(P) if scale(c, b3) == f3)
                    assert fk == scale(c, bk), (f3, b3, fk, bk)
                else:
                    # case (ii): bk = lam b3, fk = lam f3
                    assert proportional(bk, b3), (f3, b3, fk, bk)
                    lam = next(c for c in range(P) if scale(c, b3) == bk)
                    assert fk == scale(lam, f3), (f3, b3, fk, bk)
print(f"right alternative: {n_right} F_5 instances, dichotomy holds")

# --- left alternative, exhaustive over F_5 ---
mats = list(product(range(P), repeat=4))  # row-major 2x2


def rows(m):
    return [(m[0], m[1]), (m[2], m[3])]


def rank(m):
    r = rows(m)
    if m == (0, 0, 0, 0):
        return 0
    return 1 if proportional(r[0], r[1]) else 2


def rowspace(m):
    return {tuple((a * m[0] + b * m[2]) % P for _ in [0]) +
            ((a * m[1] + b * m[3]) % P,) for a in range(P) for b in range(P)}


def apply_row(r, m):
    return ((r[0] * m[0] + r[1] * m[2]) % P,
            (r[0] * m[1] + r[1] * m[3]) % P)


n_left = 0
for phi1 in mats:
    rs1 = rowspace(phi1)
    for phi2 in mats:
        if any(not proportional(apply_row(r, phi1), apply_row(r, phi2))
               for r in forms):
            continue
        n_left += 1
        ok = (phi1 == (0, 0, 0, 0)
              or any(tuple(c * x % P for x in phi1) == phi2
                     for c in range(P))
              or (rank(phi1) == 1 and rowspace(phi2) <= rs1))
        assert ok, (phi1, phi2)
print(f"left alternative: {n_left} F_5 instances, classification holds")
print("PASS")
