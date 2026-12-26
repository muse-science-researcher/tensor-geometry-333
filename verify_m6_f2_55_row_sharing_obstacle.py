#!/usr/bin/env python3
"""F_5 sanity check for claim-136 (docs/m6-f2-55-row-sharing-obstacle.md).

Checks, exhaustively over F_5:
1. Support-pair census in a 4-set: t,w>=1, t+h,w+h>=2 gives 66 ordered
   pairs (T,U), split (2,2,0):6, (2,1,1)/(1,2,1):12 each,
   (1,1,1):24, (1,1,2):12 (independent check of the thread's >>211).
2. For independent u1,u2 and nonzero m1,m2 in F_5^2, with
   delta(c) = det(u2-c*u1, c*m1-m2), delta is the quadratic
   -det(u2,m2) + (det(u2,m1)+det(u1,m2)) c - det(u1,m1) c^2,
   and its coefficients all vanish iff u_i = lam*m_i (i=1,2) for a
   common lam != 0.  (m1 proportional m2 is then impossible, since
   u1,u2 are independent.)
This is a linear-algebra sanity check; the proof in the doc is
field-independent (characteristic 0 is used only to read a quadratic
vanishing at three points as identically zero).
"""
from itertools import combinations

F = range(5)


def det(a, b):
    return (a[0] * b[1] - a[1] * b[0]) % 5


def sub(a, b):
    return ((a[0] - b[0]) % 5, (a[1] - b[1]) % 5)


def scale(c, a):
    return (c * a[0] % 5, c * a[1] % 5)


# 1. support-pair census
counts = {}
total = 0
subsets = [set(s) for r in range(5) for s in combinations(range(4), r)]
for T in subsets:
    for U in subsets:
        t, w, h = len(T - U), len(U - T), len(T & U)
        if t >= 1 and w >= 1 and t + h >= 2 and w + h >= 2:
            counts[(t, w, h)] = counts.get((t, w, h), 0) + 1
            total += 1
assert total == 66, total
assert counts == {(2, 2, 0): 6, (2, 1, 1): 12, (1, 2, 1): 12,
                  (1, 1, 1): 24, (1, 1, 2): 12}, counts
print("support census 66 OK", counts)

# 2. quadratic obstacle
vecs = [(x, y) for x in F for y in F]
nonzero = [v for v in vecs if v != (0, 0)]
checked = ident_zero = 0
for u1 in nonzero:
    for u2 in nonzero:
        if det(u1, u2) == 0:
            continue
        for m1 in nonzero:
            for m2 in nonzero:
                A = (-det(u2, m2)) % 5
                B = (det(u2, m1) + det(u1, m2)) % 5
                C = (-det(u1, m1)) % 5
                for c in F:
                    lhs = det(sub(u2, scale(c, u1)), sub(scale(c, m1), m2))
                    rhs = (A + B * c + C * c * c) % 5
                    assert lhs == rhs
                coeffs_zero = (A == 0 and B == 0 and C == 0)
                common_lam = any(
                    lam != 0 and u1 == scale(lam, m1) and u2 == scale(lam, m2)
                    for lam in F)
                assert coeffs_zero == common_lam, (u1, u2, m1, m2)
                checked += 1
                ident_zero += coeffs_zero
print(f"quadratic obstacle {checked} instances, "
      f"identically zero {ident_zero}, OK")
print("PASS")
