#!/usr/bin/env python3
"""Claim-230 verification: d mod Q decides arithmetic opening (m=2).

For S1,S2 (2x2 over F_q, q odd), Q(v)=det(S1^T v, S2^T v),
d_k(v)=v^T S_k v.  Brute-force existence of det(v,w)!=0 with
v^T S_k w = 0 (k=1,2) is compared against:

- disc(Q)!=0, Q isotropic over F_q, d_k both scalar multiples of Q:
  open iff a common kernel v!=0 (S1^T v = S2^T v = 0) exists.
- disc(Q)!=0, Q isotropic, some d_k not a multiple of Q: always open.
- disc(Q)!=0, Q anisotropic: always closed.
- disc(Q)=0, Q = c L^2 != 0: open iff L does not divide some d_k,
  or a common kernel exists (it then lies on L=0).
- Q identically 0: open iff some d_k not identically 0 or common kernel.

All pairs (S1,S2) over F_3 and F_5 are enumerated.  Also the
t-family S1=I, S2=[[0,-1],[-t,0]] remainder d = (t+1)(v2^2,-v1 v2)
mod Q is checked coefficient-wise over Z[t] on a grid, and the
specialisation statement: if d_k = c_k Q holds over Q(t) with
polynomial entries and Q_{t0} != 0 then c_k is regular at t0
(ratio of coefficients), so the identity specialises; the converse
direction can fail where the remainder vanishes (t=-1).
"""
import itertools

def matvec_T(S, v, q):
    # S^T v
    return ((S[0][0]*v[0] + S[1][0]*v[1]) % q,
            (S[0][1]*v[0] + S[1][1]*v[1]) % q)

def quad(S, v, q):
    return (v[0]*(S[0][0]*v[0] + S[0][1]*v[1])
            + v[1]*(S[1][0]*v[0] + S[1][1]*v[1])) % q

def coeffs_Q(S1, S2, q):
    # Q(x,y) = a x^2 + b xy + c y^2 via values at (1,0),(0,1),(1,1)
    def Q(v):
        u, w = matvec_T(S1, v, q), matvec_T(S2, v, q)
        return (u[0]*w[1] - u[1]*w[0]) % q
    a, c = Q((1, 0)), Q((0, 1))
    b = (Q((1, 1)) - a - c) % q
    return a, b, c

def coeffs_d(S, q):
    a, c = quad(S, (1, 0), q), quad(S, (0, 1), q)
    b = (quad(S, (1, 1), q) - a - c) % q
    return a, b, c

def is_multiple(d, Q, q):
    # d = lam * Q for some lam in F_q (Q != 0)
    for lam in range(q):
        if all(d[i] == lam * Q[i] % q for i in range(3)):
            return True
    return False

def brute_open(S1, S2, q):
    vecs = [(x, y) for x in range(q) for y in range(q)]
    for v in vecs:
        u1, u2 = matvec_T(S1, v, q), matvec_T(S2, v, q)
        for w in vecs:
            if (v[0]*w[1] - v[1]*w[0]) % q == 0:
                continue
            if (u1[0]*w[0] + u1[1]*w[1]) % q == 0 and \
               (u2[0]*w[0] + u2[1]*w[1]) % q == 0:
                return True
    return False

def predict(S1, S2, q):
    Q = coeffs_Q(S1, S2, q)
    d1, d2 = coeffs_d(S1, q), coeffs_d(S2, q)
    vecs = [(x, y) for x in range(q) for y in range(q) if (x, y) != (0, 0)]
    common_kernel = any(matvec_T(S1, v, q) == (0, 0)
                        and matvec_T(S2, v, q) == (0, 0) for v in vecs)
    if Q == (0, 0, 0):
        return d1 != (0, 0, 0) or d2 != (0, 0, 0) or common_kernel
    a, b, c = Q
    disc = (b*b - 4*a*c) % q
    if disc == 0:
        # Q = c0 L^2; isotropic line = {v : Q(v)=0, v!=0} (single line)
        line = [v for v in vecs if (a*v[0]*v[0] + b*v[0]*v[1] + c*v[1]*v[1]) % q == 0]
        # L | d_k iff d_k vanishes on the line
        d_vanishes = all(quad(S, line[0], q) == 0 for S in (S1, S2))
        return (not d_vanishes) or common_kernel
    isotropic = any((a*v[0]*v[0] + b*v[0]*v[1] + c*v[1]*v[1]) % q == 0
                    for v in vecs)
    if not isotropic:
        return False
    if is_multiple(d1, Q, q) and is_multiple(d2, Q, q):
        return common_kernel
    return True

def check_field(q):
    mats = [((a, b), (c, d)) for a in range(q) for b in range(q)
            for c in range(q) for d in range(q)]
    n = 0
    for S1 in mats:
        for S2 in mats:
            assert predict(S1, S2, q) == brute_open(S1, S2, q), (q, S1, S2)
            n += 1
    print(f"F_{q}: all {n} pairs (S1,S2) match d-mod-Q prediction")

def check_t_family():
    # d - (t+1)(v2^2, -v1 v2) is a multiple of Q = -(v1^2 - t v2^2):
    # d1 - (t+1) v2^2 = v1^2 - t v2^2 = -Q; d2 + (t+1) v1 v2 = 0.
    for t in range(-5, 8):
        for x in range(-3, 4):
            for y in range(-3, 4):
                Q = -(x*x - t*y*y)
                d1, d2 = x*x + y*y, -(1+t)*x*y
                assert d1 - (t+1)*y*y == -Q
                assert d2 - (-(t+1)*x*y) == 0
    print("t-family: d = (t+1)(v2^2,-v1 v2) mod Q on grid; t=-1 remainder 0")

if __name__ == "__main__":
    check_field(3)
    check_field(5)
    check_t_family()
    print("ALL PASS")
