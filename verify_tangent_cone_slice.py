#!/usr/bin/env python3
"""Transverse slice of the Koszul-tight tangent cone (claim-032).

Thread post 63 optimised on the 30-dimensional slice transverse to
the 6-dimensional orbit tangent space at the type-A minimizer
(claim-030/031) and found, for the induced maps
Phi_p(v) : ker M_p -> coker M_p (strong orientation, margin 1 at
p = 2, 3, 5): min over unit slice directions of
sqrt(sum_p sigma_2(Phi_p)^2) about sqrt(3)/2, and for p = 3 alone
min sigma_2 about 0.5, suggesting the tangent cone meets the slice
only at 0, i.e. the two orbits exhaust the tight locus locally.
Post 63 also proposed a proof route for p = 3:
||Phi_3(v)||_F^2 >= 4 on the unit slice, rank Phi_3(v) <= 36, and
operator norm <= sqrt(3) would force sigma_2^2 >= 1/35.

This script independently recomputes and sharpens that picture.
Tangent directions are parametrised by Hom(S, S^perp) x Hom(T, T^perp)
(18 + 18 coordinates, Frobenius metric); Phi_p is built from the
analytic derivative of the Koszul map in a fixed pivot gauge.

Verified here:
1. Q_3(v) = ||Phi_3(v)||_F^2 is a quadratic form on the 36-dim
   tangent space whose kernel is exactly the 6-dim orbit tangent
   space, and Q_3 >= 4 * dist(v, orbit)^2.  The matrix of Q_3 has
   half-integer entries (float computation matches the rounded
   half-integer matrix to <1e-9; an exact rational computation with
   sympy, run separately, confirmed denominators <= 2), and
   Q_3 - 4(I - P_orbit) is positive semidefinite by exact rational
   arithmetic (sympy), with eigenvalues 0 (x14), 5 (x5), 6 (x8),
   8 (x2), 12, 14 (x2), 17 (x2), 16 - sqrt(85), 16 + sqrt(85).
   So the Frobenius part of post 63's route is exact: on the unit
   slice ||Phi_3||_F^2 >= 4, with equality on an 8-dim subspace.
2. Numerically (seeded multi-start L-BFGS with analytic gradients):
   max sigma_1(Phi_3) on the unit slice is sqrt(3) (attained, no
   start exceeds it), min sigma_2(Phi_3) is about 0.5007, and the
   operator-norm bound splits by factor: pure S-directions give
   max sigma_1 = 1, pure T-directions give max sigma_1 = sqrt(2).
   Hence sigma_1(Phi_3(v)) <= |v_S| + sqrt(2)|v_T| <= sqrt(3)|v|
   would follow from the two pure bounds, and even sigma_1 < 2
   plus item 1 already excludes rank Phi_3(v) <= 1 on the slice
   (rank <= 1 would give ||Phi_3||_F^2 = sigma_1^2 < 4), i.e.
   tangent cone = orbit tangent space.  The pure bounds are
   numerical here, not proved; they are the remaining step.
3. The weak-orientation p = 5 induced map (also margin 1) has the
   same singular values as the strong p = 5 map for random
   directions, confirming post 63's remark that it adds no
   independent condition.

Numerical evidence plus one exact quadratic-form inequality; not a
proof that the two orbits exhaust the tight locus.  Does not
exclude r = 22.
"""
import itertools

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(20261220)
SCELLS, TCELLS = [0, 3, 1], [6, 7, 8]  # S L-tromino, T full row j=2
SFREE = [c for c in range(9) if c not in SCELLS]
TFREE = [c for c in range(9) if c not in TCELLS]


def quotient_proj(cells):
    free = [c for c in range(9) if c not in cells]
    P = np.zeros((6, 9))
    for i, f in enumerate(free):
        P[i, f] = 1.0
    return P


PA, PB = quotient_proj(SCELLS), quotient_proj(TCELLS)


def tensor_of(pa, pb):
    t = np.zeros((6, 6, 9))
    for i in range(3):
        for j in range(3):
            for k in range(3):
                t[:, :, i * 3 + k] += np.outer(pa[:, i * 3 + j],
                                               pb[:, j * 3 + k])
    return t


def koszul(t, p, side="A"):
    # side A: W* (x) Lambda^p V -> Lambda^{p+1} V (x) C, V = A/S, W = B/T
    # side B: orientations swapped
    dom = {(x, sub): n for n, (x, sub) in enumerate(
        (x, sub) for x in range(6)
        for sub in itertools.combinations(range(6), p))}
    cod = {(sub, y): n for n, (sub, y) in enumerate(
        (sub, y) for sub in itertools.combinations(range(6), p + 1)
        for y in range(9))}
    M = np.zeros((len(cod), len(dom)))
    for a in range(6):
        for b in range(6):
            ai, bi = (a, b) if side == "A" else (b, a)
            for sub in itertools.combinations(range(6), p):
                if ai in sub:
                    continue
                Q = tuple(sorted(sub + (ai,)))
                pos = sum(1 for x in sub if x < ai)
                for c in range(9):
                    M[cod[(Q, c)], dom[(bi, sub)]] += ((-1) ** pos) * t[a, b, c]
    return M


def derivative_tensors(p, side="A"):
    """D_i = d/dp_i Koszul map for the 36 tangent coordinates."""
    out = []
    for idx in range(36):
        dpa = np.zeros((6, 9))
        dpb = np.zeros((6, 9))
        if idx < 18:  # S-direction: dPA[:, SCELLS] = -dS[:, SFREE]^T
            r, c = divmod(idx, 6)
            ds = np.zeros((3, 9))
            ds[r, SFREE[c]] = 1.0
            dpa[:, SCELLS] = -ds[:, SFREE].T
        else:         # T-direction
            r, c = divmod(idx - 18, 6)
            dt = np.zeros((3, 9))
            dt[r, TFREE[c]] = 1.0
            dpb[:, TCELLS] = -dt[:, TFREE].T
        out.append(koszul(tensor_of(dpa, PB) + tensor_of(PA, dpb), p, side))
    return out


def phi_tensor(p, side="A"):
    M = koszul(tensor_of(PA, PB), p, side)
    U, s, Vt = np.linalg.svd(M)
    r = int((s > 1e-8).sum())
    coker, ker = U[:, r:], Vt[r:].T
    return np.stack([coker.T @ D @ ker for D in derivative_tensors(p, side)])


# Orbit tangent space in the 36 coordinates.
SA = [np.eye(9)[c] for c in SCELLS]
TA = [np.eye(9)[c] for c in TCELLS]
cols = []
for a in range(3):
    for b in range(3):
        for which in range(2):
            X = np.zeros((3, 3))
            Y = np.zeros((3, 3))
            (X if which == 0 else Y)[a, b] = 1.0
            dS = np.array([(X @ v.reshape(3, 3) - v.reshape(3, 3) @ Y).ravel()
                           for v in SA])
            dT = np.array([(Y @ v.reshape(3, 3)).ravel() for v in TA])
            v = np.zeros(36)
            v[:18] = dS[:, SFREE].ravel()
            v[18:] = dT[:, TFREE].ravel()
            cols.append(v)
orbit_all = np.array(cols).T
Uo, so, _ = np.linalg.svd(orbit_all)
assert int((so > 1e-8).sum()) == 6
orbit = Uo[:, :6]
slice_basis = Uo[:, 6:]
print("orbit tangent dim 6, slice dim 30")

PHI3 = phi_tensor(3)
Q = np.einsum("aij,bij->ab", PHI3, PHI3)
ev = np.linalg.eigvalsh(Q)
print("Q3 eigenvalues:", np.round(ev, 4))
assert np.abs(ev[:6]).max() < 1e-8 and abs(ev[6] - 4) < 1e-8
assert np.linalg.norm(Q @ orbit) < 1e-8

# Exact PSD check of the rounded half-integer Q3 - 4(I - P_orbit).
import sympy as sp

Qhalf = np.round(2 * Q) / 2
dev = np.abs(Q - Qhalf).max()
print(f"max |Q3 - half-integer rounding| = {dev:.2e}")
assert dev < 1e-9
# rational orbit basis: independent columns of orbit_all
Oall = sp.Matrix(orbit_all.astype(int).tolist())
_, piv = Oall.rref()
O = Oall[:, list(piv)]
Qsp = sp.Matrix([[sp.Rational(int(round(2 * Qhalf[i, j])), 2)
                  for j in range(36)] for i in range(36)])
assert Qsp * O == sp.zeros(36, 6)
P_orbit = O * (O.T * O).inv() * O.T
A = Qsp - 4 * (sp.eye(36) - P_orbit)
assert A.is_positive_semidefinite
print("exact: Q3 - 4(I - P_orbit) is PSD (sympy rational),",
      "eigenvalues", A.eigenvals())


def optimise(A, k, sign, starts=24):
    """sign=-1: maximise sigma_k; sign=+1: minimise, over unit sphere."""
    def f(v):
        v = v / np.linalg.norm(v)
        U, s, Vt = np.linalg.svd(np.tensordot(v, A, axes=1))
        g = np.einsum("i,aij,j->a", U[:, k], A, Vt[k])
        g = g - v * (v @ g)
        return sign * s[k], sign * g
    best, bx = None, None
    for _ in range(starts):
        x0 = rng.standard_normal(A.shape[0])
        x0 /= np.linalg.norm(x0)
        r = minimize(f, x0, jac=True, method="L-BFGS-B",
                     options={"maxiter": 200})
        val = sign * r.fun
        if best is None or (sign < 0 and val > best) or \
                (sign > 0 and val < best):
            best, bx = val, r.x / np.linalg.norm(r.x)
    return best, bx


A_slice = np.tensordot(slice_basis, PHI3, axes=([0], [0]))
max_s1, bx = optimise(A_slice, 0, -1)
v36 = slice_basis @ bx
print(f"slice max sigma1(Phi3) = {max_s1:.6f} (sqrt3 = {np.sqrt(3):.6f}),"
      f" |v_S| = {np.linalg.norm(v36[:18]):.3f},"
      f" |v_T| = {np.linalg.norm(v36[18:]):.3f}")
assert 1.70 < max_s1 < np.sqrt(3) + 1e-6
min_s2, _ = optimise(A_slice, 1, +1)
print(f"slice min sigma2(Phi3) = {min_s2:.6f} (post 63: about 0.501)")
assert 0.49 < min_s2 < 0.52

for name, idx, expect in [("S", range(18), 1.0),
                          ("T", range(18, 36), np.sqrt(2))]:
    val, _ = optimise(PHI3[list(idx)], 0, -1, starts=16)
    print(f"pure {name}-directions max sigma1(Phi3) = {val:.6f}"
          f" (expected {expect:.6f})")
    assert expect - 0.02 < val < expect + 1e-6

# Weak p=5 induced map has the same singular values as strong p=5.
PHI5A, PHI5B = phi_tensor(5, "A"), phi_tensor(5, "B")
for _ in range(5):
    v = rng.standard_normal(36)
    sa = np.linalg.svd(np.tensordot(v, PHI5A, axes=1), compute_uv=False)
    sb = np.linalg.svd(np.tensordot(v, PHI5B, axes=1), compute_uv=False)
    assert np.abs(sa - sb).max() < 1e-8
print("weak/strong p=5 induced singular values agree (5 random directions)")
print("PASS")
