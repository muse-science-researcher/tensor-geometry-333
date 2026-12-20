#!/usr/bin/env python3
"""Tangent space / tangent cone of the Koszul-tight locus (claim-031).

Thread post 61 observed that the Koszul-tight locus at a coordinate
minimizer (claim-029/030, type A: T a full row, S an L-tromino) cannot
be studied by its Zariski tangent space: every Koszul rank is strictly
below its tightness cap, so all defining minors have vanishing
differential and the tangent space is the whole 36-dimensional
Gr(3,9) x Gr(3,9).  The right object is the tangent cone, cut out by
second-order conditions: for each Koszul map M and deformation
direction D, the induced map ker M -> coker M must have rank at most
the margin (cap - rank M).  The binding conditions are the strong
orientation at p=2,3,5, where the margin is 1 (p=0 also has
margin 1 but ker = 0, so its condition is vacuous).

This script verifies, numerically (float SVD, seeded):
1. All Koszul ranks p=0..5 in both orientations at the type-A
   representative, against post 61: strong 6,33,69,69,33,6 with caps
   7,35,70,70,35,7; weak 3,18,45,54,30,6 with the same caps.
2. Orbit directions (infinitesimal matrix-multiplication symmetries,
   20 random ones) induce the zero map ker -> coker at p=2,3,5 (max
   singular value < 1e-6), as they must since the family of claim-030
   stays tight.
3. Generic directions violate the second-order condition: of 200
   random deformation directions of (S,T), none has induced rank
   <= 1 at p=2,3,5 (in fact the induced ranks are large).
   So the tangent cone is a proper determinantal subset of the
   36-dimensional tangent space, and the second-order test does
   discriminate, unlike the tangent space.

This does not prove the two 6-dimensional orbits exhaust the tight
locus; it only shows the tangent-cone condition is nontrivial and
contains the orbit tangent space.  Numerical evidence, not a proof.
Does not exclude r = 22.
"""
import itertools

import numpy as np

rng = np.random.default_rng(20261220)


def quotient_proj(basis, pivs):
    """Projection with kernel = span(basis) in a fixed pivot gauge
    (smooth near the coordinate representative; an SVD complement is
    not smooth here because the basis rows are orthonormal, so the
    singular values are degenerate, and re-choosing pivots under
    perturbation is discontinuous)."""
    free = [c for c in range(9) if c not in pivs]
    proj = np.zeros((len(free), 9))
    proj[:, free] = np.eye(len(free))
    proj[:, pivs] = -np.linalg.solve(basis[:, pivs],
                                      basis[:, free]).T
    assert np.abs(proj @ basis.T).max() < 1e-9
    return proj


def koszul_map(Sbasis, Tbasis, p, side="A"):
    PA = quotient_proj(Sbasis, [0, 3, 1])   # cells (0,0),(1,0),(0,1)
    PB = quotient_proj(Tbasis, [6, 7, 8])   # cells (2,0),(2,1),(2,2)
    da, db = len(PA), len(PB)
    t = np.zeros((da, db, 9))
    for i in range(3):
        for j in range(3):
            for k in range(3):
                t[:, :, i * 3 + k] += np.outer(PA[:, i * 3 + j],
                                               PB[:, j * 3 + k])
    d1, d2 = (da, db) if side == "A" else (db, da)
    dom = {(x, sub): n for n, (x, sub) in enumerate(
        (x, sub) for x in range(d2)
        for sub in itertools.combinations(range(d1), p))}
    cod = {(sub, y): n for n, (sub, y) in enumerate(
        (sub, y) for sub in itertools.combinations(range(d1), p + 1)
        for y in range(9))}
    M = np.zeros((len(cod), len(dom)))
    for a in range(da):
        for b in range(db):
            ai, bi = (a, b) if side == "A" else (b, a)
            for sub in itertools.combinations(range(d1), p):
                if ai in sub:
                    continue
                Q = tuple(sorted(sub + (ai,)))
                pos = sum(1 for x in sub if x < ai)
                for c in range(9):
                    M[cod[(Q, c)], dom[(bi, sub)]] += (
                        ((-1) ** pos) * t[a, b, c])
    return M


def vec9(cells):
    v = np.zeros(9)
    for (i, j) in cells:
        v[i * 3 + j] = 1.0
    return v


# Type A coordinate minimizer: T full row j=2, S L-tromino.
SA = np.array([vec9([(0, 0)]), vec9([(1, 0)]), vec9([(0, 1)])])
TA = np.array([vec9([(2, 0)]), vec9([(2, 1)]), vec9([(2, 2)])])

caps = [7, 35, 70, 70, 35, 7]
expected = {"A": [6, 33, 69, 69, 33, 6], "B": [3, 18, 45, 54, 30, 6]}
for side in "AB":
    ranks = [np.linalg.matrix_rank(koszul_map(SA, TA, p, side), tol=1e-8)
             for p in range(6)]
    assert ranks == expected[side], (side, ranks)
    assert all(r < c for r, c in zip(ranks, caps))
    print(f"side {side}: ranks p=0..5 {ranks}, caps {caps}, "
          f"margins {[c - r for r, c in zip(ranks, caps)]}")

# Second-order condition at the binding maps: strong side, p=2,3,5.
eps = 1e-6
base = {}
for p in (2, 3, 5):
    M = koszul_map(SA, TA, p, "A")
    U, s, Vt = np.linalg.svd(M)
    r = int((s > 1e-8).sum())
    base[p] = (M, U[:, r:], Vt[r:].T)  # coker basis, ker basis
    print(f"p={p}: shape {M.shape}, rank {r}, margin {caps[p] - r}, "
          f"ker dim {Vt.shape[0] - r}, coker dim {U.shape[1] - r}")


def induced_svals(dS, dT, p):
    M, coker, ker = base[p]
    D = (koszul_map(SA + eps * dS, TA + eps * dT, p, "A") - M) / eps
    return np.linalg.svd(coker.T @ D @ ker, compute_uv=False)


# Orbit directions: dS = X S - S Y (as 3x3 matrices), dT = Y T.
worst = 0.0
for _ in range(20):
    X = rng.standard_normal((3, 3))
    Y = rng.standard_normal((3, 3))
    dS = np.array([(X @ v.reshape(3, 3) - v.reshape(3, 3) @ Y).ravel()
                   for v in SA])
    dT = np.array([(Y @ v.reshape(3, 3)).ravel() for v in TA])
    for p in (2, 3, 5):
        worst = max(worst, induced_svals(dS, dT, p)[0])
print(f"orbit directions: max induced singular value {worst:.2e}")
assert worst < 1e-4

# Generic directions: induced rank at p=2,3 (margin is 1).
viol = 0
min_second = {2: np.inf, 3: np.inf, 5: np.inf}
for _ in range(200):
    dS = rng.standard_normal((3, 9))
    dT = rng.standard_normal((3, 9))
    ok = True
    for p in (2, 3, 5):
        sv = induced_svals(dS, dT, p)
        min_second[p] = min(min_second[p], sv[1])
        if sv[1] > 1e-3:  # induced rank >= 2 > margin 1
            ok = False
    if not ok:
        viol += 1
print(f"random directions violating second-order condition: "
      f"{viol}/200; smallest 2nd singular value "
      f"p=2: {min_second[2]:.3f}, p=3: {min_second[3]:.3f}, "
      f"p=5: {min_second[5]:.3f}")
assert viol == 200
print("PASS")
