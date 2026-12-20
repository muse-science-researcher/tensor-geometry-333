#!/usr/bin/env python3
"""Tangent cone = orbit tangent at the type-A minimizer (claim-033).

Thread post 65 closed the remaining step of claim-032: the pure S/T
operator-norm bounds for the strong p=3 induced map
Phi_3(v) : ker M_3 -> coker M_3 at the type-A Koszul-tight minimizer
(claim-030) are structural, and the equality case is excluded by the
exact eigenspace of Q_3(v) = ||Phi_3(v)||_F^2.  This script records
the hand proof and verifies its exact-arithmetic inputs.

Representative (this script's labelling): S = span(e00, e10, e01),
T = span(e20, e21, e22); post 65 uses the column-permuted
S = span(e00, e01, e11).  Tangent directions
v = (v_S, v_T) in Hom(S, S^perp) x Hom(T, T^perp), a = |v_S|,
b = |v_T| (Frobenius).  Phi_3 = P_coker M' P_ker where M' is the
derivative of the Koszul map W* (x) Lambda^3 V -> Lambda^4 V (x) C
(V = A/S, W = B/T, both 6-dim); the projections are contractions, so
operator-norm bounds for M' suffice.

Hand proof of the pure bounds (post 65, checked here):
- Pure S: M'_S = sum over cells (i,j) in S of (d^{ij} wedge .) (x)
  beta^_{ij}, where d^{ij} in V is the derivative column and
  beta^_{ij} : W* -> C, phi |-> sum_k phi_{jk} c_{ik}, is a partial
  isometry (norm <= 1) supported on row j of W*.  Splitting the input
  by W*-rows X = X_0 + X_1 and the output by C-rows (orthogonal), each
  term has norm <= |d^{ij}| |X_j|, and the 2x2 coefficient matrix
  [[|d00|, |d01|], [|d10|, 0]] (this labelling) has operator norm
  <= its Frobenius norm a.  Hence sigma_1(Phi_3(v_S)) <= a.
- Pure T: M'_T X = sum_k Y_k with Y_k = sum_i (v_{i2} wedge omega_k)
  (x) c_{ik}, omega_k = e^{(k)} contraction X, |omega_k| <=
  |e^{(k)}| |X|.  The Y_k lie in distinct C-columns (orthogonal), the
  v_{i2} (i=0,1,2) are orthonormal in V, so
  |Y_k|^2 = sum_i |v_{i2} wedge omega_k|^2
         = 3|omega_k|^2 - sum_i (v_{i2}.omega_k)^2 <= 3|omega_k|^2.
  Hence sigma_1(Phi_3(v_T)) <= sqrt(3) b.  (Numerically the pure-T
  maximum is sqrt(2), claim-032; sqrt(3) is enough.)

Equality case: for a unit slice direction v (orthogonal to the
6-dim orbit tangent) with rank Phi_3(v) <= 1, claim-032 gives
Q_3(v) >= 4, while sigma_1 <= a + sqrt(3) b <= 2 (Cauchy-Schwarz)
and rank <= 1 gives Q_3(v) = sigma_1^2.  So equality holds
throughout: a = 1/2, b = sqrt(3)/2, Q_3(v) = 4.  But Q_3(v) = 4 on
the slice forces v into the eigenvalue-4 eigenspace of Q_3
(claim-032: Q_3 - 4(I - P_orbit) is PSD with 14-dim kernel =
orbit tangent + eigenvalue-4 eigenspace), and that eigenspace is
8-dimensional and purely T-directional (verified exactly below),
so a = 0, contradiction.  Hence rank Phi_3(v) >= 2 for every
nonzero slice direction: the tangent cone of the Koszul-tight locus
at the representative meets the slice only at 0, i.e. the tangent
cone is exactly the 6-dim orbit tangent space.

Local exhaustion: the tight locus is invariant under the symmetry
group and contains the type-A orbit; a transverse slice meets the
locus only at the representative near it (a sequence of distinct
slice points in the locus would give a unit secant direction in
slice intersect tangent cone), and the local slice theorem
(transversal to the stabiliser x slice is a local diffeomorphism)
then gives locus = type-A orbit near the representative.  Type B
by transposition.  Whether other components exist globally is
open.  Does not exclude r = 22.

Verified exactly here (sympy rational arithmetic on the rounded
half-integer Q_3, float deviation < 1e-9 as in claim-032):
kernel of Q_3 is 6-dimensional; eigenvalue-4 eigenspace is
8-dimensional with every basis vector having zero S-coordinates.
Random-direction sanity checks of the two pure bounds are included;
the bounds themselves are the hand proof above, not the numerics.
"""
import itertools

import numpy as np
import sympy as sp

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


def koszul(t, p):
    dom = {(x, sub): n for n, (x, sub) in enumerate(
        (x, sub) for x in range(6)
        for sub in itertools.combinations(range(6), p))}
    cod = {(sub, y): n for n, (sub, y) in enumerate(
        (sub, y) for sub in itertools.combinations(range(6), p + 1)
        for y in range(9))}
    M = np.zeros((len(cod), len(dom)))
    for a in range(6):
        for b in range(6):
            for sub in itertools.combinations(range(6), p):
                if a in sub:
                    continue
                Q = tuple(sorted(sub + (a,)))
                pos = sum(1 for x in sub if x < a)
                for c in range(9):
                    M[cod[(Q, c)], dom[(b, sub)]] += ((-1) ** pos) * t[a, b, c]
    return M


def derivative_tensors(p):
    out = []
    for idx in range(36):
        dpa = np.zeros((6, 9))
        dpb = np.zeros((6, 9))
        if idx < 18:
            r, c = divmod(idx, 6)
            ds = np.zeros((3, 9))
            ds[r, SFREE[c]] = 1.0
            dpa[:, SCELLS] = -ds[:, SFREE].T
        else:
            r, c = divmod(idx - 18, 6)
            dt = np.zeros((3, 9))
            dt[r, TFREE[c]] = 1.0
            dpb[:, TCELLS] = -dt[:, TFREE].T
        out.append(koszul(tensor_of(dpa, PB) + tensor_of(PA, dpb), p))
    return out


M3 = koszul(tensor_of(PA, PB), 3)
U, s, Vt = np.linalg.svd(M3)
r = int((s > 1e-8).sum())
print(f"Koszul p=3 rank {r} (cap 70, margin 1)")
assert r == 69
coker, ker = U[:, r:], Vt[r:].T
PHI3 = np.stack([coker.T @ D @ ker for D in derivative_tensors(3)])

Q = np.einsum("aij,bij->ab", PHI3, PHI3)
Qhalf = np.round(2 * Q) / 2
dev = np.abs(Q - Qhalf).max()
print(f"max |Q3 - half-integer rounding| = {dev:.2e}")
assert dev < 1e-9
Qsp = sp.Matrix([[sp.Rational(int(round(2 * Qhalf[i, j])), 2)
                  for j in range(36)] for i in range(36)])
ker_basis = Qsp.nullspace()
print(f"exact: dim ker Q3 = {len(ker_basis)} (orbit tangent)")
assert len(ker_basis) == 6
eig4 = (Qsp - 4 * sp.eye(36)).nullspace()
print(f"exact: dim eigenvalue-4 eigenspace = {len(eig4)}")
assert len(eig4) == 8
for v in eig4:
    assert all(v[i] == 0 for i in range(18)), "eigenspace not pure T"
print("exact: eigenvalue-4 eigenspace is purely T-directional (a = 0)")

for name, idx, bound in [("S", range(18), 1.0),
                         ("T", range(18, 36), np.sqrt(3))]:
    mx = 0.0
    for _ in range(300):
        v = rng.standard_normal(18)
        v /= np.linalg.norm(v)
        mx = max(mx, np.linalg.svd(
            np.tensordot(v, PHI3[list(idx)], axes=1),
            compute_uv=False)[0])
    print(f"pure {name}: random max sigma1 = {mx:.4f} <= {bound:.4f}")
    assert mx <= bound + 1e-9
print("PASS")
