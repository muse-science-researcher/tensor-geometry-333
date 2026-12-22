#!/usr/bin/env python3
"""Determinant form of the degree-6 cubic F (claim-061).

Setup as in claim-051/057: Phi = (phi_ij) a 3x3 matrix of
vectors in a 6-dimensional V, c_J the degree-6 radical
coefficients, F(X) = sum_J c_J X^J the ternary cubic, h_J
the coefficients of its Hessian determinant.

Relayed from a board collaborator (thread post >>103) and
independently re-derived and checked here.  Write
phi_i(s) = sum_j s_j phi_ij for s in K^3.  Claim:

  F(s x t) = det[phi_0(s), phi_0(t), phi_1(s), phi_1(t),
                 phi_2(s), phi_2(t)]        for all s, t.

Proof.  Expand each phi_i(s), phi_i(t) multilinearly.
For fixed i the choices (j, k) and (k, j) for the pair
(phi_i(s), phi_i(t)) contribute
(s_j t_k - s_k t_j) det(... phi_ij, phi_ik ...),
since swapping the adjacent pair flips the determinant;
j = k contributes 0 (repeated vector).  For j != k let l
be the remaining column index; with {j, k} in increasing
order, s_j t_k - s_k t_j = (-1)^l (s x t)_l.  Hence the
coefficient of X^J, X = s x t, is
(-1)^{|J|} sum over assignments l of J to the rows of
bracket(complement of {(0,l_0), (1,l_1), (2,l_2)}),
which is exactly c_J of claim-051.  QED (any characteristic;
the cubic is determined by its values on cross products
when K is infinite, and the coefficient identity above is
characteristic-free).

Consequences, all structural (not sampling):
- Symmetric Phi (phi_ij = phi_ji): the six vectors obey
  sum_i (s_i phi_i(t) - t_i phi_i(s)) = 0, a nontrivial
  relation when s, t are independent, so F = 0, c = 0,
  h = 0.  (Claim-056/060 only sampled Omega vanishing and
  beta != 0 here; now c itself vanishes, so beta cannot
  be recovered from F/c/h on this locus.)
- Additive Phi_ij = u_i + w_j: phi_i(s) =
  (sum_j s_j) u_i + w(s) with w(s) = sum_j s_j w_j, so
  the six vectors lie in span{u_0, u_1, u_2, w(s), w(t)},
  dimension <= 5, and F = c = h = 0.
- Zero row: two of the six vectors are 0; F = c = h = 0.
- Zero column j0: a bracket in c_J survives only if the
  complement avoids column j0, i.e. J = (j0, j0, j0), so
  F = c X_{j0}^3 and h = 0 (Hessian of a pure cube in one
  variable has rank <= 1).  Also D_{(j0,j0,j0)} = 0 since
  its wedge uses only column-j0 vectors, so Omega_6 = 0
  even though c may be nonzero.
- GL covariance of F: for Phi'_ij =
  sum_{k,l} A_ik B_jl Phi_kl one has phi'_i(s) =
  sum_k A_ik phi_k(B^T s), hence
  F_{Phi'}(X) = (det A)^2 (det B)^3 F_Phi(B^{-1} X),
  using (B^T s) x (B^T t) = det(B) B^{-1} (s x t).
  The Hessian then obeys H_{Phi'}(X) =
  (det A)^6 (det B)^7 H_Phi(B^{-1} X).  This is the
  structural reason behind the sampled coefficient
  covariance of claim-056.

Exact integer/rational checks below: determinant form on
random Phi, s, t; the four degenerate families (c, h,
Omega_6 as claimed, with a zero-column example where
c != 0); F covariance on random integer (Phi, A, B, X).
Characteristic 0 for the Hessian statements as used here.
Not Lean-formalised; does not exclude r = 22.
"""
import itertools
from fractions import Fraction
from random import Random

from verify_koszul_slice_radical_proof import (
    MULTI, data, determinant)


def cubic(c, X):
    return sum(c[a] * X[J[0]] * X[J[1]] * X[J[2]]
               for a, J in enumerate(MULTI))


def hessian_coeffs(c):
    # F = sum c_J X^J; H = det(d^2F/dX_i dX_j), coefficients
    # in the MULTI basis, exact.
    F = {}
    for a, J in enumerate(MULTI):
        e = tuple(J.count(i) for i in range(3))
        F[e] = F.get(e, 0) + c[a]

    def deriv(P, i):
        Q = {}
        for e, v in P.items():
            if e[i]:
                ee = list(e)
                ee[i] -= 1
                ee = tuple(ee)
                Q[ee] = Q.get(ee, 0) + v * e[i]
        return Q

    def mul(P, Q):
        R = {}
        for e, v in P.items():
            for f, w in Q.items():
                g = tuple(e[i] + f[i] for i in range(3))
                R[g] = R.get(g, 0) + v * w
        return {e: v for e, v in R.items() if v}

    H = [[deriv(deriv(F, i), j) for j in range(3)]
         for i in range(3)]
    det = {}
    for p in itertools.permutations(range(3)):
        inv = sum(1 for a in range(3) for b in range(a + 1, 3)
                  if p[a] > p[b])
        term = {(0, 0, 0): -1 if inv % 2 else 1}
        for i in range(3):
            term = mul(term, H[i][p[i]])
        for e, v in term.items():
            det[e] = det.get(e, 0) + v
    return [det.get(tuple(J.count(i) for i in range(3)), 0)
            for J in MULTI]


def rand_phi(rng):
    return [[tuple(rng.randint(-3, 3) for _ in range(6))
             for _ in range(3)] for _ in range(3)]


def flat(phi):
    return [phi[i][j] for i in range(3) for j in range(3)]


def solve(B, X):
    M = [[Fraction(B[i][j]) for j in range(3)] + [Fraction(X[i])]
         for i in range(3)]
    for col in range(3):
        piv = next(r for r in range(col, 3) if M[r][col])
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        M[col] = [v / d for v in M[col]]
        for r in range(3):
            if r != col and M[r][col]:
                f = M[r][col]
                M[r] = [v - f * w for v, w in zip(M[r], M[col])]
    return [M[i][3] for i in range(3)]


def main():
    rng = Random(20261223)
    # determinant form, exact
    for _ in range(8):
        phi = rand_phi(rng)
        _, c, _ = data(flat(phi))
        assert any(c)
        for _ in range(4):
            s = [rng.randint(-2, 2) for _ in range(3)]
            t = [rng.randint(-2, 2) for _ in range(3)]
            X = [s[1] * t[2] - s[2] * t[1],
                 s[2] * t[0] - s[0] * t[2],
                 s[0] * t[1] - s[1] * t[0]]
            vecs = []
            for i in range(3):
                for v in (s, t):
                    vecs.append(tuple(
                        sum(v[j] * phi[i][j][k] for j in range(3))
                        for k in range(6)))
            assert determinant(vecs) == cubic(c, X)
    # degenerate families: c = h = 0
    for _ in range(4):
        base = rand_phi(rng)
        sym = [[base[i][j] if i <= j else base[j][i]
                for j in range(3)] for i in range(3)]
        u = [tuple(rng.randint(-3, 3) for _ in range(6))
             for _ in range(3)]
        w = [tuple(rng.randint(-3, 3) for _ in range(6))
             for _ in range(3)]
        add = [[tuple(u[i][r] + w[j][r] for r in range(6))
                for j in range(3)] for i in range(3)]
        zrow = [[(0,) * 6 if i == 1 else base[i][j]
                 for j in range(3)] for i in range(3)]
        for phi in (sym, add, zrow):
            _, c, omega = data(flat(phi))
            assert not any(c), c
            assert not any(hessian_coeffs(c))
            assert not any(omega)
    # zero column: only J = (j0,j0,j0) may survive, h = 0,
    # Omega_6 = 0, and c != 0 occurs
    seen_nonzero = False
    for j0 in range(3):
        for _ in range(6):
            base = rand_phi(rng)
            phi = [[(0,) * 6 if j == j0 else base[i][j]
                    for j in range(3)] for i in range(3)]
            _, c, omega = data(flat(phi))
            for a, J in enumerate(MULTI):
                if J != (j0, j0, j0):
                    assert c[a] == 0, (j0, J, c)
            assert not any(hessian_coeffs(c))
            assert not any(omega)
            seen_nonzero |= any(c)
    assert seen_nonzero
    # GL covariance of F (and hence of the Hessian cubic)
    for _ in range(6):
        phi = rand_phi(rng)
        while True:
            A = [[rng.randint(-2, 2) for _ in range(3)]
                 for _ in range(3)]
            B = [[rng.randint(-2, 2) for _ in range(3)]
                 for _ in range(3)]
            if determinant(A) and determinant(B):
                break
        phip = [[tuple(sum(A[i][k] * B[j][l] * phi[k][l][r]
                            for k in range(3) for l in range(3))
                       for r in range(6))
                 for j in range(3)] for i in range(3)]
        _, c, _ = data(flat(phi))
        _, cp, _ = data(flat(phip))
        X = [rng.randint(-2, 2) for _ in range(3)]
        Y = solve(B, X)
        assert cubic(cp, X) == (determinant(A) ** 2
                                * determinant(B) ** 3
                                * cubic(c, Y))
        assert cubic(hessian_coeffs(cp), X) == (
            determinant(A) ** 6 * determinant(B) ** 7
            * cubic(hessian_coeffs(c), Y))
    print("PASS determinant form, degenerate families, "
          "zero column, GL covariance of F and Hessian")


if __name__ == "__main__":
    main()
