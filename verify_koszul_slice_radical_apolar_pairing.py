#!/usr/bin/env python3
"""Apolar pairing form of the radical covariance (claim-062).

Setup as in claim-051/057/061: Phi = (phi_ij) a 3x3 matrix of
vectors in a 6-dimensional V, D_J the explicit basis of W
(claim-049), c_J the degree-6 radical coefficients,
F(X) = sum_J c_J X^J, h_J the Hessian coefficients,
Omega_6 = sum_J c_J D_J, Omega_h = sum_J h_J D_J.

Relayed from a board collaborator (thread post >>105) and
independently re-derived and checked here.  Put
v_i(t) = sum_j t_j phi_ij and

  D~(t) = v_0(t) ^ v_1(t) ^ v_2(t)
        = sum_J t^J D_J / m_J,

m_J the product of multiplicity factorials of J (expanding
the wedge and collecting t^J gives D_J/m_J, since D_J as
defined in claim-049 sums over all 6 row permutations;
checked below as a polynomial identity).  For a ternary
cubic
P = sum_J p_J X^J define the apolar pairing

  Omega_P := P(d/dt) D~(t) |_{t=0} = sum_J p_J D_J,

since d^J/dt^J applied to t^J/m_J gives 1 at t = 0 and
kills every other monomial of degree 3.  P = F gives
Omega_6, P = H (Hessian cubic) gives Omega_h.

Covariance, structurally.  For Phi'_ij =
sum_{k,l} A_ik B_jl Phi_kl one has
v'_i(t) = sum_k A_ik v_k(B^T t), hence

  D~'(t) = (det A) D~(B^T t).

If moreover P'(X) = lambda P(B^{-1} X) then, with
u = B^T t, d/dt = B d/du, so B^{-1} d/dt = d/du and

  Omega_{P'} = lambda (det A) Omega_P.

The coefficient vectors p' mix under B^{-1}; only the
pairing as a whole is a scalar multiple.  Claim-061 gives
lambda_F = (det A)^2 (det B)^3 and
lambda_H = (det A)^6 (det B)^7, whence
Omega_6' = (det A det B)^3 Omega_6 and
Omega_h' = (det A det B)^7 Omega_h: the structural reason
behind the sampled covariance of claim-056.  The middle
identity holds for every cubic P, not only F and H
(checked below with random P).  For Lean this is a finite
coefficient identity, no differential operators needed:
Omega_P is the coefficient pairing sum_J p_J D_J and the
content is the two transformation laws.

Exact integer/rational checks below: generating identity
and apolar extraction on random Phi; D~ transformation;
general-P pairing covariance; F/H multipliers; and that
c' is genuinely not a scalar multiple of c in general
(the mixing the pairing cancels).  Characteristic 0.
Not Lean-formalised; does not exclude r = 22.
"""
import itertools
from fractions import Fraction
from math import factorial
from random import Random

from verify_koszul_slice_radical_proof import (
    BASIS, MULTI, combine, data, determinant, wedge)
from verify_koszul_slice_radical_determinant_form import (
    flat, hessian_coeffs, rand_phi, solve)


def mult_factorial(J):
    out = 1
    for i in range(3):
        out *= factorial(J.count(i))
    return out


def wedge_vec(vecs):
    terms = wedge(vecs)
    return tuple(terms.get(k, 0) for k in BASIS)


def v_of(phi, i, t):
    return tuple(sum(t[j] * phi[i][j][r] for j in range(3))
                 for r in range(6))


def d_tilde(phi, t):
    return wedge_vec([v_of(phi, i, t) for i in range(3)])


def omega_of(p, columns):
    return combine(p, columns)


def apply_apolar(p, phi):
    """P(d/dt) D~(t)|_0 via the monomial expansion of D~."""
    columns, _, _ = data(flat(phi))
    # coefficient of t^J in D~ is D_J / m_J; d^J kills the
    # rest and divides out m_J, leaving sum_J p_J D_J.
    total = [Fraction(0)] * len(BASIS)
    for a, J in enumerate(MULTI):
        coeff = [Fraction(x, mult_factorial(J))
                 for x in columns[a]]
        deriv = mult_factorial(J)  # d^J t^J = m_J at 0
        for r in range(len(BASIS)):
            total[r] += p[a] * deriv * coeff[r]
    return tuple(total)


def transform_phi(phi, A, B):
    return [[tuple(sum(A[i][k] * B[j][l] * phi[k][l][r]
                        for k in range(3) for l in range(3))
                   for r in range(6))
             for j in range(3)] for i in range(3)]


def rand_invertible(rng):
    while True:
        M = [[rng.randint(-2, 2) for _ in range(3)]
             for _ in range(3)]
        if determinant(M):
            return M


def cubic_coeffs_of_transform(p, Binv_rows):
    """Coefficients of P(B^{-1} X) in the MULTI basis.

    Binv_rows[i] = i-th row of B^{-1} as Fractions, so the
    i-th substituted variable is sum_j Binv_rows[i][j] X_j.
    """
    out = [Fraction(0)] * len(MULTI)
    index = {J: a for a, J in enumerate(MULTI)}
    for a, J in enumerate(MULTI):
        if not p[a]:
            continue
        for js in itertools.product(range(3), repeat=3):
            coeff = Fraction(p[a])
            for pos in range(3):
                coeff *= Binv_rows[J[pos]][js[pos]]
            if coeff:
                out[index[tuple(sorted(js))]] += coeff
    return out


def inv_rows(B):
    cols = [solve(B, [1 if i == j else 0 for i in range(3)])
            for j in range(3)]
    return [[cols[j][i] for j in range(3)] for i in range(3)]


def scale(vec, s):
    return tuple(s * x for x in vec)


def main():
    rng = Random(20261223)
    # generating identity D~(t) = sum_J t^J D_J / m_J
    for _ in range(6):
        phi = rand_phi(rng)
        columns, c, omega = data(flat(phi))
        assert any(c) and any(omega)
        for _ in range(4):
            t = [Fraction(rng.randint(-2, 2), rng.randint(1, 3))
                 for _ in range(3)]
            rhs = [Fraction(0)] * len(BASIS)
            for a, J in enumerate(MULTI):
                mono = t[J[0]] * t[J[1]] * t[J[2]]
                for r in range(len(BASIS)):
                    rhs[r] += mono * columns[a][r] \
                        / mult_factorial(J)
            assert tuple(rhs) == d_tilde(phi, t)
        # apolar extraction: random P, and P = F, H
        h = hessian_coeffs(c)
        for p in ([rng.randint(-3, 3) for _ in MULTI], c, h):
            assert apply_apolar(p, phi) == omega_of(p, columns)
    # covariance
    mixing_seen = False
    for _ in range(6):
        phi = rand_phi(rng)
        A = rand_invertible(rng)
        B = rand_invertible(rng)
        phip = transform_phi(phi, A, B)
        columns, c, omega = data(flat(phi))
        columnsp, cp, omegap = data(flat(phip))
        h = hessian_coeffs(c)
        hp = hessian_coeffs(cp)
        detA, detB = determinant(A), determinant(B)
        # D~'(t) = det A * D~(B^T t)
        for _ in range(3):
            t = [Fraction(rng.randint(-2, 2)) for _ in range(3)]
            Bt_t = [sum(B[j][i] * t[j] for j in range(3))
                    for i in range(3)]
            assert d_tilde(phip, t) == scale(
                d_tilde(phi, Bt_t), detA)
        # general P: P'(X) = P(B^{-1} X) gives
        # Omega_{P'} = det A * Omega_P
        p = [rng.randint(-3, 3) for _ in MULTI]
        pp = cubic_coeffs_of_transform(p, inv_rows(B))
        assert omega_of(pp, columnsp) == scale(
            omega_of(p, columns), detA)
        # F and H multipliers (claim-056, now structural)
        assert omegap == scale(omega, (detA * detB) ** 3)
        assert omega_of(hp, columnsp) == scale(
            omega_of(h, columns), (detA * detB) ** 7)
        # coefficient mixing is real: c' not a scalar
        # multiple of c in general
        ratios = {Fraction(cp[a], c[a]) for a in range(len(c))
                  if c[a]}
        if len(ratios) > 1 or any(cp[a] for a in range(len(c))
                                  if not c[a]):
            mixing_seen = True
    assert mixing_seen
    print("PASS apolar pairing: generating identity, "
          "extraction, general-P covariance, "
          "Omega_6/Omega_h multipliers, coefficient mixing")


if __name__ == "__main__":
    main()
