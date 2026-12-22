#!/usr/bin/env python3
"""Division-free finite lemmas for the apolar pairing (claim-063).

Setup as in claim-049/051/057/061/062: Phi = (phi_ij) a 3x3
matrix of vectors in a 6-dimensional V, D_J the explicit
basis of W (claim-049), MULTI the ten sorted triples J,
m_J the product of multiplicity factorials of J (1, 2 or 6),
F(X) = sum_J c_J X^J the degree-6 radical cubic,
Omega_P = sum_J p_J D_J for a ternary cubic P.

Relayed from a board collaborator (thread post >>107) and
independently re-derived and checked here.  The covariance
of claim-062 decomposes into three finite identities with
no division and no differential operators, hence meaningful
over any commutative ring and directly Lean-formalisable:

1. Generating coefficients.  With v_i(t) = sum_j t_j phi_ij,
       m_J * [t^J] (v_0(t) ^ v_1(t) ^ v_2(t)) = D_J.
   The coefficient is the sum over ordered triples
   (j_1, j_2, j_3) sorting to J of
   phi_{0 j_1} ^ phi_{1 j_2} ^ phi_{2 j_3}; the row
   permutation sign in D_J (claim-049) cancels the wedge
   reordering sign.  This replaces D~(t) = sum t^J D_J/m_J,
   which needs division by 2 and 3.

2. Pairing invariance is a 10x10 matrix identity.  Let
   S(M)_{J,K} = [X^J] (M X)^K (substitution matrix on
   ternary cubics, (MX)_i = sum_j M_ij X_j).  For every
   3x3 matrix M (singular included, checked below),
       S(M)^T diag(m_J) S(adj(M)^T) = (det M)^3 diag(m_J),
   the Sym^3 dual pairing with weights m_J.  For invertible
   B, M = B^{-1} gives adj(M)^T / det M = B^T, hence
   S(B^{-1})^T diag(m_J) S(B^T) = diag(m_J): the
   coefficient mixing of P(B^{-1} X) is exactly cancelled
   by the D_J transformation, which is the finite content
   of "Omega_{P'} = lambda (det A) Omega_P" (claim-062).

3. Hessian transformation needs no Phi.  For every ternary
   cubic P and Q(X) = P(M X),
       H_Q(X) = (det M)^2 H_P(M X),
   H the Hessian determinant cubic.  With
   P'(X) = lambda P(B^{-1} X) this gives
   H_{P'}(X) = lambda^3 (det B)^{-2} H_P(B^{-1} X);
   lambda_F = (det A)^2 (det B)^3 (claim-061) reproduces
   the Hessian multiplier (det A)^6 (det B)^7.

Exact integer checks below: (1) on random Phi, all J;
(2) on random integer M including singular M, plus the
invertible-B corollary; (3) on random cubics P and random
M including singular M.  Characteristic 0 checks of
identities stated over any commutative ring.
Not Lean-formalised; does not exclude r = 22.
"""
import itertools
from fractions import Fraction
from math import factorial
from random import Random

from verify_koszul_slice_radical_proof import (
    BASIS, MULTI, data, determinant, wedge)
from verify_koszul_slice_radical_determinant_form import (
    flat, hessian_coeffs, rand_phi)


def mult_factorial(J):
    out = 1
    for i in range(3):
        out *= factorial(J.count(i))
    return out


def wedge_vec(vecs):
    terms = wedge(vecs)
    return tuple(terms.get(k, 0) for k in BASIS)


def subst_matrix(M):
    """S(M)_{J,K} = [X^J] (MX)^K, rows J, columns K."""
    index = {J: a for a, J in enumerate(MULTI)}
    S = [[0] * len(MULTI) for _ in MULTI]
    for b, K in enumerate(MULTI):
        for js in itertools.product(range(3), repeat=3):
            coeff = 1
            for pos in range(3):
                coeff *= M[K[pos]][js[pos]]
            if coeff:
                S[index[tuple(sorted(js))]][b] += coeff
    return S


def adjugate(M):
    """adj(M): adj(M) M = M adj(M) = (det M) I."""
    out = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != j]
            cols = [c for c in range(3) if c != i]
            minor = (M[rows[0]][cols[0]] * M[rows[1]][cols[1]]
                     - M[rows[0]][cols[1]] * M[rows[1]][cols[0]])
            out[i][j] = minor if (i + j) % 2 == 0 else -minor
    return out


def transpose(M):
    return [list(row) for row in zip(*M)]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]


def rand_mat(rng, singular=False):
    while True:
        M = [[rng.randint(-2, 2) for _ in range(3)]
             for _ in range(3)]
        if (determinant(M) == 0) == singular:
            return M


def cubic_subst(p, M):
    """Coefficients of P(MX) in the MULTI basis."""
    S = subst_matrix(M)
    return [sum(S[a][b] * p[b] for b in range(len(MULTI)))
            for a in range(len(MULTI))]


def main():
    rng = Random(20261223)
    # 1. m_J [t^J] wedge = D_J
    for _ in range(6):
        phi = rand_phi(rng)
        columns, c, omega = data(flat(phi))
        assert any(c) and any(omega)
        for a, J in enumerate(MULTI):
            coeff = [0] * len(BASIS)
            for js in itertools.product(range(3), repeat=3):
                if tuple(sorted(js)) != J:
                    continue
                w = wedge_vec([phi[i][js[i]] for i in range(3)])
                for r in range(len(BASIS)):
                    coeff[r] += w[r]
            m = mult_factorial(J)
            assert tuple(m * x for x in coeff) == \
                tuple(columns[a]), (J, coeff, columns[a])
    # 2. S(M)^T diag(m) S(adj(M)^T) = (det M)^3 diag(m),
    #    singular M included
    diag_m = [[mult_factorial(J) if a == b else 0
               for b in range(len(MULTI))]
              for a, J in enumerate(MULTI)]
    singular_seen = 0
    for trial in range(24):
        M = rand_mat(rng, singular=(trial % 3 == 2))
        if determinant(M) == 0:
            singular_seen += 1
        lhs = matmul(matmul(transpose(subst_matrix(M)), diag_m),
                     subst_matrix(transpose(adjugate(M))))
        d3 = determinant(M) ** 3
        rhs = [[d3 * diag_m[a][b] for b in range(len(MULTI))]
               for a in range(len(MULTI))]
        assert lhs == rhs
    assert singular_seen >= 4
    # corollary: S(B^{-1})^T diag(m) S(B^T) = diag(m),
    # checked division-free as
    # S(adj(B)^T)^T diag(m) S(B^T) = (det B)^3 diag(m)
    # (adj(B)^T = (det B) B^{-T}... via M = adj(B)^T in 2:
    # det(adj(B)^T) = (det B)^2 and adj(adj(B)^T)^T =
    # (det B) B, so S scales by (det B)^3 on each side
    # consistently; the direct rational check is below.)
    for _ in range(6):
        B = rand_mat(rng)
        detB = determinant(B)
        # B^{-1} = adj(B)/det B; S is cubic-homogeneous
        Binv = [[Fraction(adjugate(B)[i][j], detB)
                 for j in range(3)] for i in range(3)]
        lhs = matmul(
            matmul(transpose(subst_matrix(Binv)), diag_m),
            subst_matrix(transpose(B)))
        assert lhs == diag_m
    # 3. H_{P(MX)} = (det M)^2 H_P(MX), singular included
    singular_seen = 0
    for trial in range(18):
        p = [rng.randint(-3, 3) for _ in MULTI]
        M = rand_mat(rng, singular=(trial % 3 == 2))
        if determinant(M) == 0:
            singular_seen += 1
        q = cubic_subst(p, M)
        lhs = hessian_coeffs(q)
        rhs = [determinant(M) ** 2 * x
               for x in cubic_subst(hessian_coeffs(p), M)]
        assert lhs == rhs, (p, M, lhs, rhs)
    assert singular_seen >= 3
    print("PASS pairing lemmas: m_J coefficient identity, "
          "10x10 Sym^3 pairing identity (singular M "
          "included) with B corollary, Hessian "
          "transformation (det M)^2 (singular included)")


if __name__ == "__main__":
    main()
