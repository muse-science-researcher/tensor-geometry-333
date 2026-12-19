#!/usr/bin/env python3
"""Checks for the uniform dim-3 bound L(S) >= 12 (claim-023).

The proof (docs/capacity-profile.md, "Uniform dim-3 L(S) >= 12") is a
hand proof: pair strata (finite stabiliser orbits) plus a degeneration
argument.  For a basis X1,X2,X3 of S and a row functional phi, let
M_phi be the 3x3 matrix with rows phi^T X_i, so rank M_phi =
dim phi^T S.  If some phi (over the algebraic closure) has rank 2,
scaling the phi-row degenerates S to S0 containing a line pair, and
canonical Koszul rank is lower semicontinuous, so rank(S) >=
rank(S0) >= 114.  If no phi has rank 2, det M_phi is a cubic in phi
whose zero locus has rank <= 1 throughout; either it has a line
component (forcing a pair in S, by the quotient argument in the doc)
or it is irreducible / identically zero (forcing rank M_phi <= 1 for
all phi, i.e. S is a line orbit: common image line or common row
space, L(S) >= 15 known-theorem).

This script only checks the computational ingredients on examples:
canonical ranks, det M_phi formulae, a rank-2 phi over F7 for the
companion (field-extension) example, and one degeneration S -> S0
with rank(S) >= rank(S0) >= 114.  It does not prove the theorem.
"""
import itertools, random, sys
from fractions import Fraction
sys.path.insert(0, ".")
from verify_canonical_koszul_dim3 import canon, vec


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def m_phi(S, phi):
    return [[sum(phi[p] * S[i][p * 3 + q] for p in range(3))
             for q in range(3)] for i in range(3)]


def rank_rational(M):
    A = [[Fraction(x) for x in row] for row in M]
    r = 0
    for c in range(3):
        piv = next((i for i in range(r, 3) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(3):
            if i != r and A[i][c]:
                f = A[i][c] / A[r][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    return r


if __name__ == "__main__":
    row_line = [vec([(0, 0)]), vec([(0, 1)]), vec([(0, 2)])]
    diag = [vec([(0, 0)]), vec([(1, 1)]), vec([(2, 2)])]
    # span(I, N, N^2), N = e01+e12 (tangent pair at e02)
    toeplitz = [[1, 0, 0, 0, 1, 0, 0, 0, 1],
                [0, 1, 1, 0, 0, 1, 0, 0, 0],
                [0, 0, 1, 0, 0, 0, 0, 0, 0]]
    ell = [vec([(0, 0)]), vec([(0, 1)]), vec([(1, 0)])]
    print("canon row-line/diag/toeplitz/L:",
          canon(row_line), canon(diag), canon(toeplitz), canon(ell))
    assert canon(row_line) == 105 and canon(ell) == 114
    assert canon(diag) >= 114 and canon(toeplitz) >= 114

    rng = random.Random(20261219)
    for _ in range(50):
        phi = [rng.randrange(-4, 5) for _ in range(3)]
        assert det3(m_phi(diag, phi)) == phi[0] * phi[1] * phi[2]
        assert det3(m_phi(toeplitz, phi)) == phi[0] ** 3
        assert det3(m_phi(row_line, phi)) == phi[0] ** 3
        assert det3(m_phi(ell, phi)) == 0
    print("det M_phi formulae: diag phi0*phi1*phi2, toeplitz/row-line "
          "phi0^3, L identically 0")

    # Degeneration example: phi = e2^* has rank 2 (row-2 projections
    # e0, e1; kernel spanned by X0).  S0 = span(X0, e20, e21)
    # contains the line pair span(e20, e21) and is not a line orbit.
    S = [vec([(0, 0), (1, 1)]), vec([(0, 1), (2, 0)]),
         vec([(1, 2), (2, 1)])]
    assert rank_rational(m_phi(S, [0, 0, 1])) == 2
    S0 = [S[0], vec([(2, 0)]), vec([(2, 1)])]
    print("degeneration example canon S, S0:", canon(S), canon(S0))
    assert canon(S) >= canon(S0) >= 114

    # Companion / field-extension example: no rank-2 phi over Q
    # (Krylov dimension), but rank-2 phi exist over the closure;
    # over F7 there are 48 projective-ish representatives.
    C = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]

    def matpow(M, n, p):
        R = [[int(i == j) for j in range(3)] for i in range(3)]
        for _ in range(n):
            R = [[sum(R[i][k] * M[k][j] for k in range(3)) % p
                  for j in range(3)] for i in range(3)]
        return [x for row in R for x in row]

    def rank_modp(M, p):
        A = [[x % p for x in row] for row in M]
        r = 0
        for c in range(3):
            piv = next((i for i in range(r, 3) if A[i][c] % p), None)
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = pow(A[r][c], -1, p)
            A[r] = [(x * inv) % p for x in A[r]]
            for i in range(3):
                if i != r and A[i][c]:
                    f = A[i][c]
                    A[i] = [(a - f * b) % p for a, b in zip(A[i], A[r])]
            r += 1
        return r

    comp = [matpow(C, i, 7) for i in range(3)]
    found = [phi for phi in itertools.product(range(7), repeat=3)
             if any(phi) and rank_modp(m_phi(comp, list(phi)), 7) == 2]
    print("companion over F7: rank-2 phi count", len(found))
    assert len(found) == 48
    print("PASS")
