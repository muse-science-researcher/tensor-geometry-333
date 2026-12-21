#!/usr/bin/env python3
"""Explicit overlap family proving the 78 pre-drop (claim-043).

Claim-042 decomposed the direction-1 p=2 Koszul image for a
fixed-image-line middle factor by k-multidegree as 6+33+33+6
and reduced the structural bound rank <= 78 to exhibiting a
3-dimensional overlap A cap B in each mixed component, where
A is the cross-omega piece (27-dim domain) and B the
pure-omega piece (9-dim domain).  This script verifies the
explicit family; the hand proof is in docs/capacity-profile.md
(claim-043 section).  Summary, for the (2,1) component
V = (Lambda^2 J (x) J) (x) M_3/S, J = K^3 (j-index),
omega_m = e_{m+1} wedge e_{m+2} (cyclic), after normalising
the gamma sectors of U^perp so sector k=1 has rows r_{c,1}=e_c
and sector k=2 has r_{c,2}=e_c (open condition on U):

  * B is spanned by b_{m,i} = omega_m (x) sum_j e_{j,2} (x)
    [E_{i,j}] in the quotient M_3/S.
  * For s in S define Phi(s) = sum_{m,i} s_{i,m} b_{m,i},
    i.e. B-coefficient matrix beta_{m,i} = s_{i,m} (beta = s^T).
  * Phi(s) lies in A: the cross-omega domain element with
    coefficients alpha_{j1,q,i} = -eps_{j1,q,m} s_{i,m}
    (m the third index, alpha = 0 if j1 = q; omega =
    e_{j1,1} wedge e_{q,2}, gamma sector k=1 index i) maps
    to Phi(s).  Indeed its (omega_{m'}, q) component
    representative differs from Phi(s)'s representative
    s E_{m',q} by exactly -delta_{m',q} s, which is zero in
    M_3/S because s in S.  This is a polynomial identity in
    the entries of s, checked below on random s over
    mod 1000003 (and it is a short case check by hand).
  * Phi is injective on the open set where s |-> Phi(s) has
    rank 3 (witnessed below; e.g. it fails only if S contains
    the rank-1 column matrices s E_{m,q}).  Hence
    dim(A cap B) >= 3, dim(A+B) <= 27+9-3 = 33, and with the
    extreme components <= 6+6 the direction-1 rank is <= 78.
    The (1,2) component is identical with k=1,2 swapped.
  * Sector normalisation and Phi-injectivity are open
    conditions on (S, U) in the Grassmannian product, the
    witness below shows the open set is nonempty, and
    {Koszul rank <= 78} is Zariski closed; hence rank <= 78
    for ALL partners S, U (fixed middle factor), matching
    claim-042's arbitrary-partner measurements.  Direction 2
    is the same argument cyclically permuted.

Status: hand proof (PROVEN_INFORMAL) with computational
verification of the identity and the open-set witness.
Not Lean-formalised.  Does not exclude r = 22: the remaining
direction stays at 90 for generic partners.
"""
import random

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator, rank_mod, residual
from verify_koszul_78_decomposition import koszul_matrix


def eps(a, b, c):
    if len({a, b, c}) < 3:
        return 0
    return 1 if (a, b, c) in [(0, 1, 2), (1, 2, 0),
                              (2, 0, 1)] else -1


def E(i, j):
    m = [[0] * 3 for _ in range(3)]
    m[i][j] = 1
    return m


def madd(A, B, s=1):
    return [[(A[i][j] + s * B[i][j]) % P for j in range(3)]
            for i in range(3)]


def identity_check():
    """(omega_m', q) component of A(alpha(s)) minus Phi(s)
    equals -delta_{m',q} s as matrices, for arbitrary s."""
    rng = random.Random(20261221)
    for _ in range(20):
        s = [[rng.randrange(P) for _ in range(3)]
             for _ in range(3)]
        for mp in range(3):
            for q in range(3):
                Y = [[0] * 3 for _ in range(3)]
                for j1 in range(3):
                    if j1 == q:
                        continue
                    m = 3 - j1 - q
                    for i in range(3):
                        alpha = -eps(j1, q, m) * s[i][m]
                        for j in range(3):
                            if j == j1 or 3 - j - j1 != mp:
                                continue
                            sign = 1 if (j - j1) % 3 == 2 \
                                else -1
                            Y = madd(Y, E(i, j),
                                     alpha * sign)
                phi = [[0] * 3 for _ in range(3)]
                for i in range(3):
                    phi = madd(phi, E(i, q), s[i][mp])
                diff = madd(Y, phi, -1)
                expect = [[(-s[i][j]) % P if mp == q else 0
                           for j in range(3)]
                          for i in range(3)]
                assert diff == expect, (mp, q)
    print('identity: A(alpha(s)) - Phi(s) = -delta_{m,q} s '
          'as representatives (20 random s, mod 1000003)')


def abstract_pieces(S):
    """A, B, Phi(s basis) as vectors in V = (Lambda^2 J x J)
    x M_3/S, coordinates (m, q, a), a via annihilator(S)."""
    Pm = annihilator(S)

    def vec(entries):
        v = [0] * 54
        for (m, q), mat in entries.items():
            for a in range(6):
                v[(m * 3 + q) * 6 + a] = sum(
                    Pm[a][i * 3 + j] * mat[i][j]
                    for i in range(3) for j in range(3)) % P
        return v

    A = []
    for j1 in range(3):
        for q in range(3):
            for i in range(3):
                ent = {}
                for j in range(3):
                    if j == j1:
                        continue
                    m = 3 - j - j1
                    sign = 1 if (j - j1) % 3 == 2 else -1
                    ent[(m, q)] = madd(
                        ent.get((m, q), [[0] * 3] * 3),
                        E(i, j), sign)
                A.append(vec(ent))
    B = []
    for m in range(3):
        for i in range(3):
            B.append(vec({(m, j): E(i, j) for j in range(3)}))
    phis = []
    for srow in S:
        s = [[srow[i * 3 + j] for j in range(3)]
             for i in range(3)]
        ent = {}
        for m in range(3):
            for i in range(3):
                for j in range(3):
                    ent[(m, j)] = madd(
                        ent.get((m, j), [[0] * 3] * 3),
                        E(i, j), s[i][m])
        phis.append(vec(ent))
        # Phi(s) = sum beta_{m,i} b_{m,i}, beta = s^T, and
        # Phi(s) in A via alpha coefficients: checked by
        # rank, the explicit alpha is the identity above.
        assert rank_mod(B + [phis[-1]]) == rank_mod(B)
        assert rank_mod(A + [phis[-1]]) == rank_mod(A)
    return A, B, phis


def main():
    identity_check()
    fams = vk.families()
    S, fix = fams['generic'], fams['fixed-image-line']
    U = vk.families()['generic']
    # Sector normalisation witness for U: annihilator rows
    # 0-2 are sector k=1 (row 2 zero, row 1 = e_c), rows 3-5
    # sector k=2 (row 1 zero, row 2 = e_c).
    Rm = annihilator(U)
    for c in range(3):
        assert Rm[c][6:9] == [0, 0, 0]
        assert Rm[c][3:6] == [1 if j == c else 0
                              for j in range(3)]
        assert Rm[c + 3][3:6] == [0, 0, 0]
        assert Rm[c + 3][6:9] == [1 if j == c else 0
                                  for j in range(3)]
    A, B, phis = abstract_pieces(S)
    ra, rb, rab = rank_mod(A), rank_mod(B), rank_mod(A + B)
    rphi = rank_mod(phis)
    assert (ra, rb, rab, rphi) == (27, 9, 33, 3), \
        (ra, rb, rab, rphi)
    print('witness: sector normalisation holds, '
          'dim A=27, dim B=9, dim(A+B)=33, Phi injective '
          '(rank 3); overlap >= 3 in each mixed component')
    # Actual Koszul ranks for the witness triple.
    T = residual(annihilator(S), annihilator(fix), Rm)
    ranks = [rank_mod(koszul_matrix(T, order)[0])
             for order in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]]
    assert ranks == [90, 78, 78], ranks
    print(f'witness Koszul ranks {ranks}; bound <=78 in '
          'directions 1,2 for all partners by openness + '
          'closedness (hand argument in docstring/docs)')
    print('PASS')


if __name__ == '__main__':
    main()
