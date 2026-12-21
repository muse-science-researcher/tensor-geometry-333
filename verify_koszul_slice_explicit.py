#!/usr/bin/env python3
"""Explicit construction of the canonical slice W
(claim-049), closing the open point of claims 045-048.
The construction was contributed in thread 8336 post
>>88 and is re-derived and checked here.

Setup as in verify_koszul_slice_dual.py: Phi = (phi_ij)
a 3x3 matrix of vectors in a 6-dimensional V,
Theta(omega_j) = (sum_j phi_ij ^ omega_j)_i,
W = {Omega in Lambda^3 V : Omega (x) K^3 subset
Im Theta}, W^T the transposed-index analogue, pairing
by wedge into Lambda^6 V.  Claim-048: W^T subset
W^perp for arbitrary Phi (6 invertible).

Construction.  For a column multiset J = (j1<=j2<=j3),

  D_J = sum_{sigma in S3} sgn(sigma)
        phi_{sigma(1),j1} ^ phi_{sigma(2),j2}
        ^ phi_{sigma(3),j3},

10 elements (J ranges over Sym^3 of the column index
set; D_J is invariant under permuting J, and repeated
columns do not vanish: D_{(j,j,j)} =
6 phi_{1j} ^ phi_{2j} ^ phi_{3j}; in row order
D_{(1,2,3)} is the permanent-type sum
sum_tau phi_{1,tau(1)} ^ phi_{2,tau(2)} ^
phi_{3,tau(3)}).  Dually, for a row multiset I,

  E_I = sum_sigma sgn(sigma)
        phi_{i1,sigma(1)} ^ phi_{i2,sigma(2)}
        ^ phi_{i3,sigma(3)}.

Claim: D_J in W and E_I in W^T for arbitrary Phi.
Proof (checked step by step below with explicit
lifts): fix i and put

  alpha_{i,j} = sum_{k: j_k=j} sum_{sigma: sigma(k)=i}
    sgn(sigma) (-1)^{k-1}
    ^_{t != k, t ascending} phi_{sigma(t),j_t}.

For p = i, sum_j phi_{p,j} ^ alpha_{i,j} = D_J
(cofactor expansion along the terms with sigma(k)=i).
For p != i it is the same graded determinant of the
matrix with row i replaced by row p: swapping the
values i,p in sigma flips sgn(sigma) and leaves every
factor unchanged, so the sum is 0.  Hence
sum_j phi_{p,j} ^ alpha_{i,j} = delta_{p,i} D_J for
all p, i, i.e. D_J in W.  The transposed formula
gives lifts B_{i,j} with sum_i phi_{i,q} ^ B_{i,j} =
delta_{q,j} E_I, i.e. E_I in W^T.

Dimension count: span{D_J} subset W and
span{E_I} subset W^T subset W^perp (claim-048).  Both
families having rank 10 is an open condition on Phi
(one integer example mod 1000003 below has rank 10,
so it holds for generic Phi over Q); then
10 <= dim W and 10 <= dim W^perp = 20 - dim W force
dim W = 10 and W = span{D_J}, and likewise
W^T = span{E_I}.  The 10 is dim Sym^3(K^3).  This
explains claim-046's u-independence and dim 10
without any S-origin assumption on Phi.

Generating form (checked): with v_i(t) = sum_j t_j
phi_{i,j}, v_1(t) ^ v_2(t) ^ v_3(t) =
sum_J t^J D_J / m_J, m_J the multiplicity factorial
of J; dually for E_I.  So W is spanned by the
coefficients of that cubic curve.

Radical: pairing on W in the D basis (Gram matrix
D_J ^ D_{J'}) has rank 8 generically, so the radical
W cap W^T = ker(Gram_D) is 2-dimensional
(claim-047); an explicit basis of the radical is
still open.  The naive trace candidates sum_j
D_{(j,j,j)} and sum_i E_{(i,i,i)} are not in the
radical (checked: each lies in only one of W, W^T).

Necessary-condition exploration only; does not
exclude r = 22.  Not Lean-formalised.
"""
import itertools
import random
from collections import Counter
from math import factorial

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator
from verify_koszul_direction0_kernel_types import rk
from verify_koszul_slice_dual import slice_all
from verify_koszul_slice_dual_proof import (
    slice_of_phi, wedge_coords)

MULTIS = list(itertools.combinations_with_replacement(
    range(3), 3))
PERMS = list(itertools.permutations(range(3)))


def sgn(sigma):
    inv = sum(1 for a in range(3) for b in range(a + 1, 3)
              if sigma[a] > sigma[b])
    return -1 if inv % 2 else 1


def wedge3(a, b, c):
    return wedge_coords(wedge_coords(a, 1, b, 1), 2, c, 1)


def add(*vs):
    out = [0] * 20
    for v in vs:
        out = [(a + b) % P for a, b in zip(out, v)]
    return out


def scale(c, v):
    return [(c * a) % P for a in v]


def D_of(phi, J):
    out = [0] * 20
    for s in PERMS:
        w = wedge3(phi[s[0]][J[0]], phi[s[1]][J[1]],
                   phi[s[2]][J[2]])
        out = add(out, scale(sgn(s), w))
    return out


def E_of(phi, I):
    out = [0] * 20
    for s in PERMS:
        w = wedge3(phi[I[0]][s[0]], phi[I[1]][s[1]],
                   phi[I[2]][s[2]])
        out = add(out, scale(sgn(s), w))
    return out


def alpha_of(phi, J, i, j):
    """Lift in Lambda^2 V from the proof, for D_J."""
    out = [0] * 15
    for k in range(3):
        if J[k] != j:
            continue
        rest = [t for t in range(3) if t != k]
        for s in PERMS:
            if s[k] != i:
                continue
            w = wedge_coords(phi[s[rest[0]]][J[rest[0]]], 1,
                             phi[s[rest[1]]][J[rest[1]]], 1)
            c = sgn(s) * (-1) ** k
            out = [(a + c * b) % P for a, b in zip(out, w)]
    return out


def B_of(phi, I, i, j):
    """Transposed lift in Lambda^2 V, for E_I."""
    out = [0] * 15
    for k in range(3):
        if I[k] != i:
            continue
        rest = [t for t in range(3) if t != k]
        for s in PERMS:
            if s[k] != j:
                continue
            w = wedge_coords(phi[I[rest[0]]][s[rest[0]]], 1,
                             phi[I[rest[1]]][s[rest[1]]], 1)
            c = sgn(s) * (-1) ** k
            out = [(a + c * b) % P for a, b in zip(out, w)]
    return out


def check_lifts(phi, label):
    for J in MULTIS:
        d = D_of(phi, J)
        for i in range(3):
            for p in range(3):
                s = [0] * 20
                for j in range(3):
                    w = wedge_coords(
                        phi[p][j], 1,
                        alpha_of(phi, J, i, j), 2)
                    s = add(s, w)
                assert s == (d if p == i else [0] * 20), \
                    (label, 'D lift', J, i, p)
    for I in MULTIS:
        e = E_of(phi, I)
        for j in range(3):
            for q in range(3):
                s = [0] * 20
                for i in range(3):
                    w = wedge_coords(
                        phi[i][q], 1,
                        B_of(phi, I, i, j), 2)
                    s = add(s, w)
                assert s == (e if q == j else [0] * 20), \
                    (label, 'E lift', I, j, q)


def pair(a, b):
    return wedge_coords(a, 3, b, 3)[0]


def main():
    rng = random.Random(20261222)

    # Explicit lifts: arbitrary and degenerate Phi.
    for trial in range(3):
        phi = [[[rng.randrange(P) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        check_lifts(phi, f'arbitrary Phi {trial}')
    zero = [[[0] * 6 for _ in range(3)] for _ in range(3)]
    check_lifts(zero, 'zero Phi')
    v = [rng.randrange(P) for _ in range(6)]
    rank_one = [[[((i + 1) * (j + 2) * x) % P for x in v]
                 for j in range(3)] for i in range(3)]
    check_lifts(rank_one, 'rank-one Phi')
    print('explicit alpha/B lifts: '
          'sum_j phi_pj ^ alpha_ij = delta_pi D_J and '
          'sum_i phi_iq ^ B_ij = delta_qj E_I for '
          'arbitrary + degenerate Phi, all J, I')

    # Generic Phi: rank 10, span = W / W^T, pairing.
    for trial in range(3):
        phi = [[[rng.randrange(P) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        Ds = [D_of(phi, J) for J in MULTIS]
        Es = [E_of(phi, I) for I in MULTIS]
        W = slice_of_phi(phi)
        Wt = slice_of_phi(phi, transpose=True)
        assert rk(Ds) == 10 and rk(Es) == 10
        assert len(W) == 10 and len(Wt) == 10
        assert rk(W + Ds) == 10 and rk(Wt + Es) == 10
        assert all(pair(a, b) == 0 for a in Ds for b in Es)
        gram = [[pair(a, b) for b in Ds] for a in Ds]
        assert rk(gram) == 8, rk(gram)
        assert len(W) + len(Wt) - rk(W + Wt) == 2
        # D_{(j,j,j)} = 6 phi_1j ^ phi_2j ^ phi_3j;
        # D_{(1,2,3)} permanent form.
        for j in range(3):
            assert Ds[MULTIS.index((j, j, j))] == scale(
                6, wedge3(phi[0][j], phi[1][j], phi[2][j]))
        perm_form = [0] * 20
        for s in PERMS:
            perm_form = add(perm_form, wedge3(
                phi[0][s[0]], phi[1][s[1]], phi[2][s[2]]))
        assert Ds[MULTIS.index((0, 1, 2))] == perm_form
        # Generating identity, random t and s.
        t = [rng.randrange(P) for _ in range(3)]
        vs = [[sum(t[j] * phi[i][j][k] for j in range(3)) % P
               for k in range(6)] for i in range(3)]
        rhs = [0] * 20
        for J, d in zip(MULTIS, Ds):
            m = 1
            for c in Counter(J).values():
                m *= factorial(c)
            coef = 1
            for j in J:
                coef = coef * t[j] % P
            rhs = add(rhs, scale(
                coef * pow(m, -1, P) % P, d))
        assert wedge3(vs[0], vs[1], vs[2]) == rhs
        # Trace candidates are not in the radical.
        tr_d = add(*[Ds[MULTIS.index((j, j, j))]
                     for j in range(3)])
        tr_e = add(*[Es[MULTIS.index((i, i, i))]
                     for i in range(3)])
        assert rk(W + [tr_d]) == 10
        assert rk(Wt + [tr_d]) == 11
        assert rk(Wt + [tr_e]) == 10
        assert rk(W + [tr_e]) == 11
    print('generic Phi (3 draws): rank D = rank E = 10, '
          'span D = W, span E = W^T, D-E pairing zero, '
          'Gram_D rank 8, radical dim 2, generating '
          'identity holds, trace candidates not radical')

    # S-origin generic example agrees with slice_all.
    S = vk.families()['generic']
    annS = annihilator(S)
    phi = [[[annS[a][i * 3 + j] % P for a in range(6)]
            for j in range(3)] for i in range(3)]
    Ds = [D_of(phi, J) for J in MULTIS]
    Es = [E_of(phi, I) for I in MULTIS]
    W, _ = slice_all(S)
    Wt, _ = slice_all(S, transpose=True)
    assert rk(Ds) == 10 and rk(W + Ds) == len(W) == 10
    assert rk(Es) == 10 and rk(Wt + Es) == len(Wt) == 10
    print('S-origin generic: span D = W, span E = W^T '
          '(slice_all comparison)')
    print('PASS')


if __name__ == '__main__':
    main()
