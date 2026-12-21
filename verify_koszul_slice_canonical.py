#!/usr/bin/env python3
"""Canonical slice W for direction 0 (claim-046),
refining claim-045's slice lemma.

Setup as in verify_koszul_direction0_kernel_types.py:
middle factor fixed-image-line, S generic, V = M_3/S,
Theta: (Lambda^2 V)^3 -> Lambda^3 V (x) K^3,
(omega_j) |-> (sum_j phi_ij ^ omega_j)_i, phi_ij = [E_ij].

Claim-045 measured dim{Omega : Omega (x) u in
Im(Theta (+) Theta)} = 10 for every nonzero u in K^6.
Measured here (mod 1000003):

  * The slice does not depend on u at all: for generic S
    (several draws, coordinate + random u, both K^3 copies)
    every slice equals one canonical 10-dimensional
    subspace W of Lambda^3 V.  Equivalently
    W (x) K^6 is contained in Im(Theta (+) Theta)
    (a 60-dimensional piece of the 90-dimensional image),
    and W = {Omega : Omega (x) K^3 subset Im(Theta)}.
    So the direction-0 kernel always contains W (x) ker rho
    (dimension 10m), and claim-045's excess
    f(m,a,b) - 10m (0 for m<=2 non-concentrated; 6 at
    m=2 concentrated; 3/6/15 at m=3 generic/split/
    concentrated; 10/12/15 at m=4; 20 at m=5; 30 at m=6)
    is exactly the part of the kernel outside W (x) U.
  * W is contained in each row span
    span{phi_ij ^ eta : j, eta in Lambda^2 V} (rank 19),
    but the intersection of the three row spans is
    17-dimensional, strictly larger than W; the column
    spans meet W in only 9 dimensions each.  W is not
    isotropic for the wedge pairing Lambda^3 V x
    Lambda^3 V -> Lambda^6 V (not Lagrangian).
  * Genericity of S is essential for u-independence:
    for the diag and circulant families the slice
    dimension depends on u (11 vs 7, resp. 7 vs 11 for
    u = e_0 vs u = (1,1,1)); families with Theta rank
    45/45 tested here all have slice dimension 10.

An explicit construction of W is still open.
Necessary-condition exploration only; does not exclude
r = 22.  Not Lean-formalised.
"""
import itertools
import random

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator
from verify_koszul_direction0_kernel_types import (
    theta_image, wedge, rk)


def nullspace(rows, ncols):
    M = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M))
                  if M[i][c] % P), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], -1, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % P
                        for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    basis = []
    for f in [c for c in range(ncols) if c not in piv]:
        x = [0] * ncols
        x[f] = 1
        for i, c in enumerate(piv):
            x[c] = (-M[i][f]) % P
        basis.append(x)
    return basis


def slice_basis(ann, u, copies):
    rows = [[sum(u[s] * w[s * 20 + t] for s in range(copies))
             % P for t in range(20)] for w in ann]
    return nullspace(rows, 20)


def main():
    rng = random.Random(20261221)
    for trial in range(3):
        if trial == 0:
            S = vk.families()['generic']
        else:
            S = [[rng.randrange(50) for _ in range(9)]
                 for _ in range(3)]
            if rk(S) < 3:
                continue
        cols = theta_image(S)
        assert rk(cols) == 45
        ann1 = nullspace(cols, 60)
        W = slice_basis(ann1, [1, 0, 0], 3)
        assert len(W) == 10, len(W)
        us = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 2, 3],
              [rng.randrange(P) for _ in range(3)]]
        for u in us:
            B = slice_basis(ann1, u, 3)
            assert len(B) == 10 and rk(B + W) == 10, u
        # Two copies: same W for u in K^6.
        im = [c + [0] * 60 for c in cols] + \
             [[0] * 60 + c for c in cols]
        ann2 = nullspace(im, 120)
        for u in ([1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0],
                  [1, 2, 3, 4, 5, 6]):
            B = slice_basis(ann2, u, 6)
            assert len(B) == 10 and rk(B + W) == 10, u
    print('slice is u-independent: one canonical '
          '10-dimensional W, W (x) K^6 in Im(Theta (+) Theta)')

    S = vk.families()['generic']
    cols = theta_image(S)
    ann1 = nullspace(cols, 60)
    W = slice_basis(ann1, [1, 0, 0], 3)
    annS = annihilator(S)
    phi = [[[annS[a][i * 3 + j] % P for a in range(6)]
            for j in range(3)] for i in range(3)]
    basis2 = []
    for idx in range(15):
        e = [0] * 15
        e[idx] = 1
        basis2.append(e)
    rowspans = [[wedge(phi[i][j], e, 2)
                 for j in range(3) for e in basis2]
                for i in range(3)]
    colspans = [[wedge(phi[i][j], e, 2)
                 for i in range(3) for e in basis2]
                for j in range(3)]
    for v in rowspans:
        assert rk(v) == 19 and rk(v + W) == 19
    for v in colspans:
        assert rk(v) == 19
        assert rk(v) + len(W) - rk(v + W) == 9
    # Intersection of the three row spans: 17 > dim W.
    inter = nullspace(nullspace(rowspans[0], 20)
                      + nullspace(rowspans[1], 20), 20)
    inter = nullspace(nullspace(inter, 20)
                      + nullspace(rowspans[2], 20), 20)
    assert len(inter) == 17, len(inter)
    print('W in each row span (rank 19); row-span '
          'intersection 17-dimensional; column spans '
          'meet W in 9')

    triples = list(itertools.combinations(range(6), 3))

    def pair(a, b):
        tot = 0
        for i, ti in enumerate(triples):
            for j, tj in enumerate(triples):
                if set(ti) & set(tj):
                    continue
                perm = list(ti) + list(tj)
                inv = sum(1 for x in range(6)
                          for y in range(x + 1, 6)
                          if perm[x] > perm[y])
                tot += ((-1) ** inv) * a[i] * b[j]
        return tot % P
    assert any(pair(a, b) for a in W for b in W)
    print('W is not wedge-isotropic (not Lagrangian)')

    # Special S: slice dimension depends on u.
    expect = {'diag': (11, 7), 'circulant': (7, 11)}
    for name, S2 in vk.families().items():
        c2 = theta_image(S2)
        a2 = nullspace(c2, 60)
        dims = tuple(len(slice_basis(a2, u, 3))
                     for u in ([1, 0, 0], [1, 1, 1]))
        if rk(c2) == 45:
            assert dims == (10, 10), (name, dims)
        if name in expect:
            assert dims == expect[name], (name, dims)
    print('special S (diag/circulant): slice dimension '
          'depends on u; Theta-rank-45 families: 10')
    print('PASS')


if __name__ == '__main__':
    main()
