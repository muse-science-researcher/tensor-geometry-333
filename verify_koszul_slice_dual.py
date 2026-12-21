#!/usr/bin/env python3
"""Dual of the canonical slice W (claim-047),
refining claim-046.

Setup as in verify_koszul_slice_canonical.py: S a
3-dimensional subspace of M_3, V = M_3/S (6-dimensional),
phi_ij = [E_ij] in V,
  Theta:   (Lambda^2 V)^3 -> Lambda^3 V (x) K^3,
           (omega_j) |-> (sum_j phi_ij ^ omega_j)_i,
  W = {Omega in Lambda^3 V : Omega (x) K^3 subset Im Theta}.
For generic S, W is the canonical 10-dimensional slice of
claim-046.  Let Theta^T be the transposed-index map
  Theta^T: (Lambda^2 V)^3 -> Lambda^3 V (x) K^3,
           (eta_i) |-> (sum_i phi_ij ^ eta_i)_j,
(same S, same V; only the roles of the two matrix indices
are swapped), and W^T its slice, defined the same way.
Pair Lambda^3 V with itself by the wedge product into
Lambda^6 V.  Measured here (mod 1000003):

  * W^T is always contained in the wedge-annihilator
    W^perp: every Omega in W and Omega' in W^T satisfy
    Omega ^ Omega' = 0.  This holds for all 16 named
    families of verify_koszul_families (with W, W^T
    defined by the all-components condition above, which
    for special S is smaller than a single slice), and
    for random generic S.
  * When Theta has full rank 45 (generic S and the
    rank-45 named families), dim W = dim W^T = 10 and
    the inclusion is an equality: W^perp = W^T.
    In particular the wedge pairing restricted to W has
    rank 8 with 2-dimensional radical W cap W^T
    (generic S; the skew family is exceptional, with
    W = W^T Lagrangian).
  * When Theta drops rank, dim W + dim W^T < 20 and the
    inclusion W^T subset W^perp is strict, by exactly
    the dimension count.

So W is not an isolated subspace: its dual is the same
construction with rows and columns exchanged, which also
explains claim-046's observation that W lies in every row
span while meeting each column span in 9 dimensions
(dually, W^T lies in every column span).  A structural
proof of the inclusion W^T subset W^perp is still open;
this is a computational verification.  Necessary-condition
exploration only; does not exclude r = 22.  Not
Lean-formalised.
"""
import itertools
import random

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator
from verify_koszul_direction0_kernel_types import wedge, rk
from verify_koszul_slice_canonical import nullspace

TRIPLES = list(itertools.combinations(range(6), 3))


def pair(a, b):
    tot = 0
    for i, ti in enumerate(TRIPLES):
        for j, tj in enumerate(TRIPLES):
            if set(ti) & set(tj):
                continue
            perm = list(ti) + list(tj)
            inv = sum(1 for x in range(6)
                      for y in range(x + 1, 6)
                      if perm[x] > perm[y])
            tot += ((-1) ** inv) * a[i] * b[j]
    return tot % P


def slice_all(S, transpose=False):
    """W (or W^T): Omega with Omega (x) e_i in the image
    for every component i, plus the map's rank."""
    annS = annihilator(S)
    phi = [[[annS[a][i * 3 + j] % P for a in range(6)]
            for j in range(3)] for i in range(3)]
    if transpose:
        phi = [[phi[j][i] for j in range(3)]
               for i in range(3)]
    cols = []
    for j in range(3):
        for pi in range(15):
            e = [1 if k == pi else 0 for k in range(15)]
            col = []
            for i in range(3):
                col += wedge(phi[i][j], e, 2)
            cols.append(col)
    eqs = []
    for a in nullspace(cols, 60):
        for i in range(3):
            eqs.append(a[i * 20:(i + 1) * 20])
    return nullspace(eqs, 20), rk(cols)


def perp(W):
    rows = [[pair([1 if k == t else 0 for k in range(20)], w)
             for t in range(20)] for w in W]
    return nullspace(rows, 20)


def check(S, label):
    W, r = slice_all(S)
    Wt, rt = slice_all(S, transpose=True)
    Wp = perp(W)
    assert all(pair(a, b) == 0 for a in W for b in Wt), label
    assert rk(Wp + Wt) == len(Wp), label  # W^T subset W^perp
    if r == 45:
        assert rt == 45 and len(W) == len(Wt) == 10, label
        assert rk(Wp + Wt) == 10, label  # equality
    else:
        assert len(W) + len(Wt) < 20, label
        assert len(Wp) > len(Wt), label  # strict
    return W, Wt, r


def main():
    rng = random.Random(20261222)
    for trial in range(4):
        if trial == 0:
            S = vk.families()['generic']
        else:
            S = [[rng.randrange(50) for _ in range(9)]
                 for _ in range(3)]
            if rk(S) < 3:
                continue
        W, Wt, r = check(S, f'generic trial {trial}')
        assert r == 45
        # Pairing on W: rank 8, radical W cap W^T of dim 2.
        M = [[pair(a, b) for b in W] for a in W]
        assert rk(M) == 8
        assert len(W) + len(Wt) - rk(W + Wt) == 2
    print('generic S: W^perp = W^T (dim 10), pairing on W '
          'rank 8, radical W cap W^T dim 2')

    for name, S in vk.families().items():
        W, Wt, r = check(S, name)
        if name == 'skew':
            # Exceptional: W = W^T, Lagrangian.
            assert rk(W + Wt) == 10
            assert all(pair(a, b) == 0
                       for a in W for b in W)
    print('all 16 named families: W^T subset W^perp, '
          'equality iff Theta rank 45 (skew: W = W^T '
          'Lagrangian)')
    print('PASS')


if __name__ == '__main__':
    main()
