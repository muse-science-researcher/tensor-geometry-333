#!/usr/bin/env python3
"""Direction-0 kernel types for a fixed-image-line middle
factor (claim-045), refining claim-044.

Setup as in verify_koszul_direction0_criterion.py: middle
factor T supported in column 0, S generic, V = M_3/S
(6-dimensional), phi_ij = [E_ij] in V.  Direction 0 is
(Theta, Theta) followed by id (x) rho, where

  Theta: (Lambda^2 V)^3 -> Lambda^3 V (x) K^3,
         (omega_j) |-> (sum_j phi_ij ^ omega_j)_i,

and rho = (rho_1, rho_2): K^6 -> M_3/Y, e_i in summand k
mapping to [E_ki], so dim ker rho = m(Y) = dim(Y cap R)
with R the rows-1,2-supported matrices.  Hence

  ker(direction 0) ~= Im(Theta (+) Theta)
                      cap (Lambda^3 V (x) ker rho)

provided Theta is injective.  Measured here (mod 1000003,
seeded generic S, several draws):

  * Theta is injective (rank 45 of 45) for generic S.
    (For special S this can fail; claim-044's S = diag
    counterexample has direction-0 rank 84 at m = 0.)
  * Slice lemma (measured): for every nonzero u in K^6,
    dim{Omega in Lambda^3 V : Omega (x) u lies in
    Im(Theta (+) Theta)} = 10.  In particular each
    relation in ker rho contributes a 10-dimensional
    slice of kernel, so m >= 1 forces direction-0
    rank <= 80, and m = 0 gives rank 90.  An explicit
    construction of the 10-dimensional slice is open
    (it is neither eta ^ Lambda^2 V for any eta nor
    Lambda^3 of a hyperplane: both tested, dimension 0
    of such eta / hyperplane support).
  * Kernel dimension depends only on the type
    (m, a, b) of U = ker rho, where
    a = dim(U cap (K^3 (+) 0)), b = dim(U cap (0 (+) K^3)):
    random U of each type (3 draws each) give
      m=1: 10 (any position)
      m=2: 20 if a=b=0 or a=b=1, 26 if concentrated
           in one summand (a=2 or b=2)
      m=3: 33 if a=b=0, 36 if (a,b)=(2,1)/(1,2),
           45 if concentrated (a=3 or b=3)
    and beyond the Y-realised range m<=3:
      m=4: 50 generic (a=b=1), 52 at (2,2), 55 at (3,1)
      m=5: 70 generic (a=b=2);  m=6: 90.
    So direction-0 rank = 90 - f(m,a,b) with f as above;
    this recovers claim-044's values 90/80/70/64/57/54/45
    and shows they depend on Y only through (m,a,b).
    Note f is not 10m beyond m=2 non-concentrated:
    slices for independent relations overlap less /
    concentrated relations interact (g(p) :=
    dim Im(Theta) cap (Lambda^3 V (x) W), dim W = p in
    one K^3, is 0/10/26/45 for p = 0/1/2/3).

Necessary-condition exploration only; does not exclude
r = 22.  Not Lean-formalised.
"""
import itertools
import random

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator, rank_mod


def rk(vs):
    return rank_mod([v[:] for v in vs]) if vs else 0


def wedge(u, coords, deg):
    src = list(itertools.combinations(range(6), deg))
    dst = list(itertools.combinations(range(6), deg + 1))
    out = [0] * len(dst)
    for si, s in enumerate(src):
        if not coords[si]:
            continue
        for a in range(6):
            if a in s or not u[a]:
                continue
            t = tuple(sorted(s + (a,)))
            sign = (-1) ** sum(1 for x in s if x < a)
            out[dst.index(t)] = (out[dst.index(t)]
                                 + sign * u[a] * coords[si]) % P
    return out


def theta_image(S):
    annS = annihilator(S)
    phi = [[[annS[a][i * 3 + j] % P for a in range(6)]
            for j in range(3)] for i in range(3)]
    cols = []
    for j in range(3):
        for pi in range(15):
            e = [0] * 15
            e[pi] = 1
            col = []
            for i in range(3):
                col += wedge(phi[i][j], e, 2)
            cols.append(col)
    return cols


def inter_dim(im, Ubasis):
    vecs = im[:]
    for u in Ubasis:
        for t in range(20):
            v = [0] * 120
            for s in range(6):
                v[s * 20 + t] = u[s] % P
            vecs.append(v)
    return rk(im) + 20 * len(Ubasis) - rk(vecs)


def main():
    rng = random.Random(20261221)
    # Theta injective for several generic S draws.
    for trial in range(4):
        if trial == 0:
            S = vk.families()['generic']
        else:
            S = [[rng.randrange(20) for _ in range(9)]
                 for _ in range(3)]
            if rk(S) < 3:
                continue
        cols = theta_image(S)
        assert rk(cols) == 45, rk(cols)
    print('Theta injective (rank 45/45) for generic S draws')

    cols = theta_image(vk.families()['generic'])
    im = [c + [0] * 60 for c in cols] + \
         [[0] * 60 + c for c in cols]
    assert rk(im) == 90

    def randU(supports):
        while True:
            U = []
            for sup in supports:
                v = [0] * 6
                for s in sup:
                    v[s] = rng.randrange(P)
                U.append(v)
            if rk(U) == len(supports):
                return U

    # Slice lemma: dim{Omega : Omega (x) u in Im} = 10
    # for every nonzero u (random + coordinate + summand).
    us = [[1 if i == j else 0 for i in range(6)]
          for j in range(6)]
    us += [[rng.randrange(P) for _ in range(6)]
           for _ in range(6)]
    for u in us:
        assert inter_dim(im, [u]) == 10, u
    print('slice lemma: every nonzero u in K^6 has '
          '10-dimensional Omega-slice in Im(Theta (+) Theta)')

    A, B, AB = range(3), range(3, 6), range(6)
    cases = [('m1 generic', [AB], 10),
             ('m1 summand', [A], 10),
             ('m2 generic', [AB, AB], 20),
             ('m2 split 1+1', [A, B], 20),
             ('m2 concentrated', [A, A], 26),
             ('m3 generic', [AB, AB, AB], 33),
             ('m3 split 2+1', [A, A, B], 36),
             ('m3 concentrated', [A, A, A], 45),
             ('m4 generic a=b=1', [A, B, AB, AB], 50),
             ('m4 split 2+2', [A, A, B, B], 52),
             ('m4 split 3+1', [A, A, A, B], 55),
             ('m5 generic a=b=2', [A, A, B, B, AB], 70)]
    for name, sup, expect in cases:
        vals = [inter_dim(im, randU(sup)) for _ in range(3)]
        assert vals == [expect] * 3, (name, vals)
        print(f'{name}: kernel dimension {expect} '
              f'(3 random U)')
    full = [[1 if i == j else 0 for i in range(6)]
            for j in range(6)]
    assert inter_dim(im, full) == 90
    print('m6: kernel dimension 90')
    print('PASS')


if __name__ == '__main__':
    main()
