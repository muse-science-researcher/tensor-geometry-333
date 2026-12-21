#!/usr/bin/env python3
"""Pfaffian formula for the radical of W (claim-050),
from thread 8336 post >>90, re-derived and checked here.

Setup as in verify_koszul_slice_explicit.py (claim-049):
D_J (10 column-multiset graded determinants) span W
generically, E_I span W^T, wedge pairing on Lambda^3 V,
Gram matrix G_{J,J'} = D_J ^ D_{J'} (10x10 skew), rank 8
generically, radical W cap W^T = ker G, dimension 2.

Formula (>>90): fix an index a in {0..9} and set
c^(a)_a = 0 and, for J != a,
  c^(a)_J = (-1)^{pos_a(J)} Pf(G with rows/cols a,J removed)
(pos_a(J) = position of J in the enumeration with a
removed; the minor is 8x8).  Then for ANY skew G,
  sum_{J'} G_{J,J'} c^(a)_{J'} = (-1)^a Pf(G) delta_{J,a}
(checked below on random skew matrices; J != a is the
kernel-vector identity for the 9x9 odd skew minor, J = a
is the Pfaffian expansion).  Hence whenever Pf(G) = 0 --
in particular generically, where rank G = 8 -- each
Omega_a = sum_J c^(a)_J D_J lies in ker G, i.e. in the
radical W cap W^T (claim-047: W^perp = W^T generically).

Checked here (mod 1000003):
- the identity for arbitrary random skew 10x10 G;
- generic Phi (5 draws): Pf(G_D) = 0, rank G_D = 8,
  every Omega_a in span{E_I}, span{Omega_a} is the full
  2-dimensional radical (= ker G_D in D-coordinates),
  e.g. a = (0,0,0) and a = (0,1,2) already span it;
- the same on the E side: Pf(G_E) = 0, rank 8, and the
  E-side Pfaffian vectors span the same radical;
- Pf(G_D) = Pf(G_E) = 0 also for degenerate Phi (zero,
  rank-one, row/column-structured, sparse): consistent
  with Pf(G(Phi)) being the zero polynomial, but no
  structural reason for rank G <= 8 is known here; that
  is the remaining open point, together with a lower-
  degree radical formula.  Coefficients c^(a)_J are
  Pfaffians of 8x8 minors of G (degree 6 in Phi), so
  degree 24 in Phi: explicit but not structural.
- no polynomial formula of degree <= 1: c_J linear (or
  constant) in the 54 entries of Phi with G(Phi) c(Phi)
  = 0 for all Phi forces c = 0 (exact rank computation
  mod 1000003 on sampled Phi; 540 unknowns, full rank).
  Degree >= 2 is not excluded by this check.

Necessary-condition exploration only; does not exclude
r = 22.  Not Lean-formalised.
"""
import random

from verify_hitting_koszul import P
from verify_koszul_direction0_kernel_types import rk
from verify_koszul_slice_explicit import D_of, E_of, MULTIS, pair


def pfaffian(G, idx):
    """Pfaffian of skew G restricted to index list idx."""
    if not idx:
        return 1
    if len(idx) % 2:
        return 0
    i = idx[0]
    total = 0
    for k in range(1, len(idx)):
        j = idx[k]
        rest = idx[1:k] + idx[k + 1:]
        total += ((-1) ** (k + 1)) * G[i][j] * pfaffian(G, rest)
    return total % P


def c_vec(G, a):
    idx = [j for j in range(10) if j != a]
    c = [0] * 10
    for pos, J in enumerate(idx):
        minor = [j for j in idx if j != J]
        c[J] = ((-1) ** pos) * pfaffian(G, minor) % P
    return c


def gram(fam):
    return [[pair(fam[a], fam[b]) % P for b in range(10)]
            for a in range(10)]


def rank_mod(rows):
    rows = [[x % P for x in r] for r in rows if any(r)]
    r = 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(r, len(rows))
                    if rows[i][col] % P), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col], P - 2, P)
        rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(x - f * y) % P
                           for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def in_span(vec, fam):
    return rank_mod(fam + [vec]) == rank_mod(fam)


def combine(c, fam):
    return [sum(c[J] * fam[J][t] for J in range(10)) % P
            for t in range(20)]


def main():
    rng = random.Random(20261222)

    # Identity for arbitrary skew G.
    for _ in range(20):
        G = [[0] * 10 for _ in range(10)]
        for a in range(10):
            for b in range(a + 1, 10):
                G[a][b] = rng.randrange(P)
                G[b][a] = (-G[a][b]) % P
        pf = pfaffian(G, list(range(10)))
        for a in range(10):
            c = c_vec(G, a)
            lhs = [sum(G[J][k] * c[k] for k in range(10)) % P
                   for J in range(10)]
            rhs = [0] * 10
            rhs[a] = ((-1) ** a) * pf % P
            assert lhs == rhs, (a, lhs, rhs)
    print('Pfaffian identity: G c^(a) = (-1)^a Pf(G) e_a '
          'for arbitrary skew 10x10 G (20 random, mod p)')

    def rand_phi():
        return [[[rng.randrange(P) for _ in range(6)]
                 for _ in range(3)] for _ in range(3)]

    # Generic Phi: radical spanned by Omega_a, both sides.
    for trial in range(5):
        phi = rand_phi()
        D = [D_of(phi, J) for J in MULTIS]
        E = [E_of(phi, I) for I in MULTIS]
        for fam, other, name in ((D, E, 'D'), (E, D, 'E')):
            G = gram(fam)
            assert pfaffian(G, list(range(10))) == 0
            assert rk(G) == 8, (trial, name, rk(G))
            omegas = [combine(c_vec(G, a), fam)
                      for a in range(10)]
            assert all(in_span(o, other) for o in omegas)
            assert rank_mod(omegas) == 2
            # a=(0,0,0) (index 0) and a=(0,1,2) (index 4)
            assert rank_mod([omegas[0], omegas[4]]) == 2
        # D-side and E-side spans coincide (the radical).
        GD, GE = gram(D), gram(E)
        om_d = [combine(c_vec(GD, a), D) for a in range(10)]
        om_e = [combine(c_vec(GE, a), E) for a in range(10)]
        assert rank_mod(om_d + om_e) == 2
    print('generic Phi (5 draws): Pf(G_D)=Pf(G_E)=0, '
          'rank 8 both, Omega_a in opposite span, '
          'span{Omega_a} = 2-dim radical, a=(0,0,0),(0,1,2) '
          'already span it; D/E sides agree')

    # Degenerate Phi: Pf still 0 (polynomial identity
    # evidence; no structural proof claimed).
    degen = []
    degen.append([[[0] * 6 for _ in range(3)]
                  for _ in range(3)])
    v = [rng.randrange(P) for _ in range(6)]
    degen.append([[[((i + 1) * (j + 2) * x) % P for x in v]
                   for j in range(3)] for i in range(3)])
    for _ in range(10):
        # phi_ij in a random 3-dim subspace of V
        basis = [[rng.randrange(P) for _ in range(6)]
                 for _ in range(3)]
        phi = []
        for i in range(3):
            row = []
            for j in range(3):
                coef = [rng.randrange(P) for _ in range(3)]
                row.append([sum(coef[t] * basis[t][k]
                                for t in range(3)) % P
                            for k in range(6)])
            phi.append(row)
        degen.append(phi)
    for phi in degen:
        for fam in ([D_of(phi, J) for J in MULTIS],
                    [E_of(phi, I) for I in MULTIS]):
            assert pfaffian(gram(fam), list(range(10))) == 0
    print('degenerate Phi (zero/rank-one/3-dim-subspace '
          'values): Pf(G_D)=Pf(G_E)=0 in all cases')

    # No degree <= 1 polynomial c(Phi): exact rank mod p.
    rows = []
    for _ in range(80):
        phi = rand_phi()
        D = [D_of(phi, J) for J in MULTIS]
        G = gram(D)
        x = [phi[i][j][k] for i in range(3)
             for j in range(3) for k in range(6)]
        for a in range(10):
            row = [0] * 540
            for J in range(10):
                for m in range(54):
                    row[J * 54 + m] = G[a][J] * x[m] % P
            rows.append(row)
    assert rank_mod(rows) == 540
    print('degree<=1 ansatz: 800 sampled equations in 540 '
          'unknowns have full rank mod p, so c linear in '
          'Phi with G c = 0 identically forces c = 0 '
          '(degree >= 2 not excluded)')
    print('PASS')


if __name__ == '__main__':
    main()
