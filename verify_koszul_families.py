#!/usr/bin/env python3
"""Koszul drop across structured families of 3-planes (claim-039).

Claim-038 showed the generic residual (S,T,U all dim 3 in M3) has
maximal Koszul ranks, hence residual rank >= 9, and that the
skew-symmetric plane's many Pluecker vanishings do not force the
required Koszul drop (p=2 rank from 90 to <= 80 in EVERY Koszul
direction; residual rank <= 8 needs that).  This script maps which
structured families of 3-planes do force a drop, computing the
Koszul bound max_{direction, p} ceil(rank / C(5,p)) -- only p=2,3
can bind, since the p=0,5 ranks are <= 6 and the p=1,4 ranks
<= 36 < 8*C(5,1) -- for seeded representatives X of 15 families in
the patterns (X,X,X), (generic,X,X), (generic,generic,X).

Result (mod 1000003; rank lower bounds mod p are rank lower bounds
over Q for these integer examples, and maximality at a point is an
open condition on the family's parameter space):

  * One special factor never suffices in this list: every
    (generic,generic,X) still has Koszul bound 9.
  * Two special factors suffice only for the two most degenerate
    families: strict-upper-triangular and fixed-image-line give
    bound 8 for (generic,X,X).  In particular the 3-dimensional
    commutative subalgebras (diagonal, circulant, polynomials in a
    nilpotent -- identical tables) still give bound 9 for
    (generic,X,X): one Koszul direction stays at 90 even though
    another drops to 78.  All three directions must be checked.
  * Three special factors: bound 6 for the commutative
    subalgebras and fixed-image-line, 3 for strict-upper (the
    aligned minimiser), but still 9 for skew-symmetric (84),
    upper-triangular-generic / two-rows / fixed-kernel (87),
    two-cols (84), and 9 (maximal 90) for symmetric-generic,
    traceless-generic, det-tangent-generic, contains-E00-generic
    and zero-diagonal-generic.
  * Coordinate triples (300 seeded samples): Koszul bound is
    always <= 8, and flattening bound 6 usually comes with Koszul
    bound 7 (158/226) or 8 (27/226) -- maximally special
    (coordinate) triples are far from the generic bound 9.

So among structured families, residual rank <= 8 needs at least
two very special, aligned factors; one special factor, or two
subalgebra/skew factors, still certify residual rank >= 9.
Necessary-condition exploration only; does not exclude r = 22.
Not Lean-formalised.
"""
import collections
import itertools
import math
import random

from verify_hitting_koszul import (P, annihilator, flatten_ranks,
                                   minors_nonzero, rank_mod, residual)

rng = random.Random(20261221)


def B(mats):
    return [[m[i][j] for i in range(3) for j in range(3)]
            for m in mats]


def E(i, j):
    m = [[0] * 3 for _ in range(3)]
    m[i][j] = 1
    return m


def add(*ms):
    return [[sum(m[i][j] for m in ms) for j in range(3)]
            for i in range(3)]


def scale(c, m):
    return [[c * x for x in row] for row in m]


def randB():
    while True:
        b = [[rng.randrange(0, 20) for _ in range(9)]
             for _ in range(3)]
        if minors_nonzero(b) == 84:
            return b


def rand_in(support):
    while True:
        b = []
        for _ in range(3):
            row = [0] * 9
            for (i, j) in support:
                row[i * 3 + j] = rng.randrange(0, 20)
            b.append(row)
        if minors_nonzero(b) > 0:
            return b


def rand_subspace_of(basis_mats):
    while True:
        b = []
        for _ in range(3):
            cs = [rng.randrange(0, 20) for _ in basis_mats]
            m = [[sum(cs[t] * basis_mats[t][i][j]
                      for t in range(len(cs)))
                  for j in range(3)] for i in range(3)]
            b.append([m[i][j] for i in range(3) for j in range(3)])
        if minors_nonzero(b) > 0:
            return b


def families():
    fams = {}
    fams['generic'] = randB()
    fams['skew'] = B([add(E(0, 1), scale(-1, E(1, 0))),
                      add(E(0, 2), scale(-1, E(2, 0))),
                      add(E(1, 2), scale(-1, E(2, 1)))])
    fams['diag'] = B([E(0, 0), E(1, 1), E(2, 2)])
    fams['strict-upper'] = B([E(0, 1), E(0, 2), E(1, 2)])
    fams['upper-tri-generic'] = rand_in(
        [(i, j) for i in range(3) for j in range(3) if i <= j])
    fams['two-rows-generic'] = rand_in(
        [(i, j) for i in range(2) for j in range(3)])
    fams['two-cols-generic'] = rand_in(
        [(i, j) for i in range(3) for j in range(2)])
    fams['fixed-image-line'] = rand_in([(i, 0) for i in range(3)])
    basis = []
    for i in range(3):
        for w in [(2, -1, 0), (3, 0, -1)]:
            m = [[0] * 3 for _ in range(3)]
            m[i] = list(w)
            basis.append(m)
    fams['fixed-kernel-generic'] = rand_subspace_of(basis)
    sym = [E(i, i) for i in range(3)] + [
        add(E(0, 1), E(1, 0)), add(E(0, 2), E(2, 0)),
        add(E(1, 2), E(2, 1))]
    fams['symmetric-generic'] = rand_subspace_of(sym)
    tl = [add(E(0, 0), scale(-1, E(1, 1))),
          add(E(0, 0), scale(-1, E(2, 2)))] + [
              E(i, j) for i in range(3) for j in range(3) if i != j]
    fams['traceless-generic'] = rand_subspace_of(tl)
    circ = [[[1 if (j - i) % 3 == s else 0 for j in range(3)]
             for i in range(3)] for s in range(3)]
    fams['circulant'] = B(circ)
    ident = add(E(0, 0), E(1, 1), E(2, 2))
    fams['poly-nilpotent'] = B([ident, add(E(0, 1), E(1, 2)), E(0, 2)])
    fams['det-tangent-generic'] = rand_in(
        [(i, j) for i in range(3) for j in range(3)
         if (i, j) != (2, 2)])
    while True:
        b = [[1] + [0] * 8] + [[rng.randrange(0, 20)
                                 for _ in range(9)]
                                for _ in range(2)]
        if minors_nonzero(b) > 0:
            break
    fams['contains-E00-generic'] = b
    fams['zero-diag-generic'] = rand_in(
        [(i, j) for i in range(3) for j in range(3) if i != j])
    return fams


def koszul_rank_p(T, p):
    dom = [(A, b) for A in itertools.combinations(range(6), p)
           for b in range(6)]
    cod = [(S, c) for S in itertools.combinations(range(6), p + 1)
           for c in range(6)]
    codidx = {x: i for i, x in enumerate(cod)}
    M = [[0] * len(dom) for _ in range(len(cod))]
    for di, (A, b) in enumerate(dom):
        for a in range(6):
            if a in A:
                continue
            S = tuple(sorted(A + (a,)))
            sign = (-1) ** sum(1 for x in A if x < a)
            for c in range(6):
                M[codidx[(S, c)]][di] = (
                    M[codidx[(S, c)]][di] + sign * T[a][b][c]) % P
    return rank_mod(M)


def koszul_bound(T):
    """max over 3 directions and p=1..4 of ceil(rank/C(5,p));
    p=0,5 give the flattening ranks (<= 6).  For the residual
    <= 8 threshold only p=2,3 bind (p=1,4 ranks are <= 36 <=
    8*C(5,1)), but the exact bound needs p=1,4."""
    assert max(flatten_ranks(T)) <= 6
    best = 0
    p2 = []
    for order in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        U = [[[0] * 6 for _ in range(6)] for _ in range(6)]
        for a in range(6):
            for b in range(6):
                for c in range(6):
                    idx = (a, b, c)
                    U[idx[order[0]]][idx[order[1]]][idx[order[2]]] = \
                        T[a][b][c]
        r2 = koszul_rank_p(U, 2)
        p2.append(r2)
        for p in (1, 2, 3, 4):
            r = r2 if p == 2 else koszul_rank_p(U, p)
            best = max(best, math.ceil(r / math.comb(5, p)))
    return best, p2


# (XXX, GXX, GGX) Koszul bounds, seeded representatives.
EXPECTED = {
    'generic': (9, 9, 9),
    'skew': (9, 9, 9),
    'diag': (6, 9, 9),
    'strict-upper': (3, 8, 9),
    'upper-tri-generic': (9, 9, 9),
    'two-rows-generic': (9, 9, 9),
    'two-cols-generic': (9, 9, 9),
    'fixed-image-line': (6, 8, 9),
    'fixed-kernel-generic': (9, 9, 9),
    'symmetric-generic': (9, 9, 9),
    'traceless-generic': (9, 9, 9),
    'circulant': (6, 9, 9),
    'poly-nilpotent': (6, 9, 9),
    'det-tangent-generic': (9, 9, 9),
    'contains-E00-generic': (9, 9, 9),
    'zero-diag-generic': (9, 9, 9),
}


def main():
    fams = families()
    gen = fams['generic']
    for name, b in fams.items():
        got = []
        for trip in [(b, b, b), (gen, b, b), (gen, gen, b)]:
            T = residual(*[annihilator(x) for x in trip])
            bound, p2 = koszul_bound(T)
            got.append(bound)
            print(f'{name:24s} bound={bound} p2dirs={p2}')
        assert tuple(got) == EXPECTED[name], (name, got)
    print('family table matches: one special factor never drops '
          'below 9; two suffice only for strict-upper and '
          'fixed-image-line (bound 8); commutative subalgebras '
          'need all three factors (bound 6)')

    cells = [(i, j) for i in range(3) for j in range(3)]

    def coordB(S):
        out = []
        for (i, j) in S:
            row = [0] * 9
            row[i * 3 + j] = 1
            out.append(row)
        return out

    def flatbound(S, T, U):
        surv = [(i, j, k) for i in range(3) for j in range(3)
                for k in range(3)
                if (i, j) not in S and (j, k) not in T
                and (k, i) not in U]
        return max(len({(i, j) for i, j, k in surv}),
                   len({(j, k) for i, j, k in surv}),
                   len({(k, i) for i, j, k in surv}))

    rng2 = random.Random(99)
    dist = collections.Counter()
    for _ in range(300):
        trip = [frozenset(rng2.sample(cells, 3)) for _ in range(3)]
        T = residual(*[annihilator(coordB(s)) for s in trip])
        bound, _ = koszul_bound(T)
        dist[(flatbound(*trip), bound)] += 1
    print('coordinate triples (flattening, Koszul) sample:',
          sorted(dist.items()))
    assert max(b for _, b in dist) <= 8
    assert dist[(6, 7)] > dist[(6, 6)] and dist[(6, 7)] > dist[(6, 8)]
    print('PASS')


if __name__ == '__main__':
    main()
