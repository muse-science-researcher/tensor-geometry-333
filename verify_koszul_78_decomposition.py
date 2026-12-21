#!/usr/bin/env python3
"""Where the 78 comes from (claim-042).

Claim-041 measured that one fixed-image-line factor pre-drops
two p=2 Koszul directions to exactly 78, partner-independent
over family/coordinate censuses, and left open proving <= 78
from the quotient structure K^3 (j) tensor K^3/span(v).  This
script decomposes the direction-1 Koszul map (wedge over the
fixed middle factor; domain Lambda^2 B (x) C, 90-dimensional,
codomain Lambda^3 B (x) A) by k-multidegree, where
B = J (x) K', J = K^3 (j-index), K' = K^2 (k = 1, 2 after
killing the k = 0 column).  Generic partners S, U; mod 1000003.

Result (5 seeded draws, identical every time):

  * Image dimensions by number of k=1 factors in Lambda^3 B:
    (3,0): 6, (2,1): 33, (1,2): 33, (0,3): 6; total 78,
    kernel dimension 12.  Direction ranks [90, 78, 78].
  * The extreme components are the easy part: (3,0) is hit
    only by omega in Lambda^2(J e_1) (3-dim) tensor the
    gamma-sector supported on rows k in {0,1} (3-dim), a
    9-dimensional domain mapping into a 6-dimensional
    component, so its kernel inside that sector is >= 3
    (measured exactly 3); same for (0,3).  That accounts
    for 6 of the 12 kernel dimensions structurally.
  * Each mixed component, e.g. (2,1), is hit by two pieces:
    A = cross omega (one k=1, one k=2 factor; 9-dim) tensor
    gamma-sector k=1 (3-dim), image dimension 27 (full), and
    B = omega in Lambda^2(J e_1) (3-dim) tensor gamma-sector
    k=2 (3-dim), image dimension 9 (full).  Naive counting
    gives 27 + 9 = 36 per mixed component and
    6 + 36 + 36 + 6 = 84 overall.  The measured image is
    33: the two pieces overlap in dimension exactly 3, in
    both mixed components.  That overlap is the whole
    remaining content of the 78 bound: proving
    dim(A cap B) >= 3 in each mixed component (for arbitrary
    partners S, U) would prove rank <= 78 by the counting
    above.  With S = 0 in place of the quotient M_3/S the
    analogous abstract pieces are disjoint (intersection 0),
    so the overlap is created by the quotient by S; an
    explicit 3-dimensional overlap family is not yet known.
  * Arbitrary partners: 10 seeded random planes S, U (no
    genericity/minor condition) with image line v = e_0 and
    v = (1,2,3) all give direction ranks exactly [90, 78, 78].

Necessary-condition exploration only; does not exclude r = 22.
Not Lean-formalised.  Runtime a few seconds.
"""
import itertools
import random

import verify_koszul_families as vk
import verify_koszul_mixed_pairs as vm
from verify_hitting_koszul import P, annihilator, rank_mod, residual

PAIRS = list(itertools.combinations(range(6), 2))
# B basis: (j, k), k = 1, 2 (annihilator of the fixed plane).
BIDX = [(j, k) for j in range(3) for k in (1, 2)]


def koszul_matrix(T, order):
    U = [[[0] * 6 for _ in range(6)] for _ in range(6)]
    for a in range(6):
        for b in range(6):
            for c in range(6):
                idx = (a, b, c)
                U[idx[order[0]]][idx[order[1]]][idx[order[2]]] = \
                    T[a][b][c]
    dom = [(A, b) for A in PAIRS for b in range(6)]
    cod = [(S, c) for S in itertools.combinations(range(6), 3)
           for c in range(6)]
    ci = {x: i for i, x in enumerate(cod)}
    M = [[0] * len(dom) for _ in cod]
    for di, (A, b) in enumerate(dom):
        for a in range(6):
            if a in A:
                continue
            S = tuple(sorted(A + (a,)))
            sign = (-1) ** sum(1 for x in A if x < a)
            for c in range(6):
                M[ci[(S, c)]][di] = \
                    (M[ci[(S, c)]][di] + sign * U[a][b][c]) % P
    return M, dom, cod


def subrank(M, rows, cols):
    if not rows or not cols:
        return 0
    return rank_mod([[M[r][c] for c in cols] for r in rows])


def check_generic(S, fix, U):
    # Gamma sectors: annihilator basis rows 0-2 have their
    # identity entry in the k=1 row, rows 3-5 in the k=2 row,
    # for the seeded generic U used here.
    Rm = annihilator(U)
    for c in range(6):
        krow = 1 if c < 3 else 2
        assert Rm[c][krow * 3:(krow + 1) * 3] != [0, 0, 0]
        other = 2 if c < 3 else 1
        assert Rm[c][other * 3:(other + 1) * 3] == [0, 0, 0]
    T = residual(annihilator(S), annihilator(fix), Rm)
    ranks = []
    for order in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        M, _, _ = koszul_matrix(T, order)
        ranks.append(rank_mod(M))
    assert ranks == [90, 78, 78], ranks
    M, dom, cod = koszul_matrix(T, (1, 2, 0))
    rows = {t: [r for r, (Sset, c) in enumerate(cod)
                if sum(BIDX[x][1] == 1 for x in Sset) == t]
            for t in range(4)}
    cols = {}
    for d, (pair, c) in enumerate(dom):
        t = sum(BIDX[x][1] == 1 for x in pair)
        cols.setdefault((t, 1 if c < 3 else 2), []).append(d)
    comp = {t: subrank(M, rows[t], list(range(90)))
            for t in range(4)}
    assert comp == {0: 6, 1: 33, 2: 33, 3: 6}, comp
    # Mixed components: pieces A (cross omega) and B (pure
    # omega, opposite gamma sector), overlap exactly 3.
    for t, akey, bkey in [(2, (1, 1), (2, 2)),
                          (1, (1, 2), (0, 1))]:
        ra = subrank(M, rows[t], cols[akey])
        rb = subrank(M, rows[t], cols[bkey])
        rab = subrank(M, rows[t], cols[akey] + cols[bkey])
        assert (ra, rb, rab) == (27, 9, 33), (t, ra, rb, rab)
        assert ra + rb - rab == 3
    # Extreme sectors: 9-dim domain into 6-dim component,
    # kernel exactly 3 each.
    for t, key in [(3, (2, 1)), (0, (0, 2))]:
        assert len(cols[key]) == 9
        assert subrank(M, rows[t], cols[key]) == 6
    return ranks, comp


def main():
    for trial in range(5):
        fams = vk.families()
        gen, fix = fams['generic'], fams['fixed-image-line']
        gen2 = vk.families()['generic']
        ranks, comp = check_generic(gen, fix, gen2)
        print(f'draw {trial}: ranks {ranks}, k-multidegree '
              f'image dims {comp}, mixed overlap 3+3, '
              f'extreme-sector kernels 3+3')
    rng = random.Random(20261221)

    def randplane():
        return [[rng.randrange(20) for _ in range(9)]
                for _ in range(3)]

    fix = vk.families()['fixed-image-line']
    for trial in range(10):
        S, U = randplane(), randplane()
        for v in [(1, 0, 0), (1, 2, 3)]:
            X = fix if v == (1, 0, 0) else vm.fixed_line(v)
            T = residual(annihilator(S), annihilator(X),
                         annihilator(U))
            ranks = [rank_mod(koszul_matrix(T, order)[0])
                     for order in [(0, 1, 2), (1, 2, 0),
                                   (2, 0, 1)]]
            assert ranks == [90, 78, 78], (trial, v, ranks)
    # Abstract pieces with S = 0 (A* = M_3 instead of M_3/S)
    # are disjoint: the overlap is created by the quotient.
    # Tensor space Lambda^2 J (pairs) x J x I x J, 81-dim.
    pairs3 = [(0, 1), (0, 2), (1, 2)]

    def avec(terms):
        v = [0] * 81
        for pi, t, i, j, c in terms:
            v[((pi * 3 + t) * 3 + i) * 3 + j] = \
                (v[((pi * 3 + t) * 3 + i) * 3 + j] + c) % P
        return v

    Aabs, Babs = [], []
    for x in range(3):
        for i in range(3):
            for t in range(3):
                terms = []
                for j in range(3):
                    if x == j:
                        continue
                    pi = pairs3.index((min(x, j), max(x, j)))
                    terms.append((pi, t, i, j,
                                  1 if x < j else -1))
                Aabs.append(avec(terms))
    for pi in range(3):
        for i in range(3):
            Babs.append(avec([(pi, j, i, j, 1)
                              for j in range(3)]))
    assert rank_mod(Aabs) == 27 and rank_mod(Babs) == 9
    assert rank_mod(Aabs + Babs) == 36
    print('abstract S=0 pieces: dim A=27, dim B=9, '
          'intersection 0 (overlap is created by M_3/S)')
    print('arbitrary partners: 10 random (S,U) x v=e0,(1,2,3) '
          'all ranks [90, 78, 78]')
    print('PASS')


if __name__ == '__main__':
    main()
