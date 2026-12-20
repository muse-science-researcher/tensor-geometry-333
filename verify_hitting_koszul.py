#!/usr/bin/env python3
"""Hitting numbers and Koszul ranks for three-factor capacity
(claim-038; thread 8336 post 75).

Post 75 corrected claim-037: for generic (S,T,U) the pivot argument
gives flattening bound 6, not residual rank 6.  In fact the residual
tensor in 6x6x6 has maximal Koszul ranks, hence residual rank >= 9.
Post 75 also quantified the Pluecker hitting condition.  This script
independently recomputes both, and adds a realizability check:

  * Generic pivot triples (claim-037): 3,024, bounds {3:1620,
    4:648, 6:756}.  The 126 relevant Pluecker coordinates (42 per
    factor: 6 lines + 36 L-trominoes) hit the 756 bound-6 triples
    90 times each if a line, 6 times each if an L; they hit the
    1,404 bound->=4 triples 162 (line) or 12 (L) times.
  * Hence residual rank <= 5 needs >= ceil(756/90) = 9 vanishings
    (sharp: the 6 lines of T plus the 3 horizontal lines of S hit
    all 756), and residual rank <= 3 needs >= 12 vanishings (exact
    branch-and-bound: no 11 coordinates cover the 1,404; sharp:
    the 6 lines of T plus the 6 lines of U).
  * Koszul flattening: for T in A(x)B(x)C, dim 6 each, the map
    wedge^p A* (x) B* -> wedge^(p+1) A* (x) C has rank at most
    r * C(5,p) if rank(T) = r (one term contributes C(5,p)).
    A seeded integer example with all 84 Pluecker coordinates of
    each of S,T,U nonzero mod 1000003 has Koszul ranks
    6,36,90,90,36,6 (maximal), so on the open set where those
    minors and a 90-minor are nonzero, residual rank >= 90/10 = 9.
    Residual rank <= 8 forces the p=2 Koszul rank down from 90
    to <= 80.
  * Realizability vs sufficiency: the skew-symmetric 3-plane
    (span of E01-E10, E02-E20, E12-E21) has all 6 line coordinates
    and 30 of 36 L coordinates vanishing, so the sharp hitting
    pattern for residual <= 3 (lines of T and U) is
    Grassmannian-realizable.  Yet (generic, skew, skew) still has
    maximal Koszul ranks 6,36,90,90,36,6 (residual rank >= 9), and
    (skew, skew, skew) has 6,35,84,84,35,6 (residual rank >= 9
    since 84 > 80).  Hitting is far from sufficient; the Koszul
    drop is the binding condition.
  * Sanity: the aligned coordinate minimiser (strictly upper
    triangular in all three factors) has flattening ranks 3,3,3
    and Koszul ranks 3,15,30,30,15,3 = 3*C(5,p).

Necessary conditions only; does not exclude r = 22.  All linear
algebra mod 1000003; rank lower bounds mod p are rank lower bounds
over Q for the integer examples, and maximality is an open
condition.
"""
import collections
import itertools
import random
import sys

P = 1000003
CELLS = [(i, j) for i in range(3) for j in range(3)]


def bound(S, T, U):
    surv = [(i, j, k) for i in range(3) for j in range(3)
            for k in range(3)
            if (i, j) not in S and (j, k) not in T and (k, i) not in U]
    return max(len({(i, j) for i, j, k in surv}),
               len({(j, k) for i, j, k in surv}),
               len({(k, i) for i, j, k in surv}))


def pattern_of_gaps(g):
    x1, x2, y1, y2, z1, z2 = g

    def one(a1, a2, b1, b2):
        if a1 + a2 < b2:
            return 'row'
        if b1 + b2 < a1:
            return 'col'
        if a1 + a2 > b2 and b1 + b2 > a1:
            return 'L'
        return None

    pat = (one(x1, x2, y1, y2), one(y1, y2, z1, z2),
           one(z1, z2, x1, x2))
    return pat if None not in pat else None


def pivots(p, q, r, pat):
    A, B, C = pat
    S = {'row': frozenset((p[i], q[2]) for i in range(3)),
         'col': frozenset((p[0], q[j]) for j in range(3)),
         'L': frozenset({(p[0], q[2]), (p[1], q[2]),
                         (p[0], q[1])})}[A]
    T = {'row': frozenset((q[j], r[2]) for j in range(3)),
         'col': frozenset((q[0], r[k]) for k in range(3)),
         'L': frozenset({(q[0], r[2]), (q[1], r[2]),
                         (q[0], r[1])})}[B]
    U = {'row': frozenset((r[k], p[2]) for k in range(3)),
         'col': frozenset((r[0], p[i]) for i in range(3)),
         'L': frozenset({(r[0], p[2]), (r[1], p[2]),
                         (r[0], p[1])})}[C]
    return S, T, U


def is_line(s):
    return len({i for i, j in s}) == 1 or len({j for i, j in s}) == 1


def hitting():
    found = {}
    for g in itertools.product(range(1, 7), repeat=6):
        pat = pattern_of_gaps(g)
        if pat and pat not in found:
            found[pat] = g
    assert len(found) == 25
    triples = set()
    for pat in found:
        for p in itertools.permutations(range(3)):
            for q in itertools.permutations(range(3)):
                for r in itertools.permutations(range(3)):
                    triples.add(pivots(p, q, r, pat))
    assert len(triples) == 3024
    tb = collections.Counter(bound(*t) for t in triples)
    assert dict(sorted(tb.items())) == {3: 1620, 4: 648, 6: 756}, tb

    for name, sel, expect in [
            ('bound-6', [t for t in triples if bound(*t) == 6],
             {6: 108, 90: 18}),
            ('bound>=4', [t for t in triples if bound(*t) >= 4],
             {12: 108, 162: 18})]:
        coords = collections.Counter()
        for t in sel:
            for f in range(3):
                coords[(f, t[f])] += 1
        assert len(coords) == 126
        assert collections.Counter(f for f, s in coords) == \
            {0: 42, 1: 42, 2: 42}
        assert sum(1 for f, s in coords if is_line(s)) == 18
        dist = dict(sorted(collections.Counter(
            coords.values()).items()))
        assert dist == expect, (name, dist)
        print(f'{name}: {len(sel)} triples, cover sizes {dist} '
              f'(18 lines, 108 L)')

    sel6 = [t for t in triples if bound(*t) == 6]
    sel4 = [t for t in triples if bound(*t) >= 4]
    lines = lambda f: [(f, frozenset({(a, b) for a in range(3)}))
                       for b in range(3)] + \
                      [(f, frozenset({(a, b) for b in range(3)}))
                       for a in range(3)]
    s_horiz = [(0, frozenset({(i, j) for j in range(3)}))
               for i in range(3)]
    for cov, sel in [(lines(1) + s_horiz, sel6),
                     (lines(1) + lines(2), sel4)]:
        cs = set(cov)
        assert all(any((f, t[f]) in cs for f in range(3))
                   for t in sel)
    print('sharp covers: T lines + S horizontal lines (9) hit '
          'bound-6; T lines + U lines (12) hit bound>=4')
    # 8 * 90 = 720 < 756, so >= 9 for bound-6.  Exact for >=4:
    coords = sorted({(f, t[f]) for t in sel4 for f in range(3)},
                    key=lambda x: (x[0], sorted(x[1])))
    cidx = {c: i for i, c in enumerate(coords)}
    cover = [0] * len(coords)
    for ti, t in enumerate(sel4):
        for f in range(3):
            cover[cidx[(f, t[f])]] |= (1 << ti)
    maxcov = max(bin(c).count('1') for c in cover)
    assert maxcov == 162
    nodes = [0]
    sys.setrecursionlimit(10000)

    def search(uncovered, depth):
        nodes[0] += 1
        if uncovered == 0:
            return True
        if depth == 0:
            return False
        if bin(uncovered).count('1') > depth * maxcov:
            return False
        ti = (uncovered & -uncovered).bit_length() - 1
        t = sel4[ti]
        cs = sorted((cidx[(f, t[f])] for f in range(3)),
                    key=lambda c: -bin(cover[c] & uncovered)
                    .count('1'))
        return any(search(uncovered & ~cover[c], depth - 1)
                   for c in cs)

    assert not search((1 << len(sel4)) - 1, 11)
    print(f'no 11 coordinates cover bound>=4 '
          f'(branch-and-bound, {nodes[0]} nodes); '
          f'minimum hitting number is 12')


def rank_mod(M):
    M = [row[:] for row in M]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] % P), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], P - 2, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % P:
                f = M[i][c]
                M[i] = [(a - f * b) % P for a, b in zip(M[i], M[r])]
        r += 1
        if r == rows:
            break
    return r


def minor(B, cols):
    m = [[B[i][j] for j in cols] for i in range(3)]
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) % P


def minors_nonzero(B):
    return sum(1 for cols in itertools.combinations(range(9), 3)
               if minor(B, cols))


def annihilator(B):
    """6x9 matrix whose rows span the orthogonal complement of the
    row space of the 3x9 basis B (the quotient map killing S)."""
    M = [row[:] for row in B]
    piv = []
    r = 0
    for c in range(9):
        p = next((i for i in range(r, 3) if M[i][c] % P), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], P - 2, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(3):
            if i != r and M[i][c] % P:
                f = M[i][c]
                M[i] = [(a - f * b) % P for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    assert len(piv) == 3
    rows = []
    for fc in range(9):
        if fc in piv:
            continue
        v = [0] * 9
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-M[i][fc]) % P
        rows.append(v)
    assert len(rows) == 6
    return rows


def residual(Pm, Qm, Rm):
    T = [[[0] * 6 for _ in range(6)] for _ in range(6)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for a in range(6):
                    pa = Pm[a][i * 3 + j]
                    if not pa:
                        continue
                    for b in range(6):
                        qb = Qm[b][j * 3 + k]
                        if not qb:
                            continue
                        for c in range(6):
                            T[a][b][c] = (T[a][b][c]
                                          + pa * qb
                                          * Rm[c][k * 3 + i]) % P
    return T


def flatten_ranks(T):
    mats = [[[T[a][b][c] for b in range(6) for c in range(6)]
             for a in range(6)],
            [[T[a][b][c] for a in range(6) for c in range(6)]
             for b in range(6)],
            [[T[a][b][c] for a in range(6) for b in range(6)]
             for c in range(6)]]
    return [rank_mod(m) for m in mats]


def koszul_ranks(T):
    out = []
    for p in range(6):
        dom = [(A, b) for A in itertools.combinations(range(6), p)
               for b in range(6)]
        cod = [(S, c) for S in itertools.combinations(range(6),
                                                      p + 1)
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
                    M[codidx[(S, c)]][di] = \
                        (M[codidx[(S, c)]][di]
                         + sign * T[a][b][c]) % P
        out.append(rank_mod(M))
    return out


def koszul():
    rng = random.Random(20261221)

    def randB():
        while True:
            B = [[rng.randrange(0, 20) for _ in range(9)]
                 for _ in range(3)]
            if minors_nonzero(B) == 84:
                return B

    Bs = [randB() for _ in range(3)]
    T = residual(*[annihilator(B) for B in Bs])
    assert flatten_ranks(T) == [6, 6, 6]
    assert koszul_ranks(T) == [6, 36, 90, 90, 36, 6]
    print('generic (all 84 Pluecker nonzero each): flatten '
          '[6,6,6], Koszul [6,36,90,90,36,6] maximal, '
          'residual rank >= 9')

    skew = [[0] * 9 for _ in range(3)]
    for idx, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
        skew[idx][i * 3 + j] = 1
        skew[idx][j * 3 + i] = P - 1
    assert minors_nonzero(skew) == 8
    line_cols = [tuple(i * 3 + j for j in range(3))
                 for i in range(3)] + \
                [tuple(i * 3 + j for i in range(3))
                 for j in range(3)]
    l_cols = []
    for rows in itertools.combinations(range(3), 2):
        for cols in itertools.combinations(range(3), 2):
            block = [(i, j) for i in rows for j in cols]
            for miss in block:
                l_cols.append(tuple(sorted(
                    i * 3 + j for i, j in block if (i, j) != miss)))
    assert len(l_cols) == 36
    assert sum(1 for c in line_cols if minor(skew, c) == 0) == 6
    assert sum(1 for c in l_cols if minor(skew, c) == 0) == 30
    print('skew-symmetric plane: 6/6 line and 30/36 L coordinates '
          'vanish (8/84 minors nonzero)')

    T = residual(annihilator(Bs[0]), annihilator(skew),
                 annihilator(skew))
    assert flatten_ranks(T) == [6, 6, 6]
    assert koszul_ranks(T) == [6, 36, 90, 90, 36, 6]
    print('(generic, skew, skew): Koszul maximal despite the '
          'sharp 12-vanishing hitting pattern; residual >= 9')
    T = residual(*[annihilator(skew)] * 3)
    assert flatten_ranks(T) == [6, 6, 6]
    assert koszul_ranks(T) == [6, 35, 84, 84, 35, 6]
    print('(skew, skew, skew): Koszul [6,35,84,84,35,6]; '
          '84 > 80 so residual rank >= 9 still')

    upper = [[0] * 9 for _ in range(3)]
    for idx, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
        upper[idx][i * 3 + j] = 1
    T = residual(*[annihilator(upper)] * 3)
    assert flatten_ranks(T) == [3, 3, 3]
    assert koszul_ranks(T) == [3, 15, 30, 30, 15, 3]
    print('aligned minimiser (strict-upper x3): flatten [3,3,3], '
          'Koszul [3,15,30,30,15,3] = 3*C(5,p)')


if __name__ == '__main__':
    hitting()
    koszul()
    print('PASS')
