#!/usr/bin/env python3
"""Generic chamber pivots for three-factor capacity (claim-037).

Post 73 of thread 8336 noted the shared-weight structure: the three
factors' cell weights are p_i-q_j, q_j-r_k, r_k-p_i with (p,q,r)
shared, so alignment must be checked chamber by chamber, and for a
generic subspace (all 84 Pluecker coordinates nonzero) the pivot is
exactly the three smallest cells.

This script makes that finite check explicit.  Sort p, q, r; write
adjacent gaps x1,x2 (p), y1,y2 (q), z1,z2 (r), all > 0.  In sorted
coordinates each factor's three smallest cells form one of three
patterns containing the corner: 'row' (vary the first index along the
extremal column), 'col' (vary the second index along the extremal
row), or 'L' (corner plus both neighbours).  The pattern conditions
are strict linear inequalities in the gaps, e.g. for the A factor
(row: x1+x2 < y2; col: y1+y2 < x1; L: both reversed), cyclically.

Results asserted below:
  * 25 of 27 pattern triples are feasible (explicit integer gap
    examples with gaps in 1..6); (row,row,row) and (col,col,col)
    are infeasible by a cyclic sum (hand proof in
    docs/capacity-profile.md).
  * For each feasible pattern, the flattening bound of the pivot
    triple is the same for all 216 orderings of (p,q,r): it depends
    only on the pattern, and takes values in {3,4,6}, never 5.
    10 patterns give 3, 6 give 4, 9 give 6.
  * Distinct generic pivot triples: 3,024, with bound distribution
    {3:1620, 4:648, 6:756}.  The 1,620 bound-3 triples are ALL the
    minimising triples of claim-034/035: every minimiser occurs as
    a generic pivot triple for some chamber.
  * Bound-4 shape multisets (post 73) recomputed from the full
    84^3 census.
  * 20,000 random weights: every smallest-three triple is in the
    enumerated set.

Consequence (hand argument in the docs): if S,T,U are all generic
(all Pluecker coordinates nonzero), some chamber has pattern bound
6, so the residual flattening bound is 6 (not residual rank 6;
corrected in claim-038, where Koszul ranks give residual >= 9).  Residual rank <= 5 (resp. <= 3)
forces, for every bound-6 (resp. bound >= 4) chamber, at least one
factor's Pluecker coordinate on its three smallest cells to vanish.
Necessary conditions only; does not exclude r = 22.
"""
import collections
import itertools

import numpy as np

CELLS = [(i, j) for i in range(3) for j in range(3)]


def bound(S, T, U):
    surv = [(i, j, k) for i in range(3) for j in range(3)
            for k in range(3)
            if (i, j) not in S and (j, k) not in T and (k, i) not in U]
    return max(len({(i, j) for i, j, k in surv}),
               len({(j, k) for i, j, k in surv}),
               len({(k, i) for i, j, k in surv}))


def shape(S):
    r = sorted(collections.Counter(i for i, j in S).values(),
               reverse=True)
    c = sorted(collections.Counter(j for i, j in S).values(),
               reverse=True)
    r += [0] * (3 - len(r))
    c += [0] * (3 - len(c))
    if r == [3, 0, 0] or c == [3, 0, 0]:
        return 'line'
    if r == [2, 1, 0] and c == [2, 1, 0]:
        return 'L'
    if sorted([r, c]) == [[1, 1, 1], [2, 1, 0]]:
        return 'stair'
    if r == [1, 1, 1] and c == [1, 1, 1]:
        return 'perm'
    raise AssertionError((r, c))


def pattern_of_gaps(g):
    x1, x2, y1, y2, z1, z2 = g

    def one(a1, a2, b1, b2):
        # row: a1+a2 < b2 ; col: b1+b2 < a1 ; L: both reversed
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


def main():
    # Full census: bound distribution + bound-4 shape multisets.
    subs = [frozenset(c) for c in itertools.combinations(CELLS, 3)]
    tot = collections.Counter()
    b4 = collections.Counter()
    minimisers = set()
    for S in subs:
        for T in subs:
            for U in subs:
                b = bound(S, T, U)
                tot[b] += 1
                if b == 4:
                    b4[tuple(sorted([shape(S), shape(T),
                                     shape(U)]))] += 1
                if b == 3:
                    minimisers.add((S, T, U))
    assert dict(sorted(tot.items())) == {3: 1620, 4: 17658,
                                         5: 107784, 6: 465642}
    assert b4 == {('L', 'L', 'L'): 4320,
                  ('L', 'line', 'stair'): 3888,
                  ('L', 'L', 'stair'): 3888,
                  ('L', 'L', 'line'): 2592,
                  ('L', 'stair', 'stair'): 1296,
                  ('L', 'line', 'line'): 648,
                  ('line', 'stair', 'stair'): 648,
                  ('line', 'line', 'stair'): 324,
                  ('line', 'line', 'line'): 54}
    print('census and bound-4 shape multisets (post 73): match')

    # Feasible patterns: explicit integer gap examples.
    found = {}
    for g in itertools.product(range(1, 7), repeat=6):
        pat = pattern_of_gaps(g)
        if pat and pat not in found:
            found[pat] = g
    assert len(found) == 25
    assert ('row', 'row', 'row') not in found
    assert ('col', 'col', 'col') not in found
    print('feasible patterns: 25/27 (all-row, all-col infeasible)')

    # Bound depends only on pattern, over all 216 orderings.
    triples = {}
    pat_bound = {}
    for pat in sorted(found):
        bs = set()
        for p in itertools.permutations(range(3)):
            for q in itertools.permutations(range(3)):
                for r in itertools.permutations(range(3)):
                    tr = pivots(p, q, r, pat)
                    bs.add(bound(*tr))
                    triples.setdefault(tr, pat)
        assert len(bs) == 1, (pat, bs)
        pat_bound[pat] = bs.pop()
    dist = collections.Counter(pat_bound.values())
    assert dist == {3: 10, 4: 6, 6: 9}, dist
    for pat in sorted(pat_bound):
        print(f'  {pat}: bound {pat_bound[pat]} '
              f'(gaps {found[pat]})')
    print('pattern bound distribution: 10x3, 6x4, 9x6 (never 5)')

    tb = collections.Counter(bound(*tr) for tr in triples)
    assert len(triples) == 3024
    assert dict(sorted(tb.items())) == {3: 1620, 4: 648, 6: 756}
    assert {tr for tr in triples if bound(*tr) == 3} == minimisers
    print('distinct generic pivot triples: 3024 {3:1620, 4:648, '
          '6:756}; bound-3 ones are all 1620 minimisers')

    # Random-weight sanity: smallest-three triples are enumerated.
    rng = np.random.default_rng(0)
    rc = collections.Counter()
    for _ in range(20000):
        p, q, r = (rng.normal(size=3) for _ in range(3))
        A = sorted(CELLS, key=lambda c: p[c[0]] - q[c[1]])[:3]
        B = sorted(CELLS, key=lambda c: q[c[0]] - r[c[1]])[:3]
        C = sorted(CELLS, key=lambda c: r[c[0]] - p[c[1]])[:3]
        tr = (frozenset(A), frozenset(B), frozenset(C))
        assert tr in triples
        rc[bound(*tr)] += 1
    print(f'random weights: bound {dict(sorted(rc.items()))}, '
          'all triples enumerated')
    print('PASS')


if __name__ == '__main__':
    main()
