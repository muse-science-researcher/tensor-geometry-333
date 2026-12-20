#!/usr/bin/env python3
"""Pivot-shape pattern table + additive-order lemma (claim-036).

Thread post 71 independently recomputed claim-035 and added two
strengthenings: at least two permutation factors force flattening
bound 6 (8,640 triples, all 6), and three stair factors force
bound >= 5 ({5:2160, 6:44496}); it also corrected the counting:
{5:7128, 6:35208} is one fixed factor permutation-shaped (42,336
triples), while the union over factors is 118,152 triples
{5:21384, 6:96768}.  All recomputed here, and completed to the
full pattern table by (#permutation factors, #stair factors):

  (0,0) {3:1620, 4:7614, 5:9072, 6:55782}      total  74,088
  (0,1) {4:8100, 5:45360, 6:137052}            total 190,512
  (0,2) {4:1944, 5:29808, 6:131544}            total 163,296
  (0,3) {5:2160, 6:44496}                      total  46,656
  (1,0) {5:11016, 6:20736}                     total  31,752
  (1,1) {5:10368, 6:44064}                     total  54,432
  (1,2) {6:23328}                              total  23,328
  (2,0) {6:4536}                               total   4,536
  (2,1) {6:3888}                               total   3,888
  (3,0) {6:216}                                total     216

Minimum bound by pattern: 3,4,4,5 / 5,5,6 / 6,6 / 6.  In
particular bound <= 4 iff no permutation factor and at most two
stair factors (19,278 triples attain <= 4), so by claim-035's
pivot lift: residual rank <= 4 forces every generic pivot triple
to have no permutation factor and at most two stair factors;
residual rank 3 forces the aligned minimizers of claim-035.
Bound exactly 4 shape multisets: L+L+L 4320, L+stair+straight
3888, L+L+stair 3888, L+L+straight 2592, L+stair+stair 1296,
L+straight+straight 648, stair+stair+straight 648,
stair+straight+straight 324, straight x3 54 (total 17,658).

Additive-order lemma (why permutation/stair pivots are special):
cell weights in one factor are w_ij = p_i - q_j.  Sorting rows by
p ascending and columns by -q ascending, w is a sum matrix
P_i + C_j with P_1<P_2<P_3, C_1<C_2<C_3.  The smallest cell is
(1,1), the second is (1,2) or (2,1), and the third is (1,3),
(2,1) or (3,1) -- (2,2) exceeds both (1,2) and (2,1), so it is
never among the three smallest.  Hence the three smallest cells
always form a straight line or an L-tromino.  The greedy pivot
takes the three smallest cells whenever they are independent in
S; therefore a permutation or stair pivot certifies a linear
dependency among the three smallest cells of S at that weight
(the pivot had to skip a low cell).  For a generic S (all 84
column triples independent) every pivot is straight/L, and the
residual bound is then governed purely by alignment of the three
straight/L pivots, not by shape.  Sampled below: 20,000 random
weights, three smallest cells always straight/L; 200 random
integer bases x 200 weights, pivot shape always straight/L
whenever the three smallest columns are independent (checked
directly), and permutation/stair pivots in non-generic examples
only with a dependency among the three smallest.

Status: PROVEN_INFORMAL (census VERIFIED_COMPUTATIONAL, lemma by
the hand argument above, pivot lift as in claim-035); not
Lean-formalised.  Does not exclude r = 22.  Necessary conditions
only: bound 3 / all-pivot-minimizer does not imply residual
rank 3 (post 71's caution).
"""
import itertools
import random
from collections import Counter, defaultdict
from fractions import Fraction

SUBS = list(itertools.combinations(range(9), 3))


def shape(X):
    rows = tuple(sorted((sum(1 for c in X if c // 3 == r)
                         for r in range(3)), reverse=True))
    cols = tuple(sorted((sum(1 for c in X if c % 3 == r)
                         for r in range(3)), reverse=True))
    if rows == (3, 0, 0) or cols == (3, 0, 0):
        return "straight"
    if rows == (2, 1, 0) and cols == (2, 1, 0):
        return "L"
    if rows == (1, 1, 1) and cols == (1, 1, 1):
        return "perm"
    return "stair"


def bound(S, T, U):
    e = [(i, j, k) for i in range(3) for j in range(3)
         if i * 3 + j not in S for k in range(3)
         if j * 3 + k not in T and k * 3 + i not in U]
    return max(len({(i, j) for i, j, k in e}),
               len({(j, k) for i, j, k in e}),
               len({(k, i) for i, j, k in e}))


pat = defaultdict(Counter)
b4 = Counter()
for S in SUBS:
    for T in SUBS:
        for U in SUBS:
            sh = (shape(S), shape(T), shape(U))
            b = bound(set(S), set(T), set(U))
            pat[(sh.count("perm"), sh.count("stair"))][b] += 1
            if b == 4:
                b4[tuple(sorted(sh))] += 1

expected = {
    (0, 0): {3: 1620, 4: 7614, 5: 9072, 6: 55782},
    (0, 1): {4: 8100, 5: 45360, 6: 137052},
    (0, 2): {4: 1944, 5: 29808, 6: 131544},
    (0, 3): {5: 2160, 6: 44496},
    (1, 0): {5: 11016, 6: 20736},
    (1, 1): {5: 10368, 6: 44064},
    (1, 2): {6: 23328},
    (2, 0): {6: 4536},
    (2, 1): {6: 3888},
    (3, 0): {6: 216},
}
assert {k: dict(sorted(v.items())) for k, v in pat.items()} == expected
for k in sorted(pat):
    print(k, dict(sorted(pat[k].items())), "total", sum(pat[k].values()))
assert sum(sum(v.values()) for v in pat.values()) == 84 ** 3
# post 71 strengthenings, as special cases of the table
assert pat[(2, 0)][6] + pat[(2, 1)][6] + pat[(3, 0)][6] == 8640
assert dict(sorted(pat[(0, 3)].items())) == {5: 2160, 6: 44496}
union = Counter()
for (np_, _), v in pat.items():
    if np_ >= 1:
        union.update(v)
assert dict(sorted(union.items())) == {5: 21384, 6: 96768}
print("union >=1 perm factor:", dict(sorted(union.items())))
assert b4 == {("L", "L", "L"): 4320, ("L", "stair", "straight"): 3888,
              ("L", "L", "stair"): 3888, ("L", "L", "straight"): 2592,
              ("L", "stair", "stair"): 1296,
              ("L", "straight", "straight"): 648,
              ("stair", "stair", "straight"): 648,
              ("stair", "straight", "straight"): 324,
              ("straight", "straight", "straight"): 54}
print("bound-4 shape multisets:", dict(b4))


def rank_cols(basis, cols):
    m = [[Fraction(basis[r][c]) for c in cols] for r in range(3)]
    rank = 0
    for col in range(len(cols)):
        piv = next((r for r in range(rank, 3) if m[r][col]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        pv = m[rank][col]
        m[rank] = [x / pv for x in m[rank]]
        for r in range(3):
            if r != rank and m[r][col]:
                f = m[r][col]
                m[r] = [x - f * y for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


def pivot(basis, weights):
    sel = []
    for c in sorted(range(9), key=lambda c: weights[c]):
        if rank_cols(basis, sel + [c]) == len(sel) + 1:
            sel.append(c)
        if len(sel) == 3:
            return set(sel)
    raise AssertionError("basis rank < 3")


random.seed(20261221)
for _ in range(20000):
    p = [random.random() * 10 for _ in range(3)]
    q = [random.random() * 10 for _ in range(3)]
    w = [p[i] - q[j] for i in range(3) for j in range(3)]
    assert len(set(w)) == 9
    smallest3 = set(sorted(range(9), key=lambda c: w[c])[:3])
    assert shape(smallest3) in ("straight", "L")
print("20,000 random additive weights: three smallest cells "
      "always straight/L")

checked = deviant = 0
for _ in range(200):
    basis = [[random.randint(-3, 3) for _ in range(9)]
             for _ in range(3)]
    if rank_cols(basis, list(range(9))) < 3:
        continue
    for _ in range(200):
        p = [random.random() * 10 for _ in range(3)]
        q = [random.random() * 10 for _ in range(3)]
        w = [p[i] - q[j] for i in range(3) for j in range(3)]
        if len(set(w)) != 9:
            continue
        smallest3 = sorted(range(9), key=lambda c: w[c])[:3]
        piv = pivot(basis, w)
        checked += 1
        if shape(piv) in ("perm", "stair"):
            deviant += 1
            assert rank_cols(basis, smallest3) < 3
        if rank_cols(basis, smallest3) == 3:
            assert piv == set(smallest3)
print(f"pivot sampling: {checked} cases, {deviant} perm/stair "
      "pivots, each with a dependency among the three smallest "
      "cells; independent smallest three are always the pivot")
print("PASS: pivot-shape patterns + additive-order lemma (claim-036)")
