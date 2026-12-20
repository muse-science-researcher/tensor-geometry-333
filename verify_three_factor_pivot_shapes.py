#!/usr/bin/env python3
"""Pivot-shape stratification of three-factor capacity (claim-035).

Thread post 69 gave the full coordinate census for dim-(3,3,3)
triples and the shape of coordinate minimizers.  Independently
recomputed here, and lifted to general subspaces:

Coordinate census (all 84^3 = 592,704 triples, flattening bound =
max over factors of distinct surviving cells):
  distribution {3:1620, 4:17658, 5:107784, 6:465642}.
Minimizers (bound 3, 1620 triples): surviving triples 3 (324) or
4 (1296); distinct-cell counts (3,3,3) x1512 and a cyclic
(1,3,3) x108; every factor is a straight line (full row/column)
or an L-tromino (row and column counts both (2,1,0)), with shape
multisets L+L+L x216, straight+L+L x1296, cyclically aligned
straight+straight+L x108.  No permutation (diagonal) factor and
no stair factor (counts (2,1,0)/(1,1,1) or transpose) occurs.

Shape-conditioned bound (conditioning on the first factor; the
other factors are symmetric):
  permutation factor: bound >= 5 always ({5:7128, 6:35208}).
  stair factor:       bound >= 4 always.
  straight or L:      bound 3 possible but not forced
                      (all-straight/L triples: 74,088, of which
                      only 1,620 attain bound 3).

Lift to general subspaces: for generic weights (p, q, r) the
simultaneous torus degeneration (cell weights p_i-q_j, q_j-r_k,
r_k-p_i, all distinct) degenerates any (S, T, U) to its
coordinate pivot triple (minimum-weight independent columns of
each basis matrix), preserves <3,3,3>, and flattening rank can
only drop in the limit.  Hence the pivot triple's flattening
bound is a lower bound for the residual rank, for EVERY generic
weight choice.  Consequences:
  - if some weight choice gives a permutation pivot in any
    factor, residual rank >= 5;
  - if some weight choice gives a stair pivot, residual >= 4;
  - residual rank 3 forces every generic pivot triple to be one
    of the 1,620 coordinate minimizers (all factors straight/L,
    aligned as above): "alignment" made checkable.
Numerics below: the aligned triple of claim-034 has pivot bound
3 at 500/500 seeded random weights; 60 seeded random integer
triples each reach pivot bound 6 within 200 random weights
(generic residual flattening rank 6, the quotient dimension).

Status: PROVEN_INFORMAL (hand degeneration argument as in
claim-034, resting on this census, VERIFIED_COMPUTATIONAL);
not Lean-formalised.  Does not exclude r = 22.
"""
import itertools
import random
from collections import Counter
from fractions import Fraction

SUBS = list(itertools.combinations(range(9), 3))


def bound(S, T, U):
    e = [(i, j, k) for i in range(3) for j in range(3)
         if i * 3 + j not in S for k in range(3)
         if j * 3 + k not in T and k * 3 + i not in U]
    counts = [len({(i, j) for i, j, k in e}),
              len({(j, k) for i, j, k in e}),
              len({(k, i) for i, j, k in e})]
    return max(counts), counts, e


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


assert Counter(shape(set(X)) for X in SUBS) == {
    "L": 36, "stair": 36, "perm": 6, "straight": 6}

dist, mins = Counter(), []
shape_cond = {}
for S in SUBS:
    d = shape_cond.setdefault(shape(set(S)), Counter())
    for T in SUBS:
        for U in SUBS:
            b, counts, e = bound(set(S), set(T), set(U))
            dist[b] += 1
            d[b] += 1
            if b == 3:
                mins.append((S, T, U, counts, e))
assert dict(sorted(dist.items())) == {3: 1620, 4: 17658,
                                      5: 107784, 6: 465642}, dist
print("full census 84^3:", dict(sorted(dist.items())))
assert len(mins) == 1620
assert Counter(len(e) for *_, e in mins) == {3: 324, 4: 1296}
assert Counter(tuple(sorted(c)) for _, _, _, c, _ in mins) == {
    (3, 3, 3): 1512, (1, 3, 3): 108}
assert Counter(tuple(sorted(shape(set(X)) for X in (S, T, U)))
               for S, T, U, _, _ in mins) == {
    ("L", "L", "L"): 216, ("L", "L", "straight"): 1296,
    ("L", "straight", "straight"): 108}
print("minimizers: 1620, shapes L+L+L 216 / straight+L+L 1296 / "
      "straight+straight+L 108, no perm or stair factor")
for sh in ("perm", "stair", "straight", "L"):
    print(f"first factor {sh}: {dict(sorted(shape_cond[sh].items()))}")
assert min(shape_cond["perm"]) == 5
assert min(shape_cond["stair"]) == 4
all_sl = sum(1 for S in SUBS for T in SUBS for U in SUBS
             if all(shape(set(X)) in ("straight", "L")
                    for X in (S, T, U)))
assert all_sl == 74088
print(f"all straight/L triples: {all_sl}, only 1620 attain 3 "
      "(alignment, not shape alone)")


def pivot(basis, weights):
    """Minimum-weight independent columns of a 3x9 basis matrix."""
    sel = []
    for c in sorted(range(9), key=lambda c: weights[c]):
        cand = sel + [c]
        m = [[Fraction(basis[r][cc]) for cc in cand] for r in range(3)]
        rank = 0
        for col in range(len(cand)):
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
        if rank == len(cand):
            sel = cand
        if len(sel) == 3:
            return set(sel)
    raise AssertionError("basis rank < 3")


def pivot_bound(bases, p, q, r):
    w = ([p[i] - q[j] for i in range(3) for j in range(3)],
         [q[j] - r[k] for j in range(3) for k in range(3)],
         [r[k] - p[i] for k in range(3) for i in range(3)])
    assert all(len(set(x)) == 9 for x in w)
    return bound(*[pivot(bases[x], w[x]) for x in range(3)])[0]


def coord_basis(cells):
    return [[1 if c == cell else 0 for c in range(9)] for cell in cells]


random.seed(20261221)
aligned = [coord_basis([0, 1, 4]), coord_basis([6, 7, 8]),
           coord_basis([2, 5, 8])]
for _ in range(500):
    p = [random.random() * 10 for _ in range(3)]
    q = [random.random() * 10 for _ in range(3)]
    r = [random.random() * 10 for _ in range(3)]
    assert pivot_bound(aligned, p, q, r) == 3
print("aligned triple: pivot bound 3 at 500/500 random weights")

best_dist = Counter()
for _ in range(60):
    bases = [[[random.randint(-3, 3) for _ in range(9)]
              for _ in range(3)] for _ in range(3)]
    best = 0
    for _ in range(200):
        p = [random.random() * 10 for _ in range(3)]
        q = [random.random() * 10 for _ in range(3)]
        r = [random.random() * 10 for _ in range(3)]
        best = max(best, pivot_bound(bases, p, q, r))
    best_dist[best] += 1
assert best_dist == {6: 60}, best_dist
print("60 random integer triples: best pivot bound over 200 "
      "weights is 6 in all cases")
print("PASS: pivot-shape stratification (claim-035)")
