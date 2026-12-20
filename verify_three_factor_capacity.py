#!/usr/bin/env python3
"""Three-factor capacity at dim (3,3,3): L3 = 3 exactly (claim-034).

For subspaces S, T, U of the three factors A, B, C of <3,3,3>
(each dim 3), the residual tensor (pi_S (x) pi_T (x) pi_U)<3,3,3>
has rank at least 3, and 3 is attained.  Hence in any length-r
decomposition #{terms : a in S or b in T or c in U} <= r - 3:
the dimension-only three-factor union cap is weak (r - 3), even
though for a fixed two-factor minimizer pair (S, T) a general U
loses nothing (Koszul bound stays 7).

Thread post 67 observed the aligned collapse and the coordinate-U
distributions below; this script independently recomputes them and
adds the uniform lower bound:

- Aligned triple S = span(e00,e01,e11) (type A), T = span(e20,e21,e22),
  U = span(e02,e12,e22): surviving triples are (i,j,k) = (1,0,k),
  residual pi(e10) (x) sum_k pi(e0k) (x) pi(e_k1), rank exactly 3
  (3 terms; B-flattening rank 3).  So L3(3,3,3) <= 3.
- Coordinate census: for every coordinate triple (S,T,U), dim 3
  each, some flattening of the residual has rank >= 3 mod 1000003
  (hence over Q).  Checked over the 6 row/column-permutation types
  of S times all 84 T and 84 U (42,336 cases; every coordinate
  triple is index-permutation equivalent to one of these).
  Flattening-bound distribution over representatives:
  3:199, 4:1542, 5:5772, 6:34823.  Note a flattening rank here is
  the number of distinct cells of one factor occurring in a
  surviving triple (each row/column of the flattening matrix has
  at most one nonzero entry).
- Simultaneous torus degeneration with weights p=(0,1,3),
  q=(0,10,20), r=(0,100,200) (A-cell weights p_i-q_j, B-cell
  q_j-r_k, C-cell r_k-p_i each distinct; checked below) degenerates
  any (S,T,U) to coordinate pivot subspaces, preserves the tensor,
  and flattening rank is invariant for t != 0 and lower
  semicontinuous in the limit.  So every (S,T,U) has residual
  flattening bound >= 3, i.e. L3(3,3,3) >= 3.  Combined: = 3.
- Fixed type-A (S,T), coordinate U census (Koszul bound, all
  orientations, all p, mod 1000003; calibration U=0 strong ranks
  6,33,69,69,33,6): dim U=1: {6:3, 7:6}; dim U=2: {5:12, 6:12,
  7:12}; dim U=3: {3:1, 4:15, 5:39, 6:19, 7:10}, the unique
  bound-3 case being the aligned U above.  60 seeded random
  integer quotient maps for a general dim-3 U all give bound 7:
  alignment, not dimension, is what collapses the bound.

Status: PROVEN_INFORMAL (hand degeneration argument resting on
this census, VERIFIED_COMPUTATIONAL); not Lean-formalised.
Does not exclude r = 22.
"""
import itertools
import random
from collections import Counter
from math import ceil, comb

P = 1000003


def rank_mod(rows):
    piv = {}
    r = 0
    for row in rows:
        row = dict(row)
        while row:
            c = min(row)
            if c not in piv:
                inv = pow(row[c], -1, P)
                piv[c] = {k: v * inv % P for k, v in row.items()}
                r += 1
                break
            f = row[c]
            for k, v in piv[c].items():
                row[k] = (row.get(k, 0) - f * v) % P
                if row[k] == 0:
                    del row[k]
    return r


def entries(S, T, U):
    return [(i, j, k) for i in range(3) for j in range(3)
            if i * 3 + j not in S
            for k in range(3)
            if j * 3 + k not in T and k * 3 + i not in U]


def cells(S, T, U):
    return [[(i, j) for i in range(3) for j in range(3) if i * 3 + j not in S],
            [(j, k) for j in range(3) for k in range(3) if j * 3 + k not in T],
            [(k, i) for k in range(3) for i in range(3) if k * 3 + i not in U]]


def tensor_dict(S, T, U):
    cs = cells(S, T, U)
    idx = [{c: n for n, c in enumerate(f)} for f in cs]
    ents = {}
    for i, j, k in entries(S, T, U):
        key = (idx[0][(i, j)], idx[1][(j, k)], idx[2][(k, i)])
        ents[key] = ents.get(key, 0) + 1
    return ents, tuple(len(f) for f in cs)


def koszul_bound(ents, dims):
    best, ranks = 0, {}
    for x in range(3):
        y, z, d = (x + 1) % 3, (x + 2) % 3, dims[x]
        for p in range(d):
            dom = {(yy, sub): n for n, (yy, sub) in enumerate(
                (yy, sub) for yy in range(dims[y])
                for sub in itertools.combinations(range(d), p))}
            cod = {(sub, zz): n for n, (sub, zz) in enumerate(
                (sub, zz) for sub in itertools.combinations(range(d), p + 1)
                for zz in range(dims[z]))}
            rows = [dict() for _ in range(len(cod))]
            for e, coef in ents.items():
                for sub in itertools.combinations(range(d), p):
                    if e[x] in sub:
                        continue
                    pos = sum(1 for s in sub if s < e[x])
                    q = tuple(sorted(sub + (e[x],)))
                    r, c = cod[(q, e[z])], dom[(e[y], sub)]
                    rows[r][c] = (rows[r].get(c, 0)
                                  + coef * (-1 if pos % 2 else 1)) % P
            rk = rank_mod([{k: v for k, v in r.items() if v} for r in rows])
            ranks[(x, p)] = rk
            best = max(best, ceil(rk / comb(d - 1, p)))
    return best, ranks


def flattening_bound(S, T, U):
    ents, dims = tensor_dict(S, T, U)
    best = 0
    for x in range(3):
        y, z = (x + 1) % 3, (x + 2) % 3
        rows = [dict() for _ in range(dims[x] * dims[z])]
        for e, coef in ents.items():
            rows[e[x] * dims[z] + e[z]][e[y]] = coef
        best = max(best, rank_mod(rows))
    return best


S = {0, 1, 4}   # e00, e01, e11
T = {6, 7, 8}   # e20, e21, e22
U = {2, 5, 8}   # e02, e12, e22

# Aligned triple: residual rank exactly 3.
assert entries(S, T, U) == [(1, 0, 0), (1, 0, 1), (1, 0, 2)]
assert flattening_bound(S, T, U) == 3
print("aligned triple: surviving (1,0,k), flattening bound 3, rank = 3")

# Calibration and coordinate-U distributions at fixed type-A (S, T).
b0, ranks0 = koszul_bound(*tensor_dict(S, T, set()))
assert [ranks0[(0, p)] for p in range(6)] == [6, 33, 69, 69, 33, 6]
assert b0 == 7
for dim, expected in [(1, {6: 3, 7: 6}), (2, {5: 12, 6: 12, 7: 12}),
                      (3, {3: 1, 4: 15, 5: 39, 6: 19, 7: 10})]:
    dist, minimizers = Counter(), []
    for uc in itertools.combinations(range(9), dim):
        b, _ = koszul_bound(*tensor_dict(S, T, set(uc)))
        dist[b] += 1
        if b == 3:
            minimizers.append(uc)
    assert dict(sorted(dist.items())) == expected, (dim, dist)
    if dim == 3:
        assert minimizers == [(2, 5, 8)], minimizers
    print(f"dim U={dim}: Koszul bound distribution {expected}")

# General dim-3 U (random integer quotient map): bound stays 7.
cs = cells(S, T, set())
idx_a = {c: n for n, c in enumerate(cs[0])}
idx_b = {c: n for n, c in enumerate(cs[1])}
random.seed(20261220)
for _ in range(60):
    m = [[random.randint(-3, 3) for _ in range(9)] for _ in range(6)]
    ents = {}
    for i, j, k in entries(S, T, set()):
        a, b, c0 = idx_a[(i, j)], idx_b[(j, k)], k * 3 + i
        for z in range(6):
            if m[z][c0]:
                ents[(a, b, z)] = ents.get((a, b, z), 0) + m[z][c0]
    assert koszul_bound(ents, (6, 6, 6))[0] == 7
print("60 random general dim-3 U: Koszul bound 7 in all cases")

# Coordinate census: flattening bound >= 3 for all dim-(3,3,3) triples.
def canon_s(s):
    return min(tuple(sorted(rp[c // 3] * 3 + cp[c % 3] for c in s))
               for rp in itertools.permutations(range(3))
               for cp in itertools.permutations(range(3)))


s_types = sorted({canon_s(s) for s in itertools.combinations(range(9), 3)})
assert len(s_types) == 6
dist = Counter()
for s_rep in s_types:
    for t in itertools.combinations(range(9), 3):
        for u in itertools.combinations(range(9), 3):
            dist[flattening_bound(set(s_rep), set(t), set(u))] += 1
assert dict(sorted(dist.items())) == {3: 199, 4: 1542, 5: 5772, 6: 34823}, dist
print("coordinate census (6 S-types x 84 T x 84 U): "
      "flattening bound distribution {3:199, 4:1542, 5:5772, 6:34823}")

# Degeneration weights: cell weights distinct in each factor.
p, q, r = (0, 1, 3), (0, 10, 20), (0, 100, 200)
assert len({p[i] - q[j] for i in range(3) for j in range(3)}) == 9
assert len({q[j] - r[k] for j in range(3) for k in range(3)}) == 9
assert len({r[k] - p[i] for k in range(3) for i in range(3)}) == 9
print("torus weights p=(0,1,3) q=(0,10,20) r=(0,100,200): "
      "cell weights distinct in all three factors")
print("PASS: L3(3,3,3) = 3 exactly (claim-034)")
