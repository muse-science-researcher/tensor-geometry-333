#!/usr/bin/env python3
"""j-profile stratification of two-factor capacity (claim-029).

Refines claim-028.  For coordinate S (first factor) and T (second
factor) let s_j = #cells of S in column j (the contracted index) and
t_j = #cells of T in row j.  The joint j-profile is the multiset of
pairs (s_j, t_j), j=0,1,2.  Census (GF(2) Koszul bound as in
verify_two_factor_capacity.py, both orientations, all p):

dim (3,3): the bound 7 occurs only for the anti-aligned concentrated
profile {(2,0),(1,0),(0,3)} (up to swapping S/T), and there only for
72 of its 108 pairs: T a full row (resp. S a full column) and S
(resp. T) an L-tromino (row and column profiles both (2,1,0)) in the
two columns (resp. rows) different from the full row/column index.
The other 36 pairs of that profile (transversal type, row profile
(1,1,1)) have bound 9.  Every other j-profile has bound >= 8.

dim (2,3): the bound 8 occurs only for profile {(1,0),(1,0),(0,3)},
9 of its 27 pairs (T a full row, S two cells of one row in the other
two columns); every other profile has bound >= 9.

Exactness over Q: for a minimizer representative the strong-orientation
Koszul ranks over Q are 33,69,69,33 at p=1..4 (dim (3,3), value
exactly 7; weak orientation <= 6) and the value is exactly 8 for a
dim-(2,3) minimizer representative, so this Koszul method cannot
raise the bound on the minimizer pairs.  (A mod-p value alone would
not cap the characteristic-0 value; the rational ranks do.  All 72
resp. 9 minimizers are index-permutation images of the
representatives.)  Independent recomputation of thread post 57's
minimizer shapes and rational ranks, which matched.

Structural corollary (hand argument in docs/capacity-profile.md):
Koszul rank is lower semicontinuous under the simultaneous torus
degeneration of claim-028, so the bound of any pivot limit pair is a
lower bound for the original (S,T).  Hence if dim S = dim T = 3 and
the residual rank equals 7 (capacity tight), every simultaneous
torus degeneration of (S,T) (any weights with distinct A-cell and
B-cell weights) must land on one of the 72 minimizer pairs; in
particular every pivot j-profile is anti-aligned concentrated.
Similarly dim (2,3) tightness (residual rank 8) forces every pivot
limit to be one of the 9 minimizers.  Which (S,T) satisfy this for
all weight choices is open.  Does not exclude r=22.
"""
import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil, comb


def rank_gf2(rows):
    piv = {}
    r = 0
    for x in rows:
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                r += 1
                break
    return r


def koszul_entries(S, T, p, side):
    A = [(i, j) for i in range(3) for j in range(3) if i * 3 + j not in S]
    B = [(j, k) for j in range(3) for k in range(3) if j * 3 + k not in T]
    entries = [(a, b, (a[0], b[1])) for a in A for b in B if a[1] == b[0]]
    if side == "V":
        basis, other = A, B
        triples = [(A.index(a), B.index(b), c[0] * 3 + c[1])
                   for a, b, c in entries]
    else:
        basis, other = B, A
        triples = [(B.index(b), A.index(a), c[0] * 3 + c[1])
                   for a, b, c in entries]
    d = len(basis)
    dom = {(x, sub): i for i, (x, sub) in enumerate(
        (x, sub) for x in range(len(other))
        for sub in itertools.combinations(range(d), p))}
    cod = {(sub, y): i for i, (sub, y) in enumerate(
        (sub, y) for sub in itertools.combinations(range(d), p + 1)
        for y in range(9))}
    return triples, dom, cod, d


def koszul_rank_gf2(S, T, p, side):
    triples, dom, cod, d = koszul_entries(S, T, p, side)
    rows = [0] * len(cod)
    for ai, bi, c in triples:
        for sub in itertools.combinations(range(d), p):
            if ai in sub:
                continue
            Q = tuple(sorted(sub + (ai,)))
            rows[cod[(Q, c)]] ^= 1 << dom[(bi, sub)]
    return rank_gf2(rows)


def pair_bound(S, T):
    best = 0
    for side, dim in (("V", 9 - len(S)), ("W", 9 - len(T))):
        for p in range(dim):
            r = koszul_rank_gf2(S, T, p, side)
            best = max(best, ceil(r / comb(dim - 1, p)))
    return best


def jprofile(S, T, swap_canonical):
    s = tuple(sum(1 for c in S if c % 3 == j) for j in range(3))
    t = tuple(sum(1 for c in T if c // 3 == j) for j in range(3))
    key = tuple(sorted(zip(s, t), reverse=True))
    if swap_canonical:
        key = min(key, tuple(sorted(zip(t, s), reverse=True)))
    return key


# dim (3,3): profile -> (count, min bound, distribution)
groups = defaultdict(list)
minimizers = []
for S in itertools.combinations(range(9), 3):
    for T in itertools.combinations(range(9), 3):
        b = pair_bound(set(S), set(T))
        groups[jprofile(S, T, True)].append(b)
        if b == 7:
            minimizers.append((S, T))
summary = {k: (len(v), min(v), dict(sorted(Counter(v).items())))
           for k, v in groups.items()}
low = {k: v for k, v in summary.items() if v[1] == 7}
assert list(low) == [((2, 0), (1, 0), (0, 3))], low
assert low[((2, 0), (1, 0), (0, 3))] == (108, 7, {7: 72, 9: 36})
assert all(v[1] >= 8 for k, v in summary.items()
           if k != ((2, 0), (1, 0), (0, 3)))
assert len(minimizers) == 72
ROWS = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
COLS = [(0, 3, 6), (1, 4, 7), (2, 5, 8)]


def is_L(cells):
    rp = sorted((sum(1 for c in cells if c // 3 == i) for i in range(3)),
                reverse=True)
    cp = sorted((sum(1 for c in cells if c % 3 == j) for j in range(3)),
                reverse=True)
    return rp == [2, 1, 0] and cp == [2, 1, 0]


n_trow = sum(1 for S, T in minimizers if T in ROWS and is_L(S))
n_scol = sum(1 for S, T in minimizers if S in COLS and is_L(T))
assert (n_trow, n_scol) == (36, 36), (n_trow, n_scol)
print("dim(3,3): bound 7 only at profile ((2,0),(1,0),(0,3)) "
      "72/108 pairs (36 T-full-row+L, 36 S-full-column+L; "
      "other 36 bound 9); all other profiles >= 8")

# dim (2,3)
groups = defaultdict(list)
minimizers23 = []
for S in itertools.combinations(range(9), 2):
    for T in itertools.combinations(range(9), 3):
        b = pair_bound(set(S), set(T))
        groups[jprofile(S, T, False)].append(b)
        if b == 8:
            minimizers23.append((S, T))
summary = {k: (len(v), min(v), dict(sorted(Counter(v).items())))
           for k, v in groups.items()}
low = {k: v for k, v in summary.items() if v[1] == 8}
assert list(low) == [((1, 0), (1, 0), (0, 3))], low
assert low[((1, 0), (1, 0), (0, 3))] == (27, 8, {8: 9, 10: 18})
assert all(v[1] >= 9 for k, v in summary.items()
           if k != ((1, 0), (1, 0), (0, 3)))
assert len(minimizers23) == 9
assert all(T in ROWS and S[0] // 3 == S[1] // 3
           and S[0] % 3 != T[0] // 3 and S[1] % 3 != T[0] // 3
           for S, T in minimizers23)
print("dim(2,3): bound 8 only at profile ((1,0),(1,0),(0,3)) "
      "9/27 pairs; all other profiles >= 9")


# exact rational Koszul ranks for minimizer representatives
def rank_q(M):
    M = [row[:] for row in M]
    r = 0
    rows = len(M)
    cols = len(M[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def koszul_value_q(S, T):
    out = {}
    for side in "VW":
        dim = 9 - len(S) if side == "V" else 9 - len(T)
        vals = []
        for p in range(dim):
            triples, dom, cod, d = koszul_entries(set(S), set(T), p, side)
            M = [[Fraction(0)] * len(dom) for _ in range(len(cod))]
            for ai, bi, c in triples:
                for sub in itertools.combinations(range(d), p):
                    if ai in sub:
                        continue
                    Q = tuple(sorted(sub + (ai,)))
                    pos = sum(1 for x in sub if x < ai)
                    M[cod[(Q, c)]][dom[(bi, sub)]] += Fraction((-1) ** pos)
            rk = rank_q(M)
            vals.append((p, rk, ceil(rk / comb(dim - 1, p))))
        out[side] = vals
    return out


S, T = minimizers[0]
v = koszul_value_q(S, T)
assert [rk for _, rk, _ in v["V"]] == [6, 33, 69, 69, 33, 6], v
assert max(x for _, _, x in v["V"]) == 7
assert max(x for _, _, x in v["W"]) <= 6
print(f"dim(3,3) minimizer rep S={S} T={T}: rational Koszul ranks "
      f"V={[rk for _, rk, _ in v['V']]} value exactly 7")

S, T = minimizers23[0]
v = koszul_value_q(S, T)
assert max(x for _, _, x in v["V"] + v["W"]) == 8, v
print(f"dim(2,3) minimizer rep S={S} T={T}: rational Koszul value "
      f"exactly 8")

print("PASS")
