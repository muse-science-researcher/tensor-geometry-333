#!/usr/bin/env python3
"""Two-factor simultaneous capacity for <3,3,3> (claim-028).

For subspaces S of the first factor A and T of the second factor B,
the residual tensor (pi_S (x) pi_T (x) id)<3,3,3> has rank at least
L2(dim S, dim T), where for dims 1..3

    L2 = [[12, 11, 10],
          [11, 10,  8],
          [10,  8,  7]]

Hence in any length-r decomposition, the number of terms with
a in S or b in T is at most r - L2(dim S, dim T) (at r = 22:
[[10,11,12],[11,12,14],[12,14,15]]).

Proof route (hand proof in docs/capacity-profile.md): Koszul
flattenings of the residual tensor in both orientations
(W* (x) Lambda^p V -> Lambda^{p+1} V (x) C and the V/W swap,
V = A/S, W = B/T; per surviving rank-one term at most C(dim V-1, p)
resp. C(dim W-1, p)), plus simultaneous torus degeneration of
(S, T) to pivot coordinate subspaces (diagonal weights
p = (0,1,3), q = (0,10,20), r = (0,100,200) make all A-cell weights
p_i - q_j and all B-cell weights q_j - r_k distinct), so the
coordinate census below gives the uniform bound.

This script computes the coordinate census over GF(2): rank over
GF(2) of a {0,+-1}-matrix lower-bounds its characteristic-0 rank
(an odd minor is a nonzero integer minor), so the resulting bounds
are valid over Q, possibly weaker than exact ranks.  Positive
control: dim (3,3) minimizers (72 pairs, bound 7) were also checked
mod 1000003 and still give exactly 7, so this Koszul method cannot
raise L2(3,3) above 7.  Not Lean-formalised; does not exclude r=22.
"""
import itertools
from collections import Counter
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


def koszul_rank_gf2(S, T, p, side):
    A = [(i, j) for i in range(3) for j in range(3) if i * 3 + j not in S]
    B = [(j, k) for j in range(3) for k in range(3) if j * 3 + k not in T]
    entries = [(a, b, (a[0], b[1])) for a in A for b in B if a[1] == b[0]]
    if side == "V":
        basis, other = A, B
        triples = [(A.index(a), B.index(b), c[0] * 3 + c[1]) for a, b, c in entries]
    else:
        basis, other = B, A
        triples = [(B.index(b), A.index(a), c[0] * 3 + c[1]) for a, b, c in entries]
    d = len(basis)
    dom = {
        (x, sub): i
        for i, (x, sub) in enumerate(
            (x, sub)
            for x in range(len(other))
            for sub in itertools.combinations(range(d), p)
        )
    }
    cod = {
        (sub, y): i
        for i, (sub, y) in enumerate(
            (sub, y)
            for sub in itertools.combinations(range(d), p + 1)
            for y in range(9)
        )
    }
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


EXPECTED = {
    (1, 1): (12, {12: 81}),
    (1, 2): (11, {11: 81, 12: 243}),
    (1, 3): (10, {10: 153, 11: 495, 12: 108}),
    (2, 2): (10, {10: 189, 11: 1107}),
    (2, 3): (8, {8: 9, 9: 612, 10: 1746, 11: 657}),
    (3, 3): (7, {7: 72, 8: 1575, 9: 3912, 10: 1386, 11: 111}),
}

COLS = [(0, 3, 6), (1, 4, 7), (2, 5, 8)]
ROWS = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]

for (d, e), (exp_min, exp_dist) in EXPECTED.items():
    vals = []
    minimizers = []
    for S in itertools.combinations(range(9), d):
        for T in itertools.combinations(range(9), e):
            b = pair_bound(set(S), set(T))
            vals.append(b)
            if (d, e) == (3, 3) and b == exp_min:
                minimizers.append((S, T))
    dist = dict(sorted(Counter(vals).items()))
    assert min(vals) == exp_min, (d, e, min(vals))
    assert dist == exp_dist, (d, e, dist)
    print(f"dim({d},{e}) L2>={exp_min} dist={dist}")
    if (d, e) == (3, 3):
        assert len(minimizers) == 72
        s_col = sum(1 for S, T in minimizers if S in COLS)
        t_row = sum(1 for S, T in minimizers if T in ROWS)
        assert s_col == 36 and t_row == 36, (s_col, t_row)
        assert all(S in COLS or T in ROWS for S, T in minimizers)
        print("dim(3,3) minimizers: 72, 36 with S a full column, "
              "36 with T a full row")

print("PASS")
