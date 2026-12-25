#!/usr/bin/env python3
"""Bookkeeping checks for claim-121 (r=21, m=6 layer table).

Arithmetic only: type counts, the special-direction split behind
claim-120's 207936, and the tail rank sum tau when the five
highest-rank terms of an m=6 type are selected (claim-119 applies
to 5 invertible, or 4 invertible + 1 rank-2, with tau >= 17).
No new proof; feasible type tables are not decompositions.
"""
from itertools import product

def check(ok, what):
    if not ok:
        raise AssertionError(what)

# One-direction types r=21: (n1,n2,n3), m=n2+n3, f=n3, delta=rank sum-27.
types = [(21 - n2 - n3, n2, n3) for n3 in range(22) for n2 in range(22 - n3)]
check(len(types) == 253, "253 types")
check(sum(1 for t in types if t[1] + t[2] >= 6) == 232, "m>=6 types 232")
check(sum(m + 1 for m in range(6, 22)) == 232, "sum_{m=6}^{21}(m+1)=232")
check(232 ** 3 == 12487168, "232^3")

# Infeasible 15: (15,4,2) position x ordered pair with f=(21,>=20) or reverse.
big_f = [t for t in types if t[2] >= 20]
check(sorted(big_f) == [(0, 0, 21), (0, 1, 20), (1, 0, 20)], "f>=20 types")
pairs = [(x, y) for x, y in product(big_f, repeat=2)
         if (x[2] == 21 and y[2] >= 20) or (y[2] == 21 and x[2] >= 20)]
check(len(pairs) == 5 and 3 * len(pairs) == 15, "infeasible 15, no double count")

# Special-direction split: 4 special, 228 non-special open types.
check(4 * 228 ** 2 == 207936, "exactly one special, position fixed")
check(3 * 4 * 228 ** 2 == 623808, "exactly one special, ordered")
check(3 * 4 ** 2 * 228 + 4 ** 3 == 11008, ">=2 special")
check(228 ** 3 + 623808 + 11008 == 232 ** 3, "split sums to 232^3")

# m=6 layer: type (15,6-f,f), delta=f. Select the five highest-rank
# terms; tau = rank sum of the remaining 16 terms.
rows = []
for f in range(7):
    ranks = sorted([1] * 15 + [2] * (6 - f) + [3] * f, reverse=True)
    tau = sum(ranks[5:])
    rows.append((f, tau))
    print(f"f={f} type=(15,{6-f},{f}) delta={f} top5={ranks[:5]} tau={tau}")
check(rows == [(f, 17) for f in range(6)] + [(6, 18)],
      "tau table")
# claim-119 covers f=5 (5 invertible) and f=4 (4 invertible + rank-2):
# both sit exactly at tau=17, i.e. equality, not exclusion.
# f=6 selecting 5 invertible leaves tau=18: slack 1, no contradiction;
# selecting all 6 invertible leaves tau=15 and claim-119 section 5.2
# forces (a,b,u,v,p,q)=(4,4,12,8,5,5) instead of excluding.
check(15 + 3 == 18 and 15 == 15, "f=6 tails")

# f=6, S = all 6 invertible, tau=15: a,b>=4, u>=12, v<=a+b,
# v>=3(a+b-6) forces a+b<=9; (4,5)/(5,4) then give v<=9, J^Gamma=0,
# J=0, u=9<12. Only (4,4) survives the inequalities.
surviving = []
for a, b in product(range(4, 7), repeat=2):
    if 3 * (a + b - 6) > a + b:
        continue
    if a + b == 9:
        continue  # J=0 case above, u=9<12
    surviving.append((a, b))
check(surviving == [(4, 4)], "f=6 (a,b)=(4,4) only")

print("PASS: claim-121 arithmetic (232 types, 15 infeasible, "
      "207936 = exactly-one-special at fixed position, m=6 tau table)")
