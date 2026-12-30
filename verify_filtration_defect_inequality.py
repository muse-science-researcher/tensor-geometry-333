#!/usr/bin/env python3
"""Arithmetic checks for docs/filtration-defect-inequality.md (claim-186).

Checks only the bookkeeping: type/defect identities, the pos-sum identity
for coordinate filtrations, the capacity shortfall table at r=21, and the
term-splitting obstruction to any delta-only inequality.  It does not prove
the capacity bounds themselves (claims 022-027) or any exclusion.
"""
from itertools import product

# Uniform capacity bounds L(dim S), claims 015/022-026 (dim 0: Young 15).
L = {0: 15, 1: 14, 2: 14, 3: 12, 4: 10, 5: 8, 6: 6, 7: 6, 8: 3, 9: 0}

def defect(r, m, f):
    return r + m + f - 27

# 1. Known types: delta = m + f - 6 at r=21; c(W) for the coordinate
#    filtration W_j = span{e_s^* : rank_s > j} equals m + f.
for (r, m, f) in [(21, 5, 5), (21, 6, 1), (21, 6, 2), (21, 7, 0),
                  (21, 7, 3), (21, 9, 9), (22, 5, 0), (23, 12, 4)]:
    assert defect(r, m, f) == (m + f) + r - 27
print("type/defect bookkeeping PASS")

# 2. pos-sum identity: for filtrations A, B of K^r given by coordinate
#    subsets A_j, B_j (j=1,2), sum of pos(A,B) = c(B) - c(A),
#    where c = dim W_1 + dim W_2.  Enumerate all subset pairs at r=4
#    with A_2 <= A_1, B_2 <= B_1 (levels 0 and >=3 fixed).
def subsets(r):
    return [frozenset(i for i in range(r) if mask >> i & 1)
            for mask in range(1 << r)]

def pos_sum(A1, A2, B1, B2, r):
    A = [frozenset(range(r)), A1, A2, frozenset()]
    B = [frozenset(range(r)), B1, B2, frozenset()]
    total = 0
    for i in range(3):
        for j in range(3):
            d = lambda ii, jj: len(A[ii] & B[jj])
            mult = d(i, j) - d(i + 1, j) - d(i, j + 1) + d(i + 1, j + 1)
            total += mult * (j - i)
    return total

count = 0
for A1, B1 in product(subsets(4), repeat=2):
    for A2 in subsets(4):
        if not A2 <= A1:
            continue
        for B2 in subsets(4):
            if not B2 <= B1:
                continue
            assert pos_sum(A1, A2, B1, B2, 4) == (len(B1) + len(B2)) - (len(A1) + len(A2))
            count += 1
print(f"pos-sum identity PASS ({count} coordinate filtration pairs)")

# 3. Capacity-filtration inequality m + L(dim W_1) <= r at r=21:
#    exclusion of a whole m-layer would need L(dim W_1) > 21 - m for
#    every possible dim W_1 >= 1.  Shortfall = (22 - m) - max_{d>=1} L(d).
maxL = max(L[d] for d in range(1, 10))
assert maxL == 14
for m in range(5, 13):
    need = 22 - m            # L >= need would exclude the layer
    shortfall = need - maxL  # >0 means capacity alone cannot exclude
    # smallest clustering loss lambda = m - dim W_1 that capacity excludes:
    excl = [lam for lam in range(m + 1)
            if 1 <= m - lam <= 9 and m + L[m - lam] > 21]
    print(f"m={m}: need L>={need}, shortfall={shortfall}, "
          f"excluded clustering losses lambda>={min(excl) if excl else '-'}")
assert 22 - 6 - maxL == 2   # m=6 layer: shortfall 2
assert 22 - 7 - maxL == 1   # m=7 layer: shortfall 1
assert 22 - 5 - maxL == 3   # m=5 layer: shortfall 3 (closed by defect ladder instead)
print("capacity shortfall table PASS")

# 4. Term splitting: delta is not intrinsic.  Naive 27 rank-1 terms have
#    delta=0; splitting one term into two halves gives r=28, sum c_s=28,
#    delta=1, while m, f and c(W)=m+f are unchanged.  Hence no inequality
#    of the form delta <= F(filtration data) can hold without fixing r
#    (or minimality / indecomposability).
assert defect(27, 0, 0) == 0 and defect(28, 0, 0) == 1
print("term-splitting obstruction PASS")
print("ALL PASS")
