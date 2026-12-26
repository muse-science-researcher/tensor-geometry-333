"""claim-131 check: support-pattern census for the (5,5) branch and
the arithmetic of u <= 11+max(t,w).

Enumerates ordered pairs (T,U) of subsets of the 4 rank-2 terms with
|T|,|U|>=2 and each support having an element outside the other
(claim-127 conditions), recounts the (t,w,h) types, and checks the
bound derivation's arithmetic case by case:
  h>=1: u <= 10+t+w (R_A<=1+t, R_B<=1+w, k=0), min(t,w)<=1,
        hence u <= 11+max(t,w);
  h=0:  t=w=2, u <= 8+2+2+1 = 13 = 11+max(t,w).
Combinatorial/arithmetic check only; the rank facts are claim-125/129.
"""
from itertools import combinations
from collections import Counter

I = {1, 2, 3, 4}
subsets = [set(c) for r in range(5) for c in combinations(sorted(I), r)]
pairs = [(T, U) for T in subsets for U in subsets
         if len(T) >= 2 and len(U) >= 2 and T - U and U - T]
assert len(pairs) == 66, len(pairs)

types = Counter()
for T, U in pairs:
    t, w, h = len(T - U), len(U - T), len(T & U)
    types[(min(t, w), max(t, w), h)] += 1
    # bound arithmetic
    if h >= 1:
        assert min(t, w) <= 1  # t=w=2,h>=1 would need >=5 terms
        assert 10 + t + w <= 11 + max(t, w)
    else:
        assert (t, w) == (2, 2)
        assert 8 + 2 + 2 + 1 == 11 + max(t, w) == 13

expected = {(2, 2, 0): 6, (1, 1, 1): 24, (1, 2, 1): 24, (1, 1, 2): 12}
assert dict(types) == expected, dict(types)
# u=12 fixed types: max(t,w)=1 -> 36 of 66; u=13 possible: 30 of 66
assert sum(v for (a, b, h), v in types.items() if b == 1) == 36
assert sum(v for (a, b, h), v in types.items() if b == 2) == 30
print("types (min,max,h):", dict(sorted(types.items())))
print("PASS")
