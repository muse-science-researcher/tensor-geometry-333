"""claim-142 checks: support census 66/30, q normalisation, (15,5,1) table.

Sanity checks only; the hand proof in
docs/m6-f2-55-remaining-types-transfer.md is not machine-proved here.
"""
from itertools import combinations

# 1. Support census: ordered pairs (T,U) of subsets of a 4-set,
#    t,w >= 1, t+h >= 2, w+h >= 2.
subs = [set(c) for r in range(5) for c in combinations(range(4), r)]
census = {}
for T in subs:
    for U in subs:
        t, w, h = len(T - U), len(U - T), len(T & U)
        if t >= 1 and w >= 1 and t + h >= 2 and w + h >= 2:
            census[(t, w, h)] = census.get((t, w, h), 0) + 1
assert census == {(2, 2, 0): 6, (2, 1, 1): 12, (1, 2, 1): 12,
                  (1, 1, 1): 24, (1, 1, 2): 12}, census
total = sum(census.values())
remaining = census[(2, 2, 0)] + census[(1, 1, 1)]
assert (total, remaining) == (66, 30)
print(f"support census total={total} remaining={remaining} OK")

# 2. q normalisation over F_p: q -> q + t p.
#    p != 0: some t sends q to 0.  p == 0: q unchanged for all t.
for p_ in (5, 7):
    for p in range(p_):
        for q in range(p_):
            reached = {(q + t * p) % p_ for t in range(p_)}
            if p != 0:
                assert reached == set(range(p_))
            else:
                assert reached == {q}
print("q normalisation (p!=0 kills q, p=0 fixes q) OK")

# 3. (15,5,1) forced table from claim-141 section 2.3:
#    x=2, y=0,1,2, S_A=3, S_B=0,2,3; check S_A+S_B <= 2(x+y)-1-[x=y=2]
#    and the dual-side reading (y=2 both sides case 1; y<=1 S_B binds first).
table = [(2, 0, 3, 0), (2, 1, 3, 2), (2, 2, 3, 3)]
for x, y, sa, sb in table:
    assert sa + sb <= 2 * (x + y) - 1 - (1 if x == y == 2 else 0)
    assert sa == 3
print("(15,5,1) table", table, "OK")
print("PASS")
