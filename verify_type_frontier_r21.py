#!/usr/bin/env python3
"""Per-direction rank-type frontier for a hypothetical r=21 decomposition.

Bookkeeping synthesis of claims 103/104/106/107/108 only; no new proof.
Type (n1,n2,n3) counts terms whose factor on one chosen side has rank
1,2,3.  N=n1+2*n2+3*n3, delta=N-27, m=n2+n3, f=n3.

Exclusion rules encoded (each is a cited claim, applied cyclically):
  delta<0                       defect identity (claim-103/104)
  m<=4                          claim-104 (r>=22)
  delta=0 and f>=1              claim-103/104 (forces r=25)
  delta=1, f>=2, n2>=2          claim-106 (at most one rank-2 term)
  delta=2 and f>=4              claim-104 lemma (f<=3)
  delta=2, f=3, n2>=2           claim-107 (at most one rank-2 term)
  delta=3 and f>=5              claim-108 (f<=4)
Types not excluded by these rules are NOT asserted to occur.
"""
R = 21

def excluded(n1, n2, n3):
    delta = n1 + 2 * n2 + 3 * n3 - 27
    m, f = n2 + n3, n3
    if delta < 0: return "delta<0"
    if m <= 4: return "claim-104 m<=4"
    if delta == 0 and f >= 1: return "claim-103/104 delta0 f>=1"
    if delta == 1 and f >= 2 and n2 >= 2: return "claim-106"
    if delta == 2 and f >= 4: return "claim-104 delta2 f<=3"
    if delta == 2 and f == 3 and n2 >= 2: return "claim-107"
    if delta == 3 and f >= 5: return "claim-108 delta3 f<=4"
    return None

rows = []
for n3 in range(R + 1):
    for n2 in range(R + 1 - n3):
        n1 = R - n2 - n3
        delta = n1 + 2 * n2 + 3 * n3 - 27
        rows.append((n1, n2, n3, delta, excluded(n1, n2, n3)))

open_rows = [r for r in rows if r[4] is None]
print(f"r={R}: {len(rows)} types, {len(open_rows)} not excluded by claims 103/104/106/107/108")
for m in range(0, R + 1):
    sel = [r for r in open_rows if r[1] + r[2] == m]
    if sel:
        print(f"m={m}: " + ", ".join(f"({a},{b},{c})d={d}" for a, b, c, d, _ in sel))

# Spot checks against the cited claims.
assert excluded(16, 3, 2) == "claim-106"          # r=21,m=5,f=2
assert excluded(16, 2, 3) == "claim-107"          # r=21,m=5,f=3
assert excluded(16, 1, 4) is None                 # restricted, not excluded (claim-108)
assert excluded(16, 0, 5) is None                 # delta=4, next frontier
assert excluded(15, 4, 2) is None                 # m=6, delta=2, f=2: not excluded
assert excluded(15, 6, 0) is None                 # m=6, delta=0
assert excluded(15, 3, 3) is None                 # m=6, delta=3, f=3
assert excluded(15, 2, 4) is None                 # m=6, delta=4
# Minimal delta among open types, per m.
for m in (5, 6, 7):
    sel = [r for r in open_rows if r[1] + r[2] == m]
    print(f"m={m} minimal open delta = {min(r[3] for r in sel)}")
print("PASS: type frontier bookkeeping consistent with claims 103/104/106/107/108")
