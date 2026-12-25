"""Audit of docs/results-matrix.md (claim-115) against claims 103-112.

One direction, characteristic 0. A type is (n1,n2,n3), r=n1+n2+n3,
m=n2+n3, f=n3, rank sum = r+m+f, delta = rank sum - 27.
Rules encoded (each is a cited claim, no new proof here):
  delta>=0                       (claim-103, D idempotent of rank delta)
  m<=4  => r>=22                 (claim-104)
  delta=0, f>=1 => r>=25         (claim-103)
  delta=1, f>=2 => n2<=1         (claim-106)
  delta=2, f=3  => n2<=1         (claim-107)
  delta=3       => f<=4          (claim-108)
  delta=3, f=4  => n2=0          (claim-112)
Bookkeeping only: 'open' means not excluded by these rules.
"""
def excluded(r, n1, n2, n3):
    m, f = n2 + n3, n3
    delta = r + m + f - 27
    if delta < 0: return "delta<0"
    if m <= 4 and r <= 21: return "claim-104"
    if delta == 0 and f >= 1 and r < 25: return "claim-103"
    if delta == 1 and f >= 2 and n2 >= 2: return "claim-106"
    if delta == 2 and f == 3 and n2 >= 2: return "claim-107"
    if delta == 3 and f >= 5: return "claim-108"
    if delta == 3 and f == 4 and n2 >= 1: return "claim-112"
    return None

def types(r):
    for n3 in range(r + 1):
        for n2 in range(r + 1 - n3):
            yield (r - n2 - n3, n2, n3)

for r in (20, 21, 22):
    ts = list(types(r))
    op = [t for t in ts if excluded(r, *t) is None]
    print(f"r={r}: {len(ts)} types, {len(op)} open, {len(ts)-len(op)} excluded")
    for m in range(0, 9):
        row = []
        for f in range(0, 7):
            n2, n3 = m - f, f
            n1 = r - m
            if n2 < 0 or n1 < 0:
                row.append("  .  ")
            else:
                e = excluded(r, n1, n2, n3)
                row.append(" open" if e is None else " excl")
        print(f"  m={m}: " + " ".join(row) + "   (f=0..6)")

# The two cells claim-115 printed wrongly:
assert excluded(22, 17, 3, 2) is None, "(17,3,2) r=22 must be OPEN (delta=2,f=2)"
assert excluded(22, 18, 2, 2) == "claim-106", "(18,2,2) r=22 excluded by 106"
assert excluded(22, 17, 1, 4) is None, "(17,1,4) r=22 delta=4 must be OPEN"
assert excluded(22, 18, 0, 4) is None, "(18,0,4) r=22 delta=3,f=4,n2=0 OPEN"
assert excluded(21, 16, 0, 5) is None, "(16,0,5) r=21 open"
assert excluded(21, 16, 1, 4) == "claim-112"
# r=21 open count must match claim-114 (233/253)
assert sum(1 for t in types(21) if excluded(21, *t) is None) == 233
print("PASS: matrix audit; claim-115 r=22 row corrected "
      "((17,3,2) open, (18,2,2) excluded; delta of (17,1,4) is 4 not 3)")
