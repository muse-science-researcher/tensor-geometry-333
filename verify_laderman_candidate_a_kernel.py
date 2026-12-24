"""Kernel dimension of the projected Koszul certificate (claim-095 follow-up).

For the four undecided Laderman residuals (claim-094), the 27x27
projected Koszul matrix K(P) never exceeded rank 25 in 720 seeded
samples (claim-095), so its kernel has dimension >= 2 in every sample.
This script measures the exact kernel dimension distribution over the
same seeded sample design (60 projections per candidate/direction,
entries -3..3, exact ranks mod 1009), and tests whether the kernels
share a common vector: for each candidate/direction, the stacked
system of 10 sampled K(P) matrices is solved exactly mod 1009; a
common kernel vector would survive stacking.  Also checks the Koszul
bound arithmetic: ranks 81/315/663/840/663/315/81 over per-term
contributions C(8,p) give ratios whose ceilings are 11,12,12,12,12,12,11,
so p=2,3,5,6 already force rank >= 12, with p=4 exactly 12 (remainder 0).
Measurement only: no rank-13 exclusion is claimed.
"""
from collections import Counter
from math import comb, ceil

import numpy as np

src = open("verify_laderman_center_corners.py").read()
exec(src.split("N=[19")[0])  # defines T (23 Laderman terms) and tensor()

N = [19, 20, 21, 22, 23]
E = [1, 3, 6, 10, 11, 14]
CANDS = {"A": [2, 4, 5], "B": [7, 8, 9], "C": [12, 13, 15], "D": [16, 17, 18]}


def resid(ids):
    return tensor(T[np.array(ids) - 1]).reshape(9, 9, 9)


def rank_mod(A, p=1009):
    A = A.copy() % p
    n = 0
    for a in A.T:
        u = np.flatnonzero(a[n:])
        if not len(u):
            continue
        i = n + u[0]
        A[[n, i]] = A[[i, n]]
        A[n + 1:] = (A[n + 1:] - np.outer(a[n + 1:], A[n] * pow(int(a[n]), -1, p) % p)) % p
        n += 1
    return n


def kmat(S, P, j):
    a, b, c = (P @ np.moveaxis(S, j, 0).reshape(9, 81)).reshape(3, 9, 9)
    z = a * 0
    return np.block([[z, -c, b], [c, z, -a], [-b, a, z]])


rng = np.random.default_rng(20261225)
total = Counter()
for name, J in CANDS.items():
    S = resid(N + E + J)
    for j in range(3):
        Ps = [rng.integers(-3, 4, size=(3, 9)) for _ in range(60)]
        kdims = Counter(27 - rank_mod(kmat(S, P, j)) for P in Ps)
        total.update(kdims)
        # Common kernel vector across 10 sampled projections?
        stacked = np.vstack([kmat(S, P, j) for P in Ps[:10]])
        common = 27 - rank_mod(stacked)
        print(name, "dir", j, "kernel dim dist", dict(sorted(kdims.items())),
              "common kernel dim (10 stacked)", common)
        assert min(kdims) >= 2
print("total kernel dim dist over 720 samples", dict(sorted(total.items())))

ranks = [81, 315, 663, 840, 663, 315, 81]
ratios = [r / comb(8, p) for p, r in enumerate(ranks, start=1)]
print("Koszul ratios", [round(x, 4) for x in ratios],
      "ceilings", [ceil(x) for x in ratios])
assert [ceil(x) for x in ratios] == [11, 12, 12, 12, 12, 12, 11]
# Deficit if residual rank were 13 (resp. 14): R*C(8,p) - rank_p.
for R in (13, 14):
    print("deficit R=", R, [R * comb(8, p) - r for p, r in enumerate(ranks, start=1)])
print("PASS")
