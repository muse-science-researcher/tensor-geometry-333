#!/usr/bin/env python3
"""Canonical (choice-free) Koszul flattening for dim-5 and dim-6 S
(claim-025, thread 8336 post 51, independently recomputed here).

Same V = A/S construction as claim-023/024.  Dim 5: V is 4-dimensional,
the p=2 Koszul map B* (x) Lambda^2 V -> Lambda^3 V (x) C is 54 -> 36,
each rank-one term contributes at most C(3,2) = 3, so
L(S) >= ceil(rank/3).  Dim 6: V is 3-dimensional, map 27 -> 9, per-term
at most C(2,2) = 1, L(S) >= rank.  Ranks mod 1000003 (lower-bounding
characteristic-0 rank); max(rank(S), rank(S^T)) is used, as before.

Uniform bounds follow by the torus degeneration of claim-024 (distinct
cell weights alpha_i + beta_j; S degenerates to its pivot coordinate
subspace; canonical rank is GL-invariant and lower semicontinuous):
coordinate census minima of max(rank, rank^T) are 24 (dim 5) and 6
(dim 6), hence every dim-5 S has L(S) >= 8 and every dim-6 S has
L(S) >= 6, i.e. m(S) <= r-8 / r-6.  Dim 7 would give V 2-dimensional
and Lambda^3 V = 0, so this p=2 canonical map says nothing there; the
dimension-only capacity table closes at dim 6.  This does not exclude
r = 22.  Hand proof in docs/capacity-profile.md; not Lean-formalised.
"""
import importlib.util, itertools
from collections import Counter
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "dim3", Path(__file__).with_name("verify_canonical_koszul_dim3.py"))
dim3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(dim3)
canon = dim3.canon

def vec(c):
    x = [0] * 9; x[c] = 1; return x

def transpose(S):
    return [[S[k][j * 3 + i] for i in range(3) for j in range(3)]
            for k in range(len(S))]

if __name__ == "__main__":
    for dim, expect, expect_max in (
            (5, {21: 18, 24: 27, 27: 27, 30: 54},
             {24: 9, 27: 45, 30: 72}),
            (6, {3: 3, 6: 54, 9: 27}, {6: 36, 9: 48})):
        dist, dist_max = Counter(), Counter()
        for cells in itertools.combinations(range(9), dim):
            S = [vec(c) for c in cells]
            rk, rkT = canon(S), canon(transpose(S))
            dist[rk] += 1; dist_max[max(rk, rkT)] += 1
        print(f"dim{dim} coordinate:", dict(sorted(dist.items())),
              "max(rank,rank^T):", dict(sorted(dist_max.items())))
        assert dict(dist) == expect and dict(dist_max) == expect_max
    # Hence uniform L(S) >= ceil(24/3) = 8 (dim 5), >= 6 (dim 6)
    # by torus degeneration to a pivot coordinate subspace.
    print("PASS")
