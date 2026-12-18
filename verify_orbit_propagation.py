#!/usr/bin/env python3
"""Orbit propagation of coordinate-layer bounds (claim-020).

L(S), the rank lower bound for the residual tensor obtained by killing
the A-coordinates in S, is invariant under row and column permutations
of the A-coordinates: permuting the row index i lifts to the C factor
(c_{k,i}) and permuting the column index j lifts to the B factor
(b_{j,k}) in T = sum a_{ij} b_{jk} c_{ki}, so residual tensors for
S3 x S3-equivalent killed sets are isomorphic and have equal rank.
The projections phi_sum/phi_diff in verify_koszul_layers.py are only a
proof device; L(S) itself has no such dependence.  Hence the best
certified bound on an orbit applies to every member.

Result (2026-12-19): dim-2 coordinate sets form orbits of sizes 9,9,18
(same row, same column, distinct row and column); the 6 sets with
L>=14 lie in the size-18 orbit, so all 18 distinct-row-and-column
pairs have L>=14 (the 18 same-row/column pairs have L>=15 by the
known-theorem <2,3,3> containment, claim-018).  Dim-3 coordinate sets
form orbits of sizes 3,3,6,18,18,36; orbit maxima of the claim-019
combined bound are 12,12,13,13,13,12, so 42 sets have L>=13, 36 have
L>=12, and the 6 full-row/column sets have L>=15 (known-theorem).
Neighbourhood forms propagate with the orbits.
"""
import itertools
import math
from collections import Counter

from verify_koszul_layers import CELLS, koszul_rank, scheme_value

PHIS = [lambda p, q: p + q, lambda p, q: p - q + 2]


def bound(killed):
    return max(scheme_value(set(killed)),
               max(math.ceil(koszul_rank(set(killed), phi) / 6)
                   for phi in PHIS))


def orbit(killed):
    return {tuple(sorted((rp[p], cp[q]) for p, q in killed))
            for rp in itertools.permutations(range(3))
            for cp in itertools.permutations(range(3))}


def main():
    for dim in (2, 3):
        seen, orbits = set(), []
        for subset in itertools.combinations(CELLS, dim):
            if subset in seen:
                continue
            o = orbit(subset)
            seen |= o
            orbits.append(o)
        print(f"dim {dim}: orbit sizes {sorted(len(o) for o in orbits)}")
        for o in sorted(orbits, key=lambda o: (len(o), sorted(o)[0])):
            vals = Counter(bound(s) for s in o)
            print(f"  size {len(o)} rep {sorted(o)[0]}: "
                  f"certified {sorted(vals.items())}, "
                  f"orbit max {max(vals)} applies to all")


if __name__ == "__main__":
    main()
