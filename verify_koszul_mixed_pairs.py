#!/usr/bin/env python3
"""Mixed pairs and alignment for the Koszul drop (claim-040).

Claim-039 tested patterns (X,X,X)/(generic,X,X)/(generic,generic,X)
for 15 structured families of 3-planes and found residual rank
<= 8 (Koszul bound <= 8, i.e. p=2 Koszul rank <= 80 in every
direction) only with two equal very special factors.  This script
tests the mixed pattern (generic,X,Y) for all 225 ordered pairs
X,Y from the same 15 families, then probes alignment and cyclic
orientation on the hits.

Result (mod 1000003, seeded representatives as in claim-039;
the whole table recomputed on a second draw of the generic and
random-family representatives gives the identical hit set and
identical p=2 ranks):

  * Exactly 9 of 225 ordered pairs reach bound 8; the other 216
    give bound 9 (residual rank >= 9 certified).  The 9 hits:
    (strict-upper, strict-upper) p2 [60,71,71];
    (strict-upper, fixed-image-line) [75,76,72];
    (fixed-image-line, Y) for Y in {skew, strict-upper,
    two-cols-generic, fixed-kernel-generic, zero-diag-generic}
    all with p2 [80,72,78]; and (fixed-image-line, diag) and
    (fixed-image-line, fixed-image-line) with p2 [70,60,78].
    So a fixed-image-line factor in the middle slot (cyclically
    after the generic factor) does most of the work: it needs
    only a mildly special third factor, while the reverse order
    (generic,Y,fixed-image-line) reaches 8 only for
    Y = strict-upper.
  * Orientation is chiral: the cyclic rotations of
    (generic, fixed-image-line, skew) all give bound 8 with p2 a
    cyclic shift of [80,72,78], while the three reversals give
    bound 9 (one direction stays at 90).  The residual problem
    is cyclically symmetric but not reflection symmetric.
  * Alignment matters where the families have moduli: a
    fixed-image-line {u v^T} with generic v=(1,2,3) still pairs
    with skew to bound 8 (same p2), but no longer with the
    coordinate diagonal subalgebra (bound 9, p2 [90,78,78]);
    strict-upper conjugated to a generic flag pairs with itself
    to bound 8 (same p2 [60,71,71]) and with fixed-image-line
    in either order, but strict-upper against a differently
    flagged strict-upper (generic flag, or the opposite flag
    strict-lower) gives bound 9.  Two copies of a degenerate
    family help only when aligned.

Necessary-condition exploration only; does not exclude r = 22.
Not Lean-formalised.  Runtime ~3 minutes (two full tables).
"""
import collections
import fractions
import itertools
import math

import verify_koszul_families as vk
from verify_hitting_koszul import annihilator, residual

EXPECTED_HITS = {
    ("strict-upper", "strict-upper"): [60, 71, 71],
    ("strict-upper", "fixed-image-line"): [75, 76, 72],
    ("fixed-image-line", "skew"): [80, 72, 78],
    ("fixed-image-line", "diag"): [70, 60, 78],
    ("fixed-image-line", "strict-upper"): [80, 72, 78],
    ("fixed-image-line", "two-cols-generic"): [80, 72, 78],
    ("fixed-image-line", "fixed-image-line"): [70, 60, 78],
    ("fixed-image-line", "fixed-kernel-generic"): [80, 72, 78],
    ("fixed-image-line", "zero-diag-generic"): [80, 72, 78],
}


def bound_of(bases):
    T = residual(*[annihilator(b) for b in bases])
    return vk.koszul_bound(T)


def mixed_table(fams):
    names = [n for n in fams if n != "generic"]
    ann = {n: annihilator(fams[n]) for n in fams}
    hits = {}
    dist = collections.Counter()
    for x, y in itertools.product(names, repeat=2):
        T = residual(ann["generic"], ann[x], ann[y])
        b, p2 = vk.koszul_bound(T)
        dist[b] += 1
        if b <= 8:
            hits[(x, y)] = p2
    return hits, dist


def fixed_line(v):
    mats = []
    for i in range(3):
        m = [[0] * 3 for _ in range(3)]
        m[i] = list(v)
        mats.append(m)
    return vk.B(mats)


def conjugated_strict_upper():
    g = [[1, 2, 0], [0, 1, 3], [1, 0, 1]]
    A = [[fractions.Fraction(x) for x in
          row + [1 if i == j else 0 for j in range(3)]]
         for i, row in enumerate(g)]
    for c in range(3):
        p = next(r for r in range(c, 3) if A[r][c])
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(3):
            if r != c and A[r][c]:
                A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c])]
    den = 1
    for row in A:
        for x in row[3:]:
            den = den * x.denominator // math.gcd(den,
                                                    x.denominator)
    ginv = [[int(x * den) for x in row[3:]] for row in A]

    def mm(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(3))
                 for j in range(3)] for i in range(3)]

    return vk.B([mm(mm(g, vk.E(i, j)), ginv)
                 for i, j in [(0, 1), (0, 2), (1, 2)]])


def main():
    fams = vk.families()
    hits, dist = mixed_table(fams)
    print("mixed table (generic,X,Y) bound distribution:",
          dict(sorted(dist.items())))
    for (x, y), p2 in sorted(hits.items()):
        print(f"  hit {x} | {y}  p2={p2}")
    assert hits == EXPECTED_HITS, hits
    assert dist == {8: 9, 9: 216}, dist

    # Second draw: new generic and new random-family
    # representatives must give the identical hit set and p2.
    hits2, dist2 = mixed_table(vk.families())
    print("second draw distribution:", dict(sorted(dist2.items())))
    assert hits2 == EXPECTED_HITS and dist2 == dist

    gen = fams["generic"]
    fix0 = fams["fixed-image-line"]
    skew = fams["skew"]
    su = fams["strict-upper"]
    # Chirality: cyclic rotations of (generic, fixed, skew)
    # give 8; reversals give 9 with a direction at 90.
    for trip in [(gen, fix0, skew), (fix0, skew, gen),
                 (skew, gen, fix0)]:
        b, _ = bound_of(trip)
        assert b == 8, (b, trip)
    for trip in [(gen, skew, fix0), (skew, fix0, gen),
                 (fix0, gen, skew)]:
        b, p2 = bound_of(trip)
        assert b == 9 and max(p2) == 90, (b, p2)
    print("chirality: cyclic (generic,fixed,skew) bound 8, "
          "reversals bound 9")

    # Alignment: generic image line still pairs with skew,
    # no longer with coordinate diag.
    b, p2 = bound_of((gen, fixed_line((1, 2, 3)), skew))
    assert (b, p2) == (8, [80, 72, 78]), (b, p2)
    b, p2 = bound_of((gen, fixed_line((1, 2, 3)), fams["diag"]))
    assert (b, p2) == (9, [90, 78, 78]), (b, p2)
    # Strict-upper at a generic flag: self-pair and fixed-line
    # pairs still 8; misaligned strict-upper pairs give 9.
    su_gen = conjugated_strict_upper()
    assert bound_of((gen, su_gen, su_gen)) == (8, [60, 71, 71])
    assert bound_of((gen, su_gen, fix0))[0] == 8
    assert bound_of((gen, fix0, su_gen))[0] == 8
    assert bound_of((gen, su, su_gen))[0] == 9
    strict_lower = vk.B([vk.E(1, 0), vk.E(2, 0), vk.E(2, 1)])
    assert bound_of((gen, su, strict_lower))[0] == 9
    print("alignment: generic-flag strict-upper self-pair 8, "
          "misaligned pair 9; generic image line + skew 8, "
          "+ coordinate diag 9")
    print("PASS")


if __name__ == "__main__":
    main()
