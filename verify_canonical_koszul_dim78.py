#!/usr/bin/env python3
"""Canonical Koszul flattening for dim-7 and dim-8 S (claim-026,
thread 8336 post 53, independently recomputed here).

Claim-025 closed the p=2 map at dim 6 (V = A/S 3-dimensional); dim 7
has V 2-dimensional and Lambda^3 V = 0.  But lower p still works.
Dim 7: the p=1 maps B* (x) V -> Lambda^2 V (x) C and (contracting C
instead) C* (x) V -> Lambda^2 V (x) B each have per-term contribution
at most C(1,1) = 1, so either rank lower-bounds L(S).  Dim 8: V is
1-dimensional and the p=0 flattenings B* -> V (x) C, C* -> V (x) B
likewise contribute at most 1 per term.  Ranks mod 1000003
(lower-bounding characteristic-0 rank).

Coordinate census: dim 7 (36 sets) B-side and C-side ranks are each
3x9/6x27 with max = 6 for every set (B-side 3 iff the two complement
cells share a row, C-side 3 iff they share a column; 18 sets have
both 6).  Dim 8 (9 sets) both ranks are 3.  By the torus degeneration
of claim-024/025 (distinct cell weights, pivot coordinate subspace,
rank >= k open, applied to whichever side attains the max at the
pivot set), every dim-7 S has L(S) >= 6 and every dim-8 S has
L(S) >= 3, i.e. m(S) <= r-6 / r-3.  Both are sharp at coordinate
examples (residual tensor is a sum of 6, resp. 3, rank-one terms).
Dimension-only capacity table: m(S) <= r-14/r-12/r-10/r-8/r-6/r-6/r-3
for dim S = 2/3/4/5/6/7/8.  Still does not exclude r = 22.  Hand
proof in docs/capacity-profile.md; not Lean-formalised.
"""
import importlib.util, itertools, random
from collections import Counter
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "dim3", Path(__file__).with_name("verify_canonical_koszul_dim3.py"))
dim3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(dim3)
P, rank_mod, annihilator_basis = dim3.P, dim3.rank_mod, dim3.annihilator_basis

def koszul_rank_p(phi, p, side):
    """Rank of B* (x) Lambda^p V -> Lambda^{p+1} V (x) C (side 'B'),
    or C* (x) Lambda^p V -> Lambda^{p+1} V (x) B (side 'C')."""
    V = len(phi)
    dom = [(beta, om) for beta in itertools.product(range(3), repeat=2)
           for om in itertools.combinations(range(V), p)]
    cod = [(tau, g) for tau in itertools.combinations(range(V), p + 1)
           for g in itertools.product(range(3), repeat=2)]
    cidx = {c: i for i, c in enumerate(cod)}
    M = [[0] * len(dom) for _ in cod]
    for di, ((x, y), om) in enumerate(dom):
        for f in range(V):
            if f in om:
                continue
            tau = tuple(sorted((f,) + om)); perm = [f] + list(om)
            inv = sum(1 for a in range(len(perm))
                      for b in range(a + 1, len(perm)) if perm[a] > perm[b])
            sign = -1 if inv % 2 else 1
            if side == "B":      # contract (q, s), output (s, row)
                q, s = x, y
                for row in range(3):
                    v = phi[f][row * 3 + q]
                    if v:
                        j = cidx[(tau, (s, row))]
                        M[j][di] = (M[j][di] + sign * v) % P
            else:                # contract (s, row), output (q, s)
                s, row = x, y
                for q in range(3):
                    v = phi[f][row * 3 + q]
                    if v:
                        j = cidx[(tau, (q, s))]
                        M[j][di] = (M[j][di] + sign * v) % P
    return rank_mod(M)

def vec(c):
    x = [0] * 9; x[c] = 1; return x

if __name__ == "__main__":
    # dim 7, p = 1
    dB, dC, dM, detail = Counter(), Counter(), Counter(), Counter()
    for cells in itertools.combinations(range(9), 7):
        phi = annihilator_basis([vec(c) for c in cells])
        rb, rc = koszul_rank_p(phi, 1, "B"), koszul_rank_p(phi, 1, "C")
        dB[rb] += 1; dC[rc] += 1; dM[max(rb, rc)] += 1
        comp = [c for c in range(9) if c not in cells]
        detail[(comp[0] // 3 == comp[1] // 3,
                comp[0] % 3 == comp[1] % 3, rb, rc)] += 1
    print("dim7 coordinate B:", dict(sorted(dB.items())),
          "C:", dict(sorted(dC.items())), "max:", dict(sorted(dM.items())))
    print("dim7 (same_row, same_col, rankB, rankC):", dict(sorted(detail.items())))
    assert dict(dB) == {3: 9, 6: 27} and dict(dC) == {3: 9, 6: 27}
    assert dict(dM) == {6: 36}
    assert detail == Counter({(True, False, 3, 6): 9,
                              (False, True, 6, 3): 9,
                              (False, False, 6, 6): 18})
    # dim 8, p = 0
    dB, dC = Counter(), Counter()
    for cells in itertools.combinations(range(9), 8):
        phi = annihilator_basis([vec(c) for c in cells])
        dB[koszul_rank_p(phi, 0, "B")] += 1
        dC[koszul_rank_p(phi, 0, "C")] += 1
    print("dim8 coordinate B:", dict(sorted(dB.items())),
          "C:", dict(sorted(dC.items())))
    assert dict(dB) == {3: 9} and dict(dC) == {3: 9}
    # seeded random sanity: generic max-rank is 9 in both dims
    rng = random.Random(20261220)
    for dim, p in ((7, 1), (8, 0)):
        vals = Counter()
        for _ in range(100):
            S = [[rng.randrange(-3, 4) for _ in range(9)] for _ in range(dim)]
            phi = annihilator_basis(S)
            if len(phi) != 9 - dim:
                continue
            vals[max(koszul_rank_p(phi, p, "B"),
                     koszul_rank_p(phi, p, "C"))] += 1
        print(f"dim{dim} random max-rank:", dict(sorted(vals.items())))
        assert min(vals) >= (6 if dim == 7 else 3)
    # Hence uniform L(S) >= 6 (dim 7), >= 3 (dim 8) by torus
    # degeneration to a pivot coordinate subspace (claim-024/025).
    print("PASS")
