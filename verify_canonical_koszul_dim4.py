#!/usr/bin/env python3
"""Canonical (choice-free) Koszul flattening for dim-4 S (claim-024).

For dim S = 4 the quotient V = A/S is 5-dimensional.  With phi any
basis of the annihilator of S, the p=2 Koszul map
B* (x) Lambda^2 V -> Lambda^3 V (x) C is 90 -> 90 dimensional,
choice-free up to GL(V), and each rank-one term contributes rank at
most C(4,2) = 6.  Hence L(S) >= ceil(rank/6); rank >= 55 gives
L(S) >= 10 and rank >= 61 gives L(S) >= 11.  Ranks are mod 1000003
(lower-bounding characteristic-0 rank).

This script verifies the coordinate census (all C(9,4) = 126 sets),
characterises the minimum stratum, and samples seeded families.
Uniform L(S) >= 10 for arbitrary dim-4 S (equivalently here,
canonical rank >= 55) is CONJECTURED, not proved: G(4,9) has
continuous moduli and no finite representative list is claimed.
"""
import importlib.util, itertools, random
from collections import Counter
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "dim3", Path(__file__).with_name("verify_canonical_koszul_dim3.py"))
dim3 = importlib.util.module_from_spec(spec); spec.loader.exec_module(dim3)
canon, annihilator_basis = dim3.canon, dim3.annihilator_basis

def vec(c):
    x = [0] * 9; x[c] = 1; return x

def transpose(S):
    return [[S[k][j * 3 + i] for i in range(3) for j in range(3)]
            for k in range(len(S))]

def is_minimum_type(cells):
    rows = [sum(1 for c in cells if c // 3 == r) for r in range(3)]
    cols = [sum(1 for c in cells if c % 3 == r) for r in range(3)]
    full_line = 3 in rows or 3 in cols
    block2x2 = sorted(rows, reverse=True) == [2, 2, 0] and \
        sorted(cols, reverse=True) == [2, 2, 0]
    return full_line or block2x2

if __name__ == "__main__":
    dist, distT, low = Counter(), Counter(), []
    for cells in itertools.combinations(range(9), 4):
        S = [vec(c) for c in cells]
        rk, rkT = canon(S), canon(transpose(S))
        dist[rk] += 1; distT[max(rk, rkT)] += 1
        if rk == 57: low.append(cells)
        assert (rk == 57) == is_minimum_type(cells), (rk, cells)
    print("coordinate 126:", dict(sorted(dist.items())))
    print("coordinate 126 max(rank,rank^T):", dict(sorted(distT.items())))
    print("rank-57 sets:", len(low),
          "(18 full row + extra, 18 full column + extra, 9 2x2 blocks)")
    assert dict(dist) == {57: 45, 66: 45, 69: 36}
    assert dict(distT) == {57: 45, 66: 45, 69: 36}
    assert len(low) == 45
    # Hence every dim-4 coordinate set has L(S) >= ceil(57/6) = 10,
    # 81 of them >= 11.
    rng = random.Random(20261219)
    fams = [("random", None),
            ("upper-triangular", [1,1,1,0,1,1,0,0,1]),
            ("common kernel", [0,1,1,0,1,1,0,1,1]),
            ("two rows + 1", [1,1,1,1,1,1,1,0,0])]
    for name, mask in fams:
        vals = Counter()
        for _ in range(30):
            S = [[rng.randrange(-3, 4) if (mask is None or mask[i]) else 0
                  for i in range(9)] for _ in range(4)]
            if len(annihilator_basis(S)) != 5: continue
            vals[canon(S)] += 1
        print(name, dict(sorted(vals.items())))
        assert min(vals) >= 66
    mn, vals = 999, Counter()
    for _ in range(300):
        S = [[rng.choice([0, 0, 1, -1]) for _ in range(9)]
              for _ in range(4)]
        if len(annihilator_basis(S)) != 5: continue
        rk = canon(S); vals[rk] += 1; mn = min(mn, rk)
    print("sparse hunt min:", mn, dict(sorted(vals.items())))
    assert mn >= 72
    # Line stratum (2026-12-20): S containing a full row (resp. column),
    # S = line + span(X), X in the 2x3 (resp. 3x2) quotient lattice
    # {-1,0,1}^6 modulo sign (364 points).  Rank is 57 iff X has
    # matrix rank 1, else 60; both give L(S) >= 10.  Random rational
    # samples agree (rank-1 constructions 57, rank-2 samples 60).
    def mat_rank(rows):
        M = [[float(x) for x in r] for r in rows]; r = 0
        for c in range(len(M[0])):
            piv = next((i for i in range(r, len(M)) if M[i][c]), None)
            if piv is None: continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(len(M)):
                if i != r and M[i][c]:
                    f = M[i][c] / M[r][c]
                    M[i] = [a - f * b for a, b in zip(M[i], M[r])]
            r += 1
        return r
    for line_cells, rest in (([0, 1, 2], [3, 4, 5, 6, 7, 8]),
                             ([0, 3, 6], [1, 2, 4, 5, 7, 8])):
        dist = Counter()
        for coeffs in itertools.product([-1, 0, 1], repeat=6):
            if all(c == 0 for c in coeffs): continue
            if next(c for c in coeffs if c) == -1: continue
            X = [0] * 9
            for c, cell in zip(coeffs, rest): X[cell] = c
            rk = canon([vec(c) for c in line_cells] + [X])
            rX = mat_rank([coeffs[:3], coeffs[3:]]) if rest[0] == 3 \
                else mat_rank([[coeffs[0], coeffs[1]],
                               [coeffs[2], coeffs[3]],
                               [coeffs[4], coeffs[5]]])
            assert rk == (57 if rX == 1 else 60), (coeffs, rX, rk)
            dist[rk] += 1
        print("line+X lattice", line_cells, dict(sorted(dist.items())))
        assert dict(dist) == {57: 52, 60: 312}
    # 2x2-block deformation lattice: span(e00,e01,e10, e11+Y),
    # Y in {-1,0,1}^6 on the remaining cells (729 points).
    dist = Counter()
    for coeffs in itertools.product([-1, 0, 1], repeat=6):
        X = [0] * 9; X[4] = 1
        for c, cell in zip(coeffs, [2, 3, 5, 6, 7, 8]): X[cell] = c
        dist[canon([vec(0), vec(1), vec(3), X])] += 1
    print("block deformation lattice", dict(sorted(dist.items())))
    assert dict(dist) == {57: 3, 66: 48, 69: 192, 72: 486}
    print("PASS")
