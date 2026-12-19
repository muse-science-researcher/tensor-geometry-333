#!/usr/bin/env python3
"""Canonical (choice-free) Koszul flattening for dim-3 S (claim-023).

For dim S = 3 the quotient V = A/S is itself 6-dimensional, so no
projection phi: A -> V5 need be chosen: with phi any basis of the
annihilator of S (i.e. V = A/S), the p=2 Koszul map
B* (x) Lambda^2 V -> Lambda^3 V (x) C is 135 -> 180 dimensional,
choice-free up to GL(V), and each rank-one term contributes rank
at most C(5,2) = 10.  Hence L(S) >= ceil(rank/10), and rank >= 111
gives L(S) >= 12.  Ranks are mod 1000003 (lower-bounding Q rank).

Proposed split (thread 8336 post 37, independently recomputed here):
Segre line type S (full row/column, known-theorem L >= 15) is the
only low case; every other S should have canonical rank >= 114
(kernel dim <= 21).  This script verifies the coordinate census and
samples structured/random families; the uniform statement for
arbitrary S was conjectured when this script was written and is
proved in docs/capacity-profile.md (2026-12-19, degeneration +
det M_phi cubic; claim-023 PROVEN_INFORMAL).

Transpose: T_{S^T} is isomorphic to T_S (transpose on A), so
max(rank(S), rank(S^T)) is also a valid bound and symmetrises the
row/column asymmetry of the Koszul choice.
"""
import itertools, random
from collections import Counter

P = 1000003

def rank_mod(M):
    rows = [r[:] for r in M]; n, m, r = len(rows), len(rows[0]), 0
    for c in range(m):
        piv = next((i for i in range(r, n) if rows[i][c] % P), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c] % P, -1, P)
        rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] % P:
                f = rows[i][c] % P
                rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == n: break
    return r

def annihilator_basis(S):
    rows = [r[:] for r in S]; piv = []; r = 0
    for c in range(9):
        pv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if pv is None: continue
        rows[r], rows[pv] = rows[pv], rows[r]
        inv = pow(rows[r][c], -1, P); rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    basis = []
    for fc in range(9):
        if fc in piv: continue
        w = [0] * 9; w[fc] = 1
        for i, pc in enumerate(piv): w[pc] = (-rows[i][fc]) % P
        basis.append(w)
    return basis

def koszul_rank(phi):
    V = len(phi)
    pairs = list(itertools.combinations(range(V), 2))
    trips = list(itertools.combinations(range(V), 3))
    dom = [(beta, pr) for beta in itertools.product(range(3), repeat=2) for pr in pairs]
    cod = [(tr, g) for tr in trips for g in itertools.product(range(3), repeat=2)]
    cidx = {c: i for i, c in enumerate(cod)}
    M = [[0] * len(dom) for _ in cod]
    for di, ((q, s), (i, j)) in enumerate(dom):
        for p in range(3):
            for f in range(V):
                v = phi[f][p * 3 + q]
                if not v or f in (i, j): continue
                trip = tuple(sorted((f, i, j))); perm = [f, i, j]
                inv = sum(1 for a in range(3) for b in range(a + 1, 3) if perm[a] > perm[b])
                M[cidx[(trip, (s, p))]][di] = (M[cidx[(trip, (s, p))]][di] + (-v if inv % 2 else v)) % P
    return rank_mod(M)

def canon(S):
    return koszul_rank(annihilator_basis(S))

def transpose(S):
    return [[S[k][j * 3 + i] for i in range(3) for j in range(3)] for k in range(3)]

def vec(cells):
    v = [0] * 9
    for (p, q) in cells: v[p * 3 + q] = 1
    return v

if __name__ == "__main__":
    cells9 = [(p, q) for p in range(3) for q in range(3)]
    dist, distT, low = Counter(), Counter(), []
    for cells in itertools.combinations(cells9, 3):
        S = [vec([c]) for c in cells]
        rk, rkT = canon(S), canon(transpose(S))
        dist[rk] += 1; distT[max(rk, rkT)] += 1
        if rk <= 105: low.append((rk, cells))
    print("coordinate 84:", dict(sorted(dist.items())))
    print("coordinate 84 max(rank,rank^T):", dict(sorted(distT.items())))
    print("low (<=105):", low)
    assert dict(dist) == {90: 3, 105: 3, 114: 36, 117: 18, 120: 18, 126: 6}
    assert dict(distT) == {105: 6, 114: 36, 120: 36, 126: 6}
    # low cases are exactly the 6 full rows/columns (Segre line type)
    assert len(low) == 6
    rng = random.Random(20261219)
    def randS(mask=None):
        S = []
        for _ in range(3):
            v = [rng.randrange(-3, 4) for _ in range(9)]
            if mask: v = [x if m else 0 for x, m in zip(v, mask)]
            S.append(v)
        return S
    fams = [("random", None), ("upper-triangular", [1,1,1,0,1,1,0,0,1]),
            ("common kernel", [0,1,1,0,1,1,0,1,1]),
            ("common image", [0,0,0,1,1,1,1,1,1]),
            ("two rows", [1,1,1,1,1,1,0,0,0])]
    for name, mask in fams:
        vals = Counter(canon(randS(mask)) for _ in range(20))
        print(name, dict(sorted(vals.items())))
        assert min(vals) >= 114
    # sparse small-entry hunt for a non-line counterexample (rank <= 110)
    mn, vals = 999, Counter()
    for _ in range(200):
        S = [[rng.choice([0, 0, 1, -1]) for _ in range(9)] for _ in range(3)]
        if len(annihilator_basis(S)) != 6: continue
        rk = canon(S); vals[rk] += 1; mn = min(mn, rk)
    print("sparse hunt min:", mn, dict(sorted(vals.items())))
    assert mn >= 114
    # Fixed-pair strata (thread 8336 post 39, independently recomputed):
    # S = span(pair, X), X in {-1,0,1}^7 in quotient coordinates, sign
    # identified: (3^7-1)/2 = 1093 points per stratum.  Only the line
    # completion itself drops below 114.
    def lattice(pair, comp):
        dist = Counter()
        for coeffs in itertools.product([-1, 0, 1], repeat=7):
            if all(c == 0 for c in coeffs):
                continue
            if next(c for c in coeffs if c) < 0:
                continue
            X = [sum(coeffs[k] * comp[k][i] for k in range(7)) for i in range(9)]
            dist[canon(pair + [X])] += 1
        return dict(sorted(dist.items()))
    tang = [0] * 9; tang[1] = tang[3] = 1
    strata = [
        ("line pair", [vec([(0, 0)]), vec([(0, 1)])],
         [vec([c]) for c in [(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]],
         {105: 1, 114: 16, 120: 140, 123: 936}),
        ("secant pair", [vec([(0, 0)]), vec([(1, 1)])],
         [vec([c]) for c in [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)]],
         {114: 2, 117: 6, 120: 6, 126: 179, 129: 900}),
        ("tangent pair", [vec([(0, 0)]), tang],
         [vec([c]) for c in [(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2)]],
         {114: 1, 117: 3, 120: 3, 126: 160, 129: 926}),
    ]
    for name, pair, comp, expect in strata:
        dist = lattice(pair, comp)
        print(name, "lattice 1093:", dist)
        assert dist == expect
    # Generic point of each pair stratum (seeded, entries -5..5):
    # line pair 123, secant/tangent 129, vs 135 for general S above.
    for name, pair, comp, generic in [
            ("line pair", strata[0][1], strata[0][2], 123),
            ("secant pair", strata[1][1], strata[1][2], 129),
            ("tangent pair", strata[2][1], strata[2][2], 129)]:
        vals = Counter()
        for _ in range(300):
            coeffs = [rng.randrange(-5, 6) for _ in range(7)]
            if all(c == 0 for c in coeffs):
                continue
            X = [sum(coeffs[k] * comp[k][i] for k in range(7)) for i in range(9)]
            vals[canon(pair + [X])] += 1
        print(name, "random X:", dict(sorted(vals.items())))
        assert vals.most_common(1)[0][0] == generic and min(vals) >= 114
    # Line-pair rank-114 locus (2026-12-19): in the lattice, rank 114
    # holds iff X has zero third column and its lower 2x2 block
    # [[c1,c2],[c4,c5]] has rank <= 1 (16 points, no mismatches).
    # Seeded samples agree: X rank-1 supported in columns 0-1 gives
    # 114 (59/59), X general supported in columns 0-1 gives 123
    # (58/60, exceptions rank-1 lower block), X general gives 123.
    pair, comp = strata[0][1], strata[0][2]
    n114 = mism = 0
    for coeffs in itertools.product([-1, 0, 1], repeat=7):
        if all(c == 0 for c in coeffs):
            continue
        if next(c for c in coeffs if c) < 0:
            continue
        X = [sum(coeffs[k] * comp[k][i] for k in range(7)) for i in range(9)]
        rk = canon(pair + [X])
        cond = (coeffs[0] == 0 and coeffs[3] == 0 and coeffs[6] == 0
                and coeffs[1] * coeffs[5] == coeffs[2] * coeffs[4])
        n114 += rk == 114
        mism += (rk == 114) != cond
    print("line-pair 114 locus: n114", n114, "mismatches", mism)
    assert n114 == 16 and mism == 0
    vals = Counter()
    for _ in range(60):
        u = [rng.randrange(-5, 6) for _ in range(3)]
        w = [rng.randrange(-5, 6) for _ in range(2)]
        if not any(u) or not any(w):
            continue
        X = [0] * 9
        for i in range(3):
            for j in range(2):
                X[i * 3 + j] = u[i] * w[j]
        if not any(X[3:]):
            continue  # X in span(pair): dim S < 3, excluded
        vals[canon(pair + [X])] += 1
    print("X rank1 cols01:", dict(sorted(vals.items())))
    assert set(vals) == {114}
    # Rank-114 locus is one GL3xGL3 orbit (thread 8336 post 42,
    # independently recomputed and extended here): the L-tromino type
    # S = span(e00, e01, e10).  On the line-pair stratum the locus
    # above is the Segre quadric P1xP1 (third column zero, lower 2x2
    # determinant zero, in P6 quotient coordinates); modulo the pair
    # X is rank 1 with image in span(e1,e2) and functional supported
    # on columns 0-1, and row/column mixing sends it to e10 while
    # preserving span(e00,e01).  Hence every point of the quadric
    # (continuous parameters included) has rank exactly 114, since
    # the canonical rank is a GL invariant and the coordinate type
    # has rank 114.  The converse (rank 114 => on this orbit) is
    # checked on the coordinate census and the pair lattices, not
    # proved on all of G(3,9).
    def is_L(cells):
        return (len({p for p, q in cells}) == 2
                and len({q for p, q in cells}) == 2)
    mism = sum((canon([vec([c]) for c in cells]) == 114) != is_L(cells)
               for cells in itertools.combinations(cells9, 3))
    print("coordinate rank114 == L-tromino (36 sets): mismatches", mism)
    assert mism == 0
    L = [vec([(0, 0)]), vec([(0, 1)]), vec([(1, 0)])]
    assert canon(L) == 114
    # Seeded points on the quadric, with arbitrary first row added.
    vals = Counter()
    for _ in range(40):
        u = [0, rng.randrange(-5, 6), rng.randrange(-5, 6)]
        w = [rng.randrange(-5, 6), rng.randrange(-5, 6)]
        if not any(u[1:]) or not any(w):
            continue
        X = [0] * 9
        X[0], X[1] = rng.randrange(-5, 6), rng.randrange(-5, 6)
        for i in range(3):
            for j in range(2):
                X[i * 3 + j] += u[i] * w[j]
        vals[canon(pair + [X])] += 1
    print("quadric points (seeded):", dict(sorted(vals.items())))
    assert set(vals) == {114}
    # The secant/tangent lattice minima are the same orbit:
    # secant X = e10 or e01 gives span(e00,e11,e10) / its transpose
    # (row permutation of L); tangent X = e01 gives
    # span(e00, e01+e10, e01) = L itself.
    for name, pair2, comp2, expect_hits in [
            ("secant", strata[1][1], strata[1][2],
             {(1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0)}),
            ("tangent", strata[2][1], strata[2][2],
             {(1, 0, 0, 0, 0, 0, 0)})]:
        hits = set()
        for coeffs in itertools.product([-1, 0, 1], repeat=7):
            if not any(coeffs) or next(c for c in coeffs if c) < 0:
                continue
            X = [sum(coeffs[k] * comp2[k][i] for k in range(7))
                 for i in range(9)]
            if canon(pair2 + [X]) == 114:
                hits.add(coeffs)
        print(name, "lattice 114 hits:", sorted(hits))
        assert hits == expect_hits
    # Random GL3xGL3 images of L keep rank 114; generic small
    # perturbations jump to the general value 135 (seeded).
    def rand_gl():
        while True:
            M = [[rng.randrange(-3, 4) for _ in range(3)]
                 for _ in range(3)]
            det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                   - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                   + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
            if det % P:
                return M
    def apply_gl(S, A, B):
        out = []
        for v in S:
            X = [[v[i * 3 + j] for j in range(3)] for i in range(3)]
            Y = [[sum(A[i][k] * X[k][l] * B[j][l]
                      for k in range(3) for l in range(3))
                  for j in range(3)] for i in range(3)]
            out.append([Y[i][j] for i in range(3) for j in range(3)])
        return out
    vals = Counter(canon(apply_gl(L, rand_gl(), rand_gl()))
                   for _ in range(30))
    print("random GL images of L:", dict(sorted(vals.items())))
    assert set(vals) == {114}
    vals = Counter(canon([[1000 * x + rng.randrange(-3, 4) for x in v]
                          for v in L]) for _ in range(60))
    print("perturbed L:", dict(sorted(vals.items())))
    assert set(vals) == {135}
    # Line-pair and secant-pair strata are PROVED, not just sampled
    # (2026-12-19): the stabiliser of the pair in GL3xGL3 has finitely
    # many orbits on the P6 of third directions, so checking the
    # representatives below checks the whole stratum (canonical rank
    # is a GL invariant).  Classification (docs/capacity-profile.md):
    # line pair span(e00,e01): X = (a, B), a = x02, B = lower 2x3
    # block with columns B0,B1,B2; orbits by (B2 = 0?, rank B, and
    # a = 0? when B2 = 0): 7 orbits, ranks 105/114/120/123, the 105
    # being the line completion and 114 the L-tromino orbit.
    line_reps = [
        ([(0, 2)], 105),                    # B = 0: completion
        ([(1, 2)], 120),                   # B2 != 0, rank B = 1
        ([(2, 0), (1, 2)], 123),           # B2 != 0, rank B = 2
        ([(1, 0)], 114),                   # B2 = 0, rank 1, a = 0 (L)
        ([(0, 2), (1, 0)], 120),           # B2 = 0, rank 1, a != 0
        ([(1, 0), (2, 1)], 123),           # B2 = 0, rank 2, a = 0
        ([(0, 2), (1, 0), (2, 1)], 123),   # B2 = 0, rank 2, a != 0
    ]
    vals = Counter()
    for cells, expect in line_reps:
        rk = canon([vec([(0, 0)]), vec([(0, 1)]), vec(cells)])
        vals[rk] += 1
        assert rk == expect, (cells, rk, expect)
    print("line-pair orbit representatives (7):", dict(sorted(vals.items())))
    # Secant pair span(e00,e11): quotient coords x01,x02,x10,x12,
    # x20,x21,x22.  If x22 != 0, stabiliser shifts kill x02,x12,x20,
    # x21 and the reduced x01,x10 (invariants x01 - x02*x21/x22,
    # x10 - x12*x20/x22) are each 0 or 1: 4 orbits.  If x22 = 0, the
    # pattern of (x02,x12,x20,x21) is the invariant, x01 is killable
    # iff x02 or x21 is nonzero, x10 iff x12 or x20 is nonzero:
    # 24 further orbits.  All 28 representatives have rank >= 114,
    # minimum exactly at X = e01, e10 (the L-tromino orbit).
    secant_pair = [vec([(0, 0)]), vec([(1, 1)])]
    def xvec(d):
        v = [0] * 9
        for (i, j), val in d.items():
            v[i * 3 + j] = val
        return v
    reps = [{(2, 2): 1, (0, 1): p, (1, 0): q}
            for p in (0, 1) for q in (0, 1)]
    for x02, x12, x20, x21 in itertools.product((0, 1), repeat=4):
        for p in ([0] if (x02 or x21) else [0, 1]):
            for q in ([0] if (x12 or x20) else [0, 1]):
                d = {(0, 2): x02, (1, 2): x12, (2, 0): x20,
                     (2, 1): x21, (0, 1): p, (1, 0): q}
                if any(d.values()):
                    reps.append(d)
    vals = Counter(canon(secant_pair + [xvec(d)]) for d in reps)
    print(f"secant-pair orbit representatives ({len(reps)}):",
          dict(sorted(vals.items())))
    assert len(reps) == 28
    assert dict(vals) == {114: 2, 117: 2, 120: 2, 126: 10, 129: 12}
    # Tangent-pair stratum also has finitely many stabiliser orbits
    # (2026-12-19).  Pair span(e00, e01+e10); write X modulo the pair
    # as [[0,u,a],[0,c,d],[e,f,g]] with u = x01-x10.  The stabiliser
    # is Borel x Borel (upper-triangular A, B with alpha*q' = beta*q
    # for the tangent coefficient), acting by X -> A X B^T.  Case
    # split (docs/capacity-profile.md): g != 0 by Delta = cg-df and
    # I = gu+de-af; g = 0 by the zero pattern of (d, f), then of the
    # surviving invariant among (a, e, c) / u.  Sixteen orbits, ranks
    # >= 114, minimum only at X = e01 (the L-tromino orbit).
    tangent_pair = [vec([(0, 0)]), [0, 1, 0, 1, 0, 0, 0, 0, 0]]
    def xmat(u, a, c, d, e, f, g):
        return [0, u, a, 0, c, d, e, f, g]
    tangent_reps = [
        (0, 0, 1, 0, 0, 0, 1),   # g!=0, Delta!=0: 129
        (1, 0, 0, 0, 0, 0, 1),   # g!=0, Delta=0, I!=0: 129
        (0, 0, 0, 0, 0, 0, 1),   # g!=0, Delta=0, I=0: 126
        (0, 0, 0, 1, 0, 1, 0),   # g=0, d,f!=0: 129
        (0, 0, 0, 1, 0, 0, 0),   # g=0, d!=0, f=e=0: 126
        (0, 0, 0, 1, 1, 0, 0),   # g=0, d,e!=0, f=0: 129
        (0, 0, 0, 0, 0, 1, 0),   # g=0, f!=0, d=a=0: 126
        (0, 1, 0, 0, 0, 1, 0),   # g=0, f,a!=0, d=0: 129
    ] + [(0, a, c, 0, e, 0, 0) for a in (0, 1) for e in (0, 1)
         for c in (0, 1) if a or e or c] + [(1, 0, 0, 0, 0, 0, 0)]
    vals = Counter(canon(tangent_pair + [xmat(*coords)])
                   for coords in tangent_reps)
    print(f"tangent-pair orbit representatives ({len(tangent_reps)}):",
          dict(sorted(vals.items())))
    assert len(tangent_reps) == 16
    assert dict(vals) == {114: 1, 117: 1, 120: 1, 126: 8, 129: 5}
    # Seeded check of the classification: random X, classified by the
    # invariants above, must have the representative's rank.
    def tangent_class(u, a, c, d, e, f, g):
        if g:
            if c * g - d * f:
                return tangent_reps[0]
            return tangent_reps[1] if g * u + d * e - a * f \
                else tangent_reps[2]
        if d and f:
            return tangent_reps[3]
        if d:
            return tangent_reps[5] if e else tangent_reps[4]
        if f:
            return tangent_reps[7] if a else tangent_reps[6]
        if a or e or c:
            return (0, int(bool(a)), int(bool(c)), 0,
                    int(bool(e)), 0, 0)
        return tangent_reps[-1]
    rep_rank = {coords: canon(tangent_pair + [xmat(*coords)])
                for coords in tangent_reps}
    mism = 0
    for _ in range(200):
        coords = tuple(rng.choice([0, 0, 1, -1, 2]) for _ in range(7))
        if not any(coords):
            continue
        mism += canon(tangent_pair + [xmat(*coords)]) != \
            rep_rank[tangent_class(*coords)]
    print("tangent classification seeded check mismatches:", mism)
    assert mism == 0
    print("PASS: coordinate census + families + pair strata; line/secant/tangent strata proved by finite stabiliser orbits; uniform dim3 L>=12 remains CONJECTURED (pair-free S)")
