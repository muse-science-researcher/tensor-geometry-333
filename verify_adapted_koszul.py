#!/usr/bin/env python3
"""S-adapted Koszul projections for residual tensors T_S.

For S subset A = Mat_3 (dim 2 or 3), choose phi: A -> V (dim V = 5)
vanishing on S, i.e. factoring through A/S.  Then (phi (x) id (x) id)
<3,3,3> is a restriction of the residual tensor T_S, so its rank is
<= R(T_S), and the p=2 Koszul flattening B* (x) Lambda^2 V ->
Lambda^3 V (x) C has rank at most C(4,2) = 6 per rank-one term.
Hence L(S) >= ceil(rank(Koszul map)/6).

Unlike claim-019 (two fixed projections phi_sum/phi_diff, coordinate
sets only), here phi is adapted to S: its rows are integer combinations
of an integer basis of the annihilator of S, so phi vanishes on S over
Q exactly.  The Koszul rank is computed modulo a prime; a minor nonzero
mod p is a nonzero integer minor, so mod-p rank lower-bounds Q rank.
Each line below is therefore a rigorous bound for that representative
S, and by GL3 x GL3 invariance (X -> PXQ lifts to the tensor) for its
whole orbit.  Deterministic seeded search over phi; the first phi
reaching the stated rank is used.

Results (2026-12-19): dim-2 representatives: line type (same row) rank
78 -> L>=13 by Koszul (15 by known <2,3,3> containment), secant
span(e00,e11) 84 -> 14, tangent type 87 -> 15 (ceil 87/6), skew and
diagonal-pencil types 90 -> 15.  Dim-3 representatives: full row 60
-> 10 by Koszul (15 known), 2x2-block type 72 -> 12, permutation
diagonal 81 -> 14, skew space 90 -> 15.

NOT proved here: that these representatives exhaust all GL3 x GL3
orbits of dim-2/dim-3 subspaces (matrix-pencil classification), i.e.
the uniform bounds dim2 L>=14 / dim3 L>=12 for arbitrary S remain
conjectured, pending that classification check or a direct kernel
argument.  Even if uniform, m(S) <= 8 (dim2) / 10 (dim3) at r=22 does
not exclude r=22 (separation, docs/capacity-profile.md).
"""
import itertools, math, random

P = 1000003
CELLS = [(p, q) for p in range(3) for q in range(3)]

def rank_mod(matrix):
    rows = [r[:] for r in matrix]; n, m, r = len(rows), len(rows[0]), 0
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

def koszul_rank(phi):
    pairs = list(itertools.combinations(range(5), 2))
    trips = list(itertools.combinations(range(5), 3))
    dom = [(beta, pr) for beta in itertools.product(range(3), repeat=2) for pr in pairs]
    cod = [(tr, g) for tr in trips for g in itertools.product(range(3), repeat=2)]
    cidx = {c: i for i, c in enumerate(cod)}
    M = [[0] * len(dom) for _ in cod]
    for di, ((q, s), (i, j)) in enumerate(dom):
        for p in range(3):
            for f in range(5):
                v = phi[f][p * 3 + q]
                if v == 0 or f in (i, j): continue
                trip = tuple(sorted((f, i, j))); perm = [f, i, j]
                inv = sum(1 for a in range(3) for b in range(a + 1, 3) if perm[a] > perm[b])
                M[cidx[(trip, (s, p))]][di] = (M[cidx[(trip, (s, p))]][di] + (-v if inv % 2 else v)) % P
    return rank_mod(M)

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

def vec(d):
    v = [0] * 9
    for (p, q), x in d.items(): v[p * 3 + q] = x % P
    return v

def adapted_rank(S, seed=20261219, trials=50):
    basis = annihilator_basis(S); rng = random.Random(seed); best = 0
    for _ in range(trials):
        phi = [[sum(rng.randrange(P) * basis[k][j] for k in range(len(basis))) % P
                for j in range(9)] for _ in range(5)]
        best = max(best, koszul_rank(phi))
    return best

def pencil(A, B):
    def flat(M):
        return {(i, j): M[i][j] for i in range(3) for j in range(3) if M[i][j]}
    return [vec(flat(A)), vec(flat(B))]

I3 = [[1,0,0],[0,1,0],[0,0,1]]
# All 14 Kronecker orbits of dim-2 S (claim-022), representatives as
# span(A,B) in block form (regular / L_eps / L_eps^T blocks), then the
# dim-3 representatives of claim-021.
CASES = [
    ("dim2 reg distinct eigenvalues", pencil(I3, [[0,0,0],[0,1,0],[0,0,2]]), 90),
    ("dim2 reg 2+1 diagonalisable", pencil(I3, [[0,0,0],[0,0,0],[0,0,1]]), 87),
    ("dim2 reg J2+1 distinct", pencil(I3, [[0,1,0],[0,0,0],[0,0,1]]), 90),
    ("dim2 reg triple J2+1", pencil(I3, [[0,1,0],[0,0,0],[0,0,0]]), 87),
    ("dim2 reg triple J3", pencil(I3, [[0,1,0],[0,0,1],[0,0,0]]), 90),
    ("dim2 k2 secant span(e11,e22)", pencil([[0,0,0],[0,1,0],[0,0,1]], [[0,0,0],[0,0,0],[0,0,1]]), 84),
    ("dim2 k2 Jordan (tangent/nilpotent orbit)", pencil([[0,0,0],[0,1,0],[0,0,1]], [[0,0,0],[0,0,1],[0,0,0]]), 87),
    ("dim2 (eps,eta)=(1,0) k1", pencil([[1,0,0],[0,0,0],[0,0,1]], [[0,1,0],[0,0,0],[0,0,0]]), 87),
    ("dim2 (eps,eta)=(0,1) k1", pencil([[0,1,0],[0,0,0],[0,0,1]], [[0,0,0],[0,1,0],[0,0,0]]), 87),
    ("dim2 (2,0)", pencil([[1,0,0],[0,1,0],[0,0,0]], [[0,1,0],[0,0,1],[0,0,0]]), 90),
    ("dim2 (0,2)", pencil([[0,1,0],[0,0,1],[0,0,0]], [[0,0,0],[0,1,0],[0,0,1]]), 90),
    ("dim2 (1,1) (skew orbit)", pencil([[1,0,0],[0,0,1],[0,0,0]], [[0,1,0],[0,0,0],[0,0,1]]), 90),
    ("dim2 line row span(e00,e01)", [vec({(0,0):1}), vec({(0,1):1})], 78),
    ("dim2 line column span(e00,e10)", [vec({(0,0):1}), vec({(1,0):1})], 78),
    ("dim3 full row", [vec({(0,0):1}), vec({(0,1):1}), vec({(0,2):1})], 60),
    ("dim3 2x2 block span(e00,e01,e10)", [vec({(0,0):1}), vec({(0,1):1}), vec({(1,0):1})], 72),
    ("dim3 permutation diagonal", [vec({(0,0):1}), vec({(1,1):1}), vec({(2,2):1})], 81),
    ("dim3 skew space", [vec({(0,1):1,(1,0):-1}), vec({(0,2):1,(2,0):-1}), vec({(1,2):1,(2,1):-1})], 90),
]

def main():
    # Positive control: S=0, phi_sum recovers claim-017 rank 90.
    phi = [[1 if f == p + q else 0 for p in range(3) for q in range(3)] for f in range(5)]
    assert koszul_rank(phi) == 90
    for name, S, expected in CASES:
        r = adapted_rank(S)
        print(f"{name}: adapted Koszul rank {r} -> L(S) >= {math.ceil(r/6)}")
        assert r == expected, (name, r, expected)

if __name__ == "__main__":
    main()
