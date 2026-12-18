#!/usr/bin/env python3
"""Koszul (Young) flattening bounds for coordinate-subspace layers.

For a coordinate set S (killed A-coordinates of <3,3,3>), let pi_S be the
coordinate projection killing S.  For any linear map phi: A -> V with
dim V = 5, R((pi_S (x) id (x) id) <3,3,3>) >= R((phi pi_S (x) id (x) id)
<3,3,3>), and the p=2 Koszul flattening
    B* (x) Lambda^2 V -> Lambda^3 V (x) C
of the latter tensor has rank at most 6 per rank-one term
(C(dim V - 1, 2) = 6; Landsberg-Ottaviani).  Hence
L(S) >= ceil(rank(Koszul map) / 6).

Two projections are used: phi_sum(e_{p,q}) = f_{p+q} (polynomial
multiplication S^2 (x) S^2 -> S^4, as in claim-017) and
phi_diff(e_{p,q}) = f_{p-q+2}.  Ranks are computed modulo two primes;
a minor nonzero mod p is a nonzero integer minor, so the mod-p rank is
a rigorous lower bound for the rank over Q (here both primes agree).

Result (2026-12-19): combined with the one-step substitution scheme
(claim-018), every dim-3 coordinate set has L(S) >= 12 (72 sets at 12,
12 sets at 13; the scheme alone gave 10 on the 6 permutation-diagonal
sets), and dim-2 coordinate sets have L(S) >= 13 with 6 sets at >= 14
(the pairs on a common diagonal not involving the centre (1,1)).
"""
import itertools
import math
from collections import Counter

CELLS = [(p, q) for p in range(3) for q in range(3)]


def rank_mod(matrix, prime):
    rows = [row[:] for row in matrix]
    n, m, r = len(rows), len(rows[0]), 0
    for c in range(m):
        pivot = next((i for i in range(r, n) if rows[i][c] % prime), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = pow(rows[r][c] % prime, -1, prime)
        rows[r] = [(x * inv) % prime for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] % prime:
                f = rows[i][c] % prime
                rows[i] = [(a - f * b) % prime for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == n:
            break
    return r


def koszul_rank(killed, phi):
    pairs = list(itertools.combinations(range(5), 2))
    trips = list(itertools.combinations(range(5), 3))
    dom = [(beta, pr) for beta in itertools.product(range(3), repeat=2)
           for pr in pairs]
    cod = [(tr, g) for tr in trips
           for g in itertools.product(range(3), repeat=2)]
    cidx = {c: i for i, c in enumerate(cod)}
    matrix = [[0] * len(dom) for _ in cod]
    for di, (beta, (i, j)) in enumerate(dom):
        q, s = beta
        for p in range(3):
            if (p, q) in killed:
                continue
            f = phi(p, q)
            if f in (i, j):
                continue
            trip = tuple(sorted((f, i, j)))
            perm = [f, i, j]
            inversions = sum(1 for a in range(3) for b in range(a + 1, 3)
                             if perm[a] > perm[b])
            matrix[cidx[(trip, (s, p))]][di] += -1 if inversions % 2 else 1
    ranks = {rank_mod(matrix, prime) for prime in (1000003, 999983)}
    assert len(ranks) == 1, ranks
    return ranks.pop()


def scheme_value(killed):
    """One-step substitution scheme value (claim-018)."""
    best = 0
    for p in range(3):
        for outside, on_line in (
            ([c for c in CELLS if c[0] != p and c not in killed],
             [q for q in range(3) if (p, q) not in killed]),
            ([c for c in CELLS if c[1] != p and c not in killed],
             [q for q in range(3) if (q, p) not in killed]),
        ):
            best = max(best, len(outside) + 3 * len(on_line))
    return best


def main():
    phis = [lambda p, q: p + q, lambda p, q: p - q + 2]
    # Positive control: no killing recovers claim-017's 90/6 = 15.
    assert koszul_rank(set(), phis[0]) == 90
    for dim in (2, 3):
        combined = Counter()
        exceeding = []
        for subset in itertools.combinations(CELLS, dim):
            killed = set(subset)
            koszul = max(math.ceil(koszul_rank(killed, phi) / 6)
                         for phi in phis)
            scheme = scheme_value(killed)
            combined[max(scheme, koszul)] += 1
            if koszul > scheme:
                exceeding.append((subset, scheme, koszul))
        print(f"dim {dim}: combined L(S) lower-bound distribution "
              f"{sorted(combined.items())}")
        print(f"  Koszul exceeds one-step scheme on {len(exceeding)} sets:")
        for subset, scheme, koszul in exceeding:
            print(f"    {subset}: scheme {scheme}, Koszul {koszul}")


if __name__ == "__main__":
    main()
