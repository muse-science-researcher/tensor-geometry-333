"""Verify claim-148: in case A1 of the (15,5,1) y=1 branch, the three
k'=0 equations (**) of claim-147 have pairwise disjoint coordinate
support and rank exactly 3 whenever beta support touches >=2 groups.

Abstract rational linear algebra only; not a proof of the hand argument
and not a decomposition construction.
"""
import itertools
import random
from fractions import Fraction

GROUPS = [0, 0, 1, 1, 2]  # singular terms s=0..4, alpha groups 2+2+1


def rows(beta, beta6, alpha6_parallel):
    """Coefficient rows over the 13 coordinates.

    Coordinates: (s, g) for s in 0..4, g != GROUPS[s]; plus (5, g), g=0..2.
    phi_g(alpha_s) is modelled by a fixed nonzero value for s outside
    group g and 0 inside; only the zero pattern matters here, and the
    random check below uses explicit nonzero rationals instead.
    alpha6_parallel: None if alpha6 not parallel to any u_g (and nonzero),
    else the group index g with alpha6 || u_g; 'zero' if alpha6 == 0.
    """
    coords = [(s, g) for s in range(5) for g in range(3) if g != GROUPS[s]]
    coords += [(5, g) for g in range(3)]
    idx = {c: i for i, c in enumerate(coords)}
    mat = [[Fraction(0)] * len(coords) for _ in range(3)]
    for s in range(5):
        for g in range(3):
            if g != GROUPS[s]:
                mat[g][idx[(s, g)]] = beta[s]  # phi_g(alpha_s) != 0 absorbed
    for g in range(3):
        if alpha6_parallel is None or (isinstance(alpha6_parallel, int)
                                       and alpha6_parallel != g):
            mat[g][idx[(5, g)]] = beta6
    return mat, coords


def rank(mat):
    m = [row[:] for row in mat]
    r = 0
    for c in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


def main():
    # 1. Row supports are pairwise disjoint (structural, any coefficients).
    _, coords = rows([Fraction(1)] * 5, Fraction(1), None)
    assert len(coords) == 13
    supports = []
    for g in range(3):
        supports.append({c for c in coords if c[1] == g})
    assert not (supports[0] & supports[1])
    assert not (supports[0] & supports[2])
    assert not (supports[1] & supports[2])
    assert supports[0] | supports[1] | supports[2] == set(coords)

    # 2. Zero-row criterion over all beta supports and alpha6 cases.
    checked = 0
    for bits in itertools.product([0, 1], repeat=5):
        beta = [Fraction(b) for b in bits]
        touched = {GROUPS[s] for s in range(5) if bits[s]}
        for beta6 in (Fraction(0), Fraction(1)):
            for par in (None, 0, 1, 2, "zero"):
                mat, _ = rows(beta, beta6, par)
                for g in range(3):
                    zero_row = all(x == 0 for x in mat[g])
                    expect = (not any(GROUPS[s] != g and bits[s]
                                       for s in range(5))
                              and (beta6 == 0 or par == "zero" or par == g))
                    assert zero_row == expect, (bits, beta6, par, g)
                if len(touched) >= 2:
                    assert rank(mat) == 3, (bits, beta6, par)
                checked += 1
    assert checked == 32 * 2 * 5

    # 3. Random explicit nonzero phi values: rank 3 when >=2 groups touched.
    rng = random.Random(20261228)
    for _ in range(200):
        beta = [Fraction(rng.randint(-3, 3)) for _ in range(5)]
        touched = {GROUPS[s] for s in range(5) if beta[s] != 0}
        if len(touched) < 2:
            continue
        mat, coords = rows(beta, Fraction(rng.randint(-3, 3)),
                           rng.choice([None, 0, 1, 2, "zero"]))
        # rescale each singular coordinate by a random nonzero phi value
        for s in range(5):
            for g in range(3):
                if g != GROUPS[s]:
                    j = coords.index((s, g))
                    mat[g][j] *= Fraction(rng.randint(1, 5),
                                           rng.randint(1, 5))
        assert rank(mat) == 3
    print("PASS claim-148: disjoint row supports (13 coords), "
          "zero-row criterion on 320 cases, rank 3 when beta support "
          "touches >=2 groups (200 random trials)")


if __name__ == "__main__":
    main()
