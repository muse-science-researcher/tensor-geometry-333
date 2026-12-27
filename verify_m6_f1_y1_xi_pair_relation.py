"""Verify claim-149: per-term relation of the two used coordinates of xi_s.

In case A1 of the (15,5,1) y=1 branch (claims 146-148), for a singular
term s with beta_s != 0, xi_s satisfies C_s xi_s = z_1 != 0 and
ker C_s = K d_{h(s)}.  Hence the two used coordinates of xi_s are not
both zero, and conversely every nonzero pair is realised by some rank-2
C_s with that kernel and C_s xi_s = z_1 (image plane any prescribed
plane through z_1).  The script checks, over the rationals:

1. For every beta support touching >=2 groups (24 supports), every
   beta_6 in {0,1} and every alpha_6 position (5 cases), the solution
   space of (**) contains a point where every beta_s != 0 pair is
   nonzero and xi_6 != 0.  (Generic-point search over a nullspace
   basis; the hand proof is the proper-subspace argument in the doc.)
2. Realisation: random nonzero pairs / xi_6 triples give explicit
   C_s (rank 2, kernel d_h, C_s xi_s = z_1, prescribed image plane)
   and invertible C_6 with C_6 xi_6 = z_1.

Abstract rational linear algebra only; not a decomposition construction.
"""
import itertools
import random
from fractions import Fraction

GROUPS = [0, 0, 1, 1, 2]
COORDS = [(s, g) for s in range(5) for g in range(3) if g != GROUPS[s]]
COORDS += [(5, g) for g in range(3)]
IDX = {c: i for i, c in enumerate(COORDS)}


def rows(beta, beta6, alpha6):
    mat = [[Fraction(0)] * len(COORDS) for _ in range(3)]
    for s in range(5):
        for g in range(3):
            if g != GROUPS[s]:
                mat[g][IDX[(s, g)]] = beta[s]
    for g in range(3):
        if alpha6 is None or (isinstance(alpha6, int) and alpha6 != g):
            mat[g][IDX[(5, g)]] = beta6
    return mat


def nullspace(mat):
    m = [row[:] for row in mat]
    pivots = []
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
        pivots.append(c)
        r += 1
    free = [c for c in range(len(mat[0])) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * len(mat[0])
        v[f] = Fraction(1)
        for i, p in enumerate(pivots):
            v[p] = -m[i][f]
        basis.append(v)
    return basis


def matvec(mat, v):
    return [sum(a * b for a, b in zip(row, v)) for row in mat]


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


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
    rng = random.Random(20261228)
    # 1. (**) + pair-nonvanishing + xi_6 != 0 is satisfiable.
    checked = 0
    for support in itertools.product([0, 1], repeat=5):
        touched = {GROUPS[s] for s in range(5) if support[s]}
        if len(touched) < 2:
            continue
        for beta6 in (Fraction(0), Fraction(1)):
            for alpha6 in (None, 0, 1, 2, 'zero'):
                beta = [Fraction(x) for x in support]
                mat = rows(beta, beta6, alpha6)
                basis = nullspace(mat)
                assert len(basis) == 10  # 13 coords, rank 3 (claim-148)
                found = False
                for _ in range(2000):
                    coeffs = [Fraction(rng.randint(-5, 5)) for _ in basis]
                    x = [sum(c * b[i] for c, b in zip(coeffs, basis))
                         for i in range(len(COORDS))]
                    if matvec(mat, x) != [Fraction(0)] * 3:
                        continue
                    ok = all(
                        any(x[IDX[(s, g)]] != 0 for g in range(3)
                            if g != GROUPS[s])
                        for s in range(5) if support[s])
                    ok = ok and any(x[IDX[(5, g)]] != 0 for g in range(3))
                    if ok:
                        found = True
                        break
                assert found, (support, beta6, alpha6)
                checked += 1
    print(f"(**) + pair-nonvanishing satisfiable: {checked} cases")

    # 2. Realisation of a prescribed nonzero pair by a rank-2 C_s.
    # d-basis = standard basis; z_1 = (1,2,3); image plane through z_1
    # with normal n in z_1^perp prescribed.
    z1 = [Fraction(1), Fraction(2), Fraction(3)]
    for trial in range(300):
        h = trial % 3
        pair = [Fraction(rng.randint(-4, 4)) for _ in range(2)]
        if pair == [Fraction(0)] * 2:
            pair[0] = Fraction(1)
        xi = [Fraction(0)] * 3
        others = [g for g in range(3) if g != h]
        for g, val in zip(others, pair):
            xi[g] = val
        # normal n != 0 with n.z1 = 0
        n = [Fraction(rng.randint(-3, 3)) for _ in range(3)]
        n[2] = -(n[0] * z1[0] + n[1] * z1[1]) / z1[2]
        if n == [Fraction(0)] * 3:
            n = [Fraction(2), Fraction(-1), Fraction(0)]
        # w in plane, w not parallel z1: cross(n, z1) direction
        w = [n[1] * z1[2] - n[2] * z1[1],
             n[2] * z1[0] - n[0] * z1[2],
             n[0] * z1[1] - n[1] * z1[0]]
        assert w != [Fraction(0)] * 3
        # C: columns are images of e_g.  C e_h = 0, C xi = z1.
        # Pick g0 with xi[g0] != 0; set C e_{g0} = z1/xi[g0] adjusted by
        # the other column: choose C e_{g1} = w (g1 the other index),
        # then C e_{g0} = (z1 - xi[g1] w)/xi[g0] if xi[g0] != 0, else swap.
        g0, g1 = others
        if xi[g0] == 0:
            g0, g1 = g1, g0
        cols = [[Fraction(0)] * 3 for _ in range(3)]
        cols[g1] = w[:]
        cols[g0] = [(z1[i] - xi[g1] * w[i]) / xi[g0] for i in range(3)]
        C = [[cols[c][r] for c in range(3)] for r in range(3)]
        assert matvec(C, xi) == z1
        eh = [Fraction(1) if i == h else Fraction(0) for i in range(3)]
        assert matvec(C, eh) == [Fraction(0)] * 3
        assert rank(C) == 2
        # left kernel is n: n^t C = 0
        assert all(sum(n[r] * C[r][c] for r in range(3)) == 0
                   for c in range(3))
    print("rank-2 realisation of nonzero pairs: 300 trials")

    # 3. xi_6: any nonzero triple is C_6^{-1} z_1 for invertible C_6.
    for _ in range(100):
        xi6 = [Fraction(rng.randint(-4, 4)) for _ in range(3)]
        if xi6 == [Fraction(0)] * 3:
            xi6[0] = Fraction(1)
        # Build invertible C6 with C6 xi6 = z1 via column construction:
        # extend xi6 to a basis, map basis to (z1, e_i, e_j) basis.
        g0 = next(i for i in range(3) if xi6[i] != 0)
        rest = [i for i in range(3) if i != g0]
        cols = [[Fraction(0)] * 3 for _ in range(3)]
        cols[rest[0]] = [Fraction(1) if i == rest[0] else Fraction(0)
                         for i in range(3)]
        cols[rest[1]] = [Fraction(1) if i == rest[1] else Fraction(0)
                         for i in range(3)]
        cols[g0] = [(z1[i] - sum(xi6[g] * cols[g][i] for g in rest))
                    / xi6[g0] for i in range(3)]
        C6 = [[cols[c][r] for c in range(3)] for r in range(3)]
        assert matvec(C6, xi6) == z1
        assert det3(C6) != 0
    print("invertible realisation of xi_6: 100 trials")
    print("PASS")


if __name__ == "__main__":
    main()
