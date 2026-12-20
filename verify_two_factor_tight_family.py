#!/usr/bin/env python3
"""Continuous Koszul-tight families for two-factor capacity (claim-030).

Thread post 59 observed that the dim-(3,3) minimizers of claim-029 are
not isolated: there is a non-coordinate continuous family on which the
Koszul value stays exactly 7.  Type A: a hyperplane J in the contracted
index space K^3, a line l1 in J, a 2-plane U in the first index space,
a line l2 in U, and m = J^perp (annihilator line); set

    S = U (x) l1 + l2 (x) J   (dim 3),     T = m (x) K^3   (dim 3).

Choosing P with (U, l2) -> (span(e0,e1), e0) and Q with
(m, l1, J) -> (e_t, span(a), span(a,b)) ({a,b,t} = {0,1,2}), the
matrix-multiplication symmetry A: X |-> P X Q^{-1}, B: Y |-> Q Y,
C: Z |-> P Z sends (S, T) to a coordinate minimizer pair of
claim-029 (T a full row, S an L-tromino).  The relation m = J^perp is
essential: it is preserved because S transforms by Q^{-T} on the
contracted index while T transforms by Q.  Hence the Koszul value is
exactly 7 on the whole family (strong-orientation ranks 33,69,69,33
over Q for the representative, claim-029), and by lower
semicontinuity every simultaneous torus degeneration of such a pair
lands on a coordinate minimizer.  Type B is the transpose.  The
parameter space (J, l1, U, l2) is a product of Grassmannians
(dimension 2+1+2+1 = 6), hence compact, so each family is a closed
6-dimensional orbit; the two types are disjoint (type A has
S subset U (x) J with dim U = 2, type B has S = K^3 (x) m', which
cannot fit).  Intrinsically, type A says: T = m (x) K^3 and S is a
hyperplane in U (x) J (J = m^perp) whose defining functional on
U (x) J ~= M_2 has rank 1.

Dim-(2,3) analogue: S = l2 (x) J (dim 2), T = m (x) K^3, m = J^perp
(4 parameters: J, l2), Koszul value exactly 8, mapping to the
claim-029 minimizers under the same symmetry.

This script checks the Koszul ranks for general (non-coordinate)
S, T over GF(1000003): coordinate representatives and random integer
symmetry images (seeded) for type A, type B, and the dim-(2,3)
family.  It does not prove that these families exhaust the
Koszul-tight locus; that classification, and whether the residual
rank itself (not just the Koszul value) equals 7 resp. 8 on the
family, remain open.  Does not exclude r = 22.
"""
import itertools
import random

P = 1000003


def mat_inv(A):
    n = len(A)
    M = [row[:] + [1 if i == j else 0 for j in range(n)]
         for i, row in enumerate(A)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] % P)
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], P - 2, P)
        M[c] = [x * inv % P for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[c])]
    return [row[n:] for row in M]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % P
             for j in range(len(B[0]))] for i in range(len(A))]


def rank_mod(rows, ncols):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [x * inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def quotient_proj(basis):
    """(9-d) x 9 projection over GF(P) with kernel = span(basis)."""
    d = len(basis)
    rows = [v[:] for v in basis]
    pivs = []
    r = 0
    for c in range(9):
        piv = next((i for i in range(r, d) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [x * inv % P for x in rows[r]]
        for i in range(d):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[r])]
        pivs.append(c)
        r += 1
    assert r == d
    free = [c for c in range(9) if c not in pivs]
    proj = []
    for fc in free:
        row = [0] * 9
        row[fc] = 1
        for j, pc in enumerate(pivs):
            row[pc] = (-rows[j][fc]) % P
        proj.append(row)
    for v in basis:
        assert all(sum(proj[i][k] * v[k] for k in range(9)) % P == 0
                   for i in range(len(proj)))
    return proj


def koszul_ranks(Sbasis, Tbasis):
    """Koszul ranks p=1..4, both orientations, of the residual tensor
    (pi_S x pi_T x id)<3,3,3> over GF(P), for general subspaces."""
    PA = quotient_proj(Sbasis)
    PB = quotient_proj(Tbasis)
    da, db = len(PA), len(PB)
    t = [[[0] * 9 for _ in range(db)] for _ in range(da)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for a in range(da):
                    if PA[a][i * 3 + j]:
                        for b in range(db):
                            t[a][b][i * 3 + k] = (
                                t[a][b][i * 3 + k]
                                + PA[a][i * 3 + j] * PB[b][j * 3 + k]) % P
    out = {}
    for side, (d1, d2) in (("A", (da, db)), ("B", (db, da))):
        ranks = []
        for p in range(1, 5):
            dom = {(x, sub): n for n, (x, sub) in enumerate(
                (x, sub) for x in range(d2)
                for sub in itertools.combinations(range(d1), p))}
            cod = {(sub, y): n for n, (sub, y) in enumerate(
                (sub, y) for sub in itertools.combinations(range(d1), p + 1)
                for y in range(9))}
            M = [[0] * len(dom) for _ in range(len(cod))]
            for a in range(da):
                for b in range(db):
                    for c in range(9):
                        v = t[a][b][c]
                        if not v:
                            continue
                        ai, bi = (a, b) if side == "A" else (b, a)
                        for sub in itertools.combinations(range(d1), p):
                            if ai in sub:
                                continue
                            Q = tuple(sorted(sub + (ai,)))
                            pos = sum(1 for x in sub if x < ai)
                            M[cod[(Q, c)]][dom[(bi, sub)]] = (
                                M[cod[(Q, c)]][dom[(bi, sub)]]
                                + ((-1) ** pos) * v) % P
            ranks.append(rank_mod(M, len(dom)))
        out[side] = ranks
    return out


def vec9(cells):
    v = [0] * 9
    for (i, j) in cells:
        v[i * 3 + j] = 1
    return v


def random_symmetry(rng):
    while True:
        Pm = [[rng.randrange(-3, 4) % P for _ in range(3)] for _ in range(3)]
        Qm = [[rng.randrange(-3, 4) % P for _ in range(3)] for _ in range(3)]
        try:
            return Pm, Qm, mat_inv(Pm), mat_inv(Qm)
        except StopIteration:
            continue


def apply_symmetry(Sbasis, Tbasis, Pm, Qm, Qinv):
    def trS(v):
        X = [[v[i * 3 + j] for j in range(3)] for i in range(3)]
        Y = mm(mm(Pm, X), Qinv)
        return [Y[i][j] for i in range(3) for j in range(3)]

    def trT(v):
        X = [[v[i * 3 + j] for j in range(3)] for i in range(3)]
        Y = mm(Qm, X)
        return [Y[i][j] for i in range(3) for j in range(3)]

    return [trS(v) for v in Sbasis], [trT(v) for v in Tbasis]


# Type A coordinate minimizer: T full row j=2, S L-tromino.
SA = [vec9([(0, 0)]), vec9([(1, 0)]), vec9([(0, 1)])]
TA = [vec9([(2, 0)]), vec9([(2, 1)]), vec9([(2, 2)])]
# Type B: S full column j=2, T L-tromino.
SB = [vec9([(0, 2)]), vec9([(1, 2)]), vec9([(2, 2)])]
TB = [vec9([(0, 0)]), vec9([(0, 1)]), vec9([(1, 0)])]
# Dim-(2,3): T full row j=2, S two cells of row 0 in columns 0,1.
S23 = [vec9([(0, 0)]), vec9([(0, 1)])]
T23 = TA

rng = random.Random(20261220)
cases = [
    ("type A dim(3,3)", SA, TA, {"A": [33, 69, 69, 33],
                                 "B": [18, 45, 54, 30]}),
    ("type B dim(3,3)", SB, TB, {"A": [18, 45, 54, 30],
                                 "B": [33, 69, 69, 33]}),
    ("dim(2,3) family", S23, T23, None),
]
for name, S, T, expected in cases:
    base = koszul_ranks(S, T)
    if expected is not None:
        assert base == expected, (name, base)
    for trial in range(5):
        Pm, Qm, _, Qinv = random_symmetry(rng)
        S2, T2 = apply_symmetry(S, T, Pm, Qm, Qinv)
        got = koszul_ranks(S2, T2)
        assert got == base, (name, trial, got, base)
    print(name, "coordinate + 5 random symmetry images, ranks", base)

print("PASS: Koszul ranks constant on the continuous tight families "
      "(value 7 dim(3,3), value 8 dim(2,3) by claim-029 rational ranks)")
