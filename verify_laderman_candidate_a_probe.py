"""Probe of the four undecided Laderman residuals from claim-094.

Three measurements, none of which decides rank 13 vs 14:
1. Exact mod-1009 ranks of the projected Koszul certificate matrix K
   (27x27, claim-094) for 60 seeded random projections P (entries in
   -3..3) per candidate and direction: never above 25, although a
   generic rank-13 tensor in 3x9x9 gives rank 26 and generic rank-14
   gives 27 (float controls below).  So this certificate family
   appears capped at 25 on these residuals; proving a structural
   kernel of dimension >= 2 for every P is open.
2. Unprojected Koszul flattenings Phi_p: A* x Lambda^p B ->
   Lambda^(p+1) B x C (float SVD ranks), p=1..7, all four candidates:
   identical ranks 81/315/663/840/663/315/81, per-term rank C(8,p),
   best bound 840/70 = 12 < 13.
3. Levenberg-Marquardt search for a 13-term decomposition of
   candidate A (10 random starts, 14 drop-one-term starts): best
   residual 1.0 (dropping an exterior term, the other 13 exact);
   random starts best about 1.386.  R=14 control from perturbed
   Laderman terms returns to about 1.6e-8.  Search observation only:
   failure to find 13 terms does not exclude them.
"""
import itertools
from collections import Counter
from math import comb

import numpy as np
from scipy.optimize import least_squares

src = open("verify_laderman_center_corners.py").read()
exec(src.split("N=[19")[0])  # defines T (23 Laderman terms) and tensor()

N = [19, 20, 21, 22, 23]
E = [1, 3, 6, 10, 11, 14]
CANDS = {"A": [2, 4, 5], "B": [7, 8, 9], "C": [12, 13, 15], "D": [16, 17, 18]}


def resid(ids):
    return tensor(T[np.array(ids) - 1]).reshape(9, 9, 9)


def rank_mod(A, p=1009):
    A = A.copy() % p
    n = 0
    for a in A.T:
        u = np.flatnonzero(a[n:])
        if not len(u):
            continue
        i = n + u[0]
        A[[n, i]] = A[[i, n]]
        A[n + 1:] = (A[n + 1:] - np.outer(a[n + 1:], A[n] * pow(int(a[n]), -1, p) % p)) % p
        n += 1
    return n


def kmat(S, P, j):
    a, b, c = (P @ np.moveaxis(S, j, 0).reshape(9, 81)).reshape(3, 9, 9)
    z = a * 0
    return np.block([[z, -c, b], [c, z, -a], [-b, a, z]])


rng = np.random.default_rng(20261225)
for name, J in CANDS.items():
    S = resid(N + E + J)
    for j in range(3):
        ranks = Counter(
            rank_mod(kmat(S, rng.integers(-3, 4, size=(3, 9)), j))
            for _ in range(60)
        )
        print(name, "dir", j, "random-P K rank dist", dict(sorted(ranks.items())))
        assert max(ranks) <= 25

# Generic controls (float): rank-13 -> K rank 26, rank-14 -> 27.
def krank_float(S3):
    X, Y, Z = S3
    z = np.zeros((9, 9))
    return np.linalg.matrix_rank(np.block([[z, -Z, Y], [Z, z, -X], [-Y, X, z]]))


for R, expect in ((13, 26), (14, 27)):
    got = [
        krank_float(np.einsum("ir,jr,kr->ijk", rng.normal(size=(3, R)),
                               rng.normal(size=(9, R)), rng.normal(size=(9, R))))
        for _ in range(5)
    ]
    print("generic rank", R, "K ranks", got)
    assert got == [expect] * 5


def koszul_rank(S, p):
    betas = list(itertools.combinations(range(9), p))
    gammas = list(itertools.combinations(range(9), p + 1))
    gidx = {g: i for i, g in enumerate(gammas)}
    M = np.zeros((len(gammas) * 9, 9 * len(betas)))
    Sf = S.astype(float)
    for bi, beta in enumerate(betas):
        for b in range(9):
            if b in beta:
                continue
            gamma = tuple(sorted(beta + (b,)))
            sign = (-1) ** sum(1 for x in beta if x < b)
            gi = gidx[gamma]
            for a in range(9):
                M[gi * 9:(gi + 1) * 9, a * len(betas) + bi] += sign * Sf[a, b, :]
    sv = np.linalg.svd(M, compute_uv=False)
    return int((sv > 1e-8).sum())


expect_ranks = [81, 315, 663, 840, 663, 315, 81]
for name, J in CANDS.items():
    S = resid(N + E + J)
    ranks = [koszul_rank(S, p) for p in range(1, 8)]
    bounds = [r / comb(8, p) for p, r in enumerate(ranks, start=1)]
    print(name, "Koszul ranks p=1..7", ranks, "best bound", max(bounds))
    assert ranks == expect_ranks and max(bounds) == 12.0

# LM search, candidate A.
ids = N + E + CANDS["A"]
S = resid(ids).astype(float)
terms = T[np.array(ids) - 1].astype(float)
A0 = terms[:, 0].reshape(14, 9).T
B0 = terms[:, 1].reshape(14, 9).T
C0 = terms[:, 2].reshape(14, 9).T


def run_lm(R, x0):
    def fun(x):
        A = x[:9 * R].reshape(9, R)
        B = x[9 * R:18 * R].reshape(9, R)
        C = x[18 * R:].reshape(9, R)
        return (np.einsum("ir,jr,kr->ijk", A, B, C) - S).ravel()

    sol = least_squares(fun, x0, method="lm", max_nfev=6000)
    return float(np.linalg.norm(sol.fun))


rng = np.random.default_rng(20261225)
x14 = np.concatenate([A0.ravel(), B0.ravel(), C0.ravel()])
control = run_lm(14, x14 + 0.05 * rng.standard_normal(len(x14)))
print("LM R=14 perturbed control residual", control)
assert control < 1e-6
random_errs = [run_lm(13, 0.7 * rng.standard_normal(27 * 13)) for _ in range(10)]
print("LM R=13 random residuals", [round(e, 6) for e in random_errs])
drop_errs = {}
for drop in range(14):
    keep = [i for i in range(14) if i != drop]
    x0 = np.concatenate([A0[:, keep].ravel(), B0[:, keep].ravel(), C0[:, keep].ravel()])
    drop_errs[ids[drop]] = run_lm(13, x0 + 0.02 * rng.standard_normal(len(x0)))
print("LM R=13 drop-term residuals", {k: round(v, 6) for k, v in drop_errs.items()})
assert min(drop_errs.values()) > 0.99
print("PASS")
