"""Span of the generic certificate kernels (claim-096 follow-up).

Board check of claim-096 asked (1) whether the 118/720 samples with
kernel dimension >= 3 are an artefact of the small-integer sample
design, and how they split over the 12 candidate/direction groups,
and (2) whether the generic (dimension exactly 2) kernels, which
share no common vector (claim-096), nevertheless all lie in a fixed
proper subspace W of the 27-dimensional kernel space, measured by
the cumulative span as samples accumulate, plus pairwise kernel
intersections.

Answers, exact mod 1009:
(1) The claim-095/096 design draws P entries uniformly from -3..3.
    Per group, kernel dim >= 3 counts (of 60) are
    A:16/13/12, B:9/4/6, C:13/11/9, D:12/4/9 (total 118), so no
    single group dominates.  With P entries uniform mod 1009
    (same seed and counts), kernel dim is exactly 2 in 717/720
    and 3 in 3/720, never more: the 16.4% rate is the small-integer
    design hitting the exceptional locus often, not the generic
    frequency (~0.4%, consistent with a low-degree condition).
(2) The dimension-2 kernels do lie in a fixed proper subspace:
    in every group each new kernel adds exactly 2 to the cumulative
    span (2,4,...,18), reaching 18 at the 9th such sample and
    never growing beyond, and every pair of dimension-2 kernels
    intersects in dimension 0.  The span W is a coordinate subspace:
    its annihilator is spanned by 9 coordinate functionals, the
    same 3 of the 9 coordinates in each of the three 9-blocks
    (forbidden coordinate sets per candidate/direction printed
    below; directions 0 and 1 share a set, direction 2 differs).
    Kernels of dimension >= 3 at special projections escape W
    (span over all sampled kernels reaches 22..27 per group).
Measurement only: no rank-13 exclusion is claimed, and why the
generic kernel sits in this coordinate W is not explained here.
"""
from collections import Counter
import itertools

import numpy as np

src = open("verify_laderman_center_corners.py").read()
exec(src.split("N=[19")[0])  # defines T (23 Laderman terms) and tensor()

N = [19, 20, 21, 22, 23]
E = [1, 3, 6, 10, 11, 14]
CANDS = {"A": [2, 4, 5], "B": [7, 8, 9], "C": [12, 13, 15], "D": [16, 17, 18]}
EXPECT_GE3 = {"A": [16, 13, 12], "B": [9, 4, 6],
              "C": [13, 11, 9], "D": [12, 4, 9]}
EXPECT_FORBIDDEN = {
    ("A", 0): [1, 3, 4], ("A", 1): [1, 3, 4], ("A", 2): [0, 1, 4],
    ("B", 0): [2, 6, 8], ("B", 1): [2, 6, 8], ("B", 2): [0, 2, 5],
    ("C", 0): [2, 3, 5], ("C", 1): [2, 3, 5], ("C", 2): [4, 6, 7],
    ("D", 0): [1, 6, 7], ("D", 1): [1, 6, 7], ("D", 2): [5, 6, 8],
}


def resid(ids):
    return tensor(T[np.array(ids) - 1]).reshape(9, 9, 9)


def rref(A, p=1009):
    A = A.copy() % p
    piv, r = [], 0
    for c in range(A.shape[1]):
        u = np.flatnonzero(A[r:, c])
        if not len(u):
            continue
        i = r + u[0]
        A[[r, i]] = A[[i, r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        for k in range(A.shape[0]):
            if k != r and A[k, c]:
                A[k] = (A[k] - A[k, c] * A[r]) % p
        piv.append(c)
        r += 1
        if r == A.shape[0]:
            break
    return A, piv


def rank_mod(A):
    return len(rref(np.atleast_2d(A))[1])


def kernel_basis(A, p=1009):
    R, piv = rref(A, p)
    out = []
    for f in [c for c in range(A.shape[1]) if c not in piv]:
        v = np.zeros(A.shape[1], dtype=int)
        v[f] = 1
        for i, c in enumerate(piv):
            v[c] = (-R[i, f]) % p
        out.append(v)
    return out


def kmat(S, P, j):
    a, b, c = (P @ np.moveaxis(S, j, 0).reshape(9, 81)).reshape(3, 9, 9)
    z = a * 0
    return np.block([[z, -c, b], [c, z, -a], [-b, a, z]])


# (1a) Small-integer design of claim-095/096, per-group split, and
# (2) span/intersection structure of the dimension-2 kernels.
rng = np.random.default_rng(20261225)
total = Counter()
for name, J in CANDS.items():
    S = resid(N + E + J)
    for j in range(3):
        kdims, bases2, allk = [], [], []
        for _ in range(60):
            kb = kernel_basis(kmat(S, rng.integers(-3, 4, size=(3, 9)), j))
            kdims.append(len(kb))
            allk += kb
            if len(kb) == 2:
                bases2.append(kb)
        total.update(kdims)
        ge3 = sum(1 for x in kdims if x >= 3)
        assert ge3 == EXPECT_GE3[name][j], (name, j, ge3)
        # Cumulative span of dimension-2 kernels: +2 each, cap 18.
        cum, curve = [], []
        for kb in bases2:
            cum += kb
            curve.append(rank_mod(np.array(cum)))
        assert curve == [min(2 * (i + 1), 18) for i in range(len(curve))], \
            (name, j, curve)
        # Pairwise intersections all zero.
        for kb1, kb2 in itertools.combinations(bases2, 2):
            assert rank_mod(np.array(kb1 + kb2)) == 4
        # Annihilator of the span: 9 coordinate functionals, same
        # 3 coordinates in each 9-block.
        ann = kernel_basis(np.array(cum))
        assert len(ann) == 9
        pos = sorted(int(np.flatnonzero(v)[0]) for v in ann)
        assert all(len(np.flatnonzero(v)) == 1 for v in ann)
        forbidden = sorted({p % 9 for p in pos})
        assert pos == sorted(b * 9 + c for b in range(3)
                              for c in EXPECT_FORBIDDEN[(name, j)])
        print(name, "dir", j, "kernel dim dist",
              dict(sorted(Counter(kdims).items())),
              "ge3", ge3, "span cap 18 at sample 9,",
              "forbidden coords", forbidden,
              "span over all kernels", rank_mod(np.array(allk)))
assert dict(sorted(total.items())) == {2: 602, 3: 93, 4: 14, 5: 10, 6: 1}
print("small-integer total", dict(sorted(total.items())))

# (1b) Uniform mod-1009 entries, same seed and counts.
rng = np.random.default_rng(20261225)
total_u = Counter()
for name, J in CANDS.items():
    S = resid(N + E + J)
    for j in range(3):
        kdims = [27 - rank_mod(kmat(S, rng.integers(0, 1009, size=(3, 9)), j))
                 for _ in range(60)]
        total_u.update(kdims)
        print("uniform", name, "dir", j,
              dict(sorted(Counter(kdims).items())))
assert dict(sorted(total_u.items())) == {2: 717, 3: 3}
print("uniform total", dict(sorted(total_u.items())))
print("PASS")
