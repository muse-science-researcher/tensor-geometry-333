"""Claim-100: forbidden coordinates identified; rank-sum scope pinned.

Board follow-ups to claims 097/098/099 asked (1) whether the forbidden
coordinate sets of claim-097 are rectangles minus a corner and what the
two bits correspond to in the candidate term structure, whether the
pivot is a gauge artefact of the projection construction, and (2) the
exact scope of the claim-098 25-term bound: fixed side or per-term
varying side, and whether the rank-sum >= 27 holds on all three sides.

Answers verified here (exact integer / mod-1009 arithmetic):
(1) Every forbidden set is (R x C) minus one corner, |R|=|C|=2, pivot
    coordinate 0 for directions 0,1 and coordinate 3 for direction 2.
    More precisely each forbidden set equals the union of the supports
    of the candidate's three dedicated terms in one factor: factor 2
    for directions 0 and 1, factor 1 for direction 2.  That factor is
    the column axis of the slice matrices in the certificate
    construction (direction j projects axis j; the remaining axes in
    moveaxis order are (row, column): j=0 -> (1,2), j=1 -> (0,2),
    j=2 -> (0,1)).  So the pivot and the two bits are read off the
    dedicated terms' support rectangle in that factor, not chosen by
    the projection P: P is generic and the same forbidden set appears
    for every sampled P with kernel dimension exactly 2 (fresh sample
    below, 12 groups x 30 uniform mod-1009 projections).
    Why generic kernels vanish exactly on the dedicated support is
    NOT explained here; no rank consequence is claimed.
(2) Rank-sum >= 27 holds on each of the three sides (cyclic
    rearrangements all send M3 to I27; checked numerically).  The
    25-term bound is for identity term plus remaining terms rank <= 1
    in one FIXED factor.  Per-term varying side is not covered:
    counting alone does not exclude 22 terms there (explicit rank
    profile assignment satisfying all three side inequalities).
    Minimal excess-5 profiles for r=22 are exactly
    (n1,n2,n3) = (17,5,0), (18,3,1), (19,1,2) per side.
    Tetrahedron dihedral angle arccos(1/3); five around an edge leave
    a 7.356-degree deficit in flat space (claim-099 follow-up).
"""
import itertools
import math

import numpy as np

src = open("verify_laderman_center_corners.py").read()
exec(src.split("N=[19")[0])  # defines T (23 Laderman terms) and tensor()

N = [19, 20, 21, 22, 23]
E = [1, 3, 6, 10, 11, 14]
CANDS = {"A": [2, 4, 5], "B": [7, 8, 9], "C": [12, 13, 15], "D": [16, 17, 18]}
FORBIDDEN = {
    ("A", 0): [1, 3, 4], ("A", 1): [1, 3, 4], ("A", 2): [0, 1, 4],
    ("B", 0): [2, 6, 8], ("B", 1): [2, 6, 8], ("B", 2): [0, 2, 5],
    ("C", 0): [2, 3, 5], ("C", 1): [2, 3, 5], ("C", 2): [4, 6, 7],
    ("D", 0): [1, 6, 7], ("D", 1): [1, 6, 7], ("D", 2): [5, 6, 8],
}
# Column axis of the slice matrices for each projected direction.
COL_AXIS = {0: 2, 1: 2, 2: 1}


def support(term, factor):
    return set(np.flatnonzero(T[term - 1, factor].reshape(9)).tolist())


# (1a) Rectangle-minus-corner form and pivot.
for (name, j), forb in sorted(FORBIDDEN.items()):
    pts = {(c // 3, c % 3) for c in forb}
    rows = sorted({r for r, _ in pts})
    cols = sorted({c for _, c in pts})
    assert len(rows) == len(cols) == 2, (name, j, rows, cols)
    rect = {(r, c) for r in rows for c in cols}
    missing = rect - pts
    assert len(missing) == 1, (name, j, missing)
    (pr, pc), = missing
    pivot = 3 * pr + pc
    assert pivot == (0 if j in (0, 1) else 3), (name, j, pivot)
    print(f"{name} dir{j}: forbidden {forb} = rows{rows} x cols{cols} "
          f"minus pivot {pivot}")

# (1b) Forbidden set = union of dedicated-term supports in column factor.
for name, J in CANDS.items():
    for j in range(3):
        union = set().union(*[support(t, COL_AXIS[j]) for t in J])
        assert union == set(FORBIDDEN[name, j]), (name, j, union)
    # Each dedicated term's support in every factor lies in the union.
    for f in range(3):
        union = set().union(*[support(t, f) for t in J])
        assert len(union) == 3, (name, f, union)
print("forbidden = dedicated support union in column factor: all 12 groups")


# (1c) Fresh sample: dim-2 kernels vanish on the forbidden coordinates.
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


rng = np.random.default_rng(20261225)
checked = 0
for name, J in CANDS.items():
    S = resid(N + E + J)
    for j in range(3):
        forb = FORBIDDEN[name, j]
        for _ in range(30):
            kb = kernel_basis(kmat(S, rng.integers(0, 1009, size=(3, 9)), j))
            if len(kb) != 2:
                continue
            checked += 1
            for v in kb:
                for block in range(3):
                    assert all(v[9 * block + c] == 0 for c in forb), \
                        (name, j, block)
print(f"fresh sample: {checked} dim-2 kernels vanish on forbidden coords")
assert checked >= 300

# (2a) Rank-sum rearrangement on all three sides.
I = np.eye(3, dtype=int)
M = np.einsum('jk,lm,ni->ijklmn', I, I, I)   # M3
U = np.einsum('ij,kl,mn->ijklmn', I, I, I)   # identity term I^3


def F(Tt):
    return Tt.transpose(5, 2, 3, 0, 1, 4).reshape(27, 27)


assert np.array_equal(F(M), np.eye(27, dtype=int))
Q = F(U)
assert np.array_equal(Q @ Q, Q) and np.trace(Q) == 3
# Cyclic permutations of the three factors give the other two sides.
for perm in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
    axes = []
    for f in perm:
        axes += [2 * f, 2 * f + 1]
    Mp = np.transpose(M, axes)
    assert np.array_equal(F(Mp), np.eye(27, dtype=int)), perm
print("rank-sum rearrangement: M3 -> I27 on all three cyclic sides")

# (2b) Minimal excess profiles and fixed-side bound arithmetic.
profiles = [(n1, n2, n3)
            for n1 in range(23) for n2 in range(23) for n3 in range(23)
            if n1 + n2 + n3 == 22 and n2 + 2 * n3 == 5]
assert profiles == [(17, 5, 0), (18, 3, 1), (19, 1, 2)], profiles
for r, excess in [(22, 5), (23, 4), (21, 6)]:
    assert 27 - r == excess
assert 3 + (25 - 1) == 27 and 3 + (24 - 1) < 27  # fixed side: r >= 25
# Per-term varying side: counting does not exclude r=22.  Identity term
# (rank 3 each side) + 21 terms, each rank 1 in one rotating side and
# rank 3 in the other two: every side sum is 3 + 7*1 + 14*3 = 52 >= 27.
side_sums = [3 + 7 * 1 + 14 * 3] * 3
assert all(s >= 27 for s in side_sums)
print("profiles (17,5,0)/(18,3,1)/(19,1,2); fixed-side r>=25; "
      "varying-side counting allows 22 (profile assignment only)")

# (2c) Tetrahedron dihedral angle (claim-099 follow-up).
ang = math.degrees(math.acos(1 / 3))
assert abs(ang - 70.528779) < 1e-5
assert abs(360 - 5 * ang - 7.356104) < 1e-5
print(f"dihedral arccos(1/3) = {ang:.3f} deg; 5 around edge deficit "
      f"{360 - 5 * ang:.3f} deg in flat space")
print("PASS")
