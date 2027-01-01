#!/usr/bin/env python3
"""claim-224 sanity checks (board >>364, re-verified and sharpened).

Both-zero pattern, (15,4,2) equality case, (5,5) branch, support
(2,2,0), both-sides branch-A z=2 overlap.  (J2) parametrises a
J-column by (a_j, b_j): B_j p = a_j B_2 z_0, B_j q = b_j B_1 z_0,
B_j z_0 = 0.  Claim: dim span{B_3,B_4,B_5,B_6} = 3 iff
det[[a_5,b_5],[a_6,b_6]] != 0, with NO assumption B_3 z_0 != 0
(that is one branch of the claim-199(B) dichotomy, not a premise).
Sufficiency uses W_3 != W_4 (claim-197): im B_j lies in the plane
L = span{B_1 z_0, B_2 z_0}; if B_3 were in span{B_5,B_6} then
W_3 = im(B_3|_P) subset L with dim W_3 = 2 gives W_3 = L, and
beta puts B_4 in span{B_5,B_6} too, giving W_4 = L, contradiction.

Checks: (1) F_3 enumeration of det != 0 (48 = |GL_2(3)|) and rank
types (1,1)/(1,2)/(2,2) counts 8/32/8; F_2 has no (2,2).
(2) Random rational data satisfying the premises (beta relation,
B_3,B_4 injective on a plane P with W_3 != W_4, B_5,B_6 of (a,b)
form): dim span{B_3..B_6} = 3 iff det != 0, including trials in
the B_3 z_0 = B_4 z_0 = 0 branch.
"""
import itertools
import random
from fractions import Fraction

def rank_frac(rows):
    M = [[Fraction(x) for x in r] for r in rows if any(r)]
    r = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

# (1) finite-field det / rank-type enumeration.
# rank B_j = #{nonzero among a_j, b_j} since B_1 z_0, B_2 z_0 are
# independent and (z_0, p, q) is a basis.
for q, want_total, want_types in ((3, 48, {(1, 1): 8, (1, 2): 32, (2, 2): 8}),
                                  (2, 6, {(1, 1): 2, (1, 2): 4})):
    types = {}
    total = 0
    for a5, b5, a6, b6 in itertools.product(range(q), repeat=4):
        if (a5 * b6 - b5 * a6) % q == 0:
            continue
        total += 1
        r5 = (a5 != 0) + (b5 != 0)
        r6 = (a6 != 0) + (b6 != 0)
        key = tuple(sorted((r5, r6)))
        types[key] = types.get(key, 0) + 1
    assert total == want_total and types == want_types, (q, total, types)
    print(f"F{q}: det!=0 count={total}, rank types={types}  OK")

# (2) random rational premises => (dim span = 3) iff det != 0.
# Coordinates: z_0 = e1, p = e2, q = e3, B_1 z_0 = f1, B_2 z_0 = f3,
# so B_j has columns [0, a_j f3, b_j f1].  Common U-plane
# P = span(e2, e3) in this abstract model; W_k = im(B_k|_P) is the
# span of columns 2,3 of B_k.  B_4 is defined from beta, then the
# trial is kept only if B_3, B_4 are injective on P and W_3 != W_4.
rng = random.Random(20270102)
flat = lambda B: [B[i][j] for i in range(3) for j in range(3)]
kept = kept_zero_branch = 0
for trial in range(4000):
    a5, b5, a6, b6 = (rng.randint(-2, 2) for _ in range(4))
    Bj = lambda a, b: [[0, 0, b], [0, 0, 0], [0, a, 0]]
    B5, B6 = Bj(a5, b5), Bj(a6, b6)
    B3 = [[rng.randint(-2, 2) for _ in range(3)] for _ in range(3)]
    if trial % 2 == 0:
        # force the B_3 z_0 = 0 branch (first column zero)
        for i in range(3):
            B3[i][0] = 0
    be3, be4, be5, be6 = (rng.choice([-2, -1, 1, 2]), rng.choice([-2, -1, 1, 2]),
                          rng.randint(-2, 2), rng.randint(-2, 2))
    B4 = [[Fraction(-(be3 * B3[i][j] + be5 * B5[i][j] + be6 * B6[i][j]), be4)
           for j in range(3)] for i in range(3)]
    # injectivity on P = span(e2,e3): columns 1,2 independent
    def W(B):
        return [[B[i][1], B[i][2]] for i in range(3)]
    if rank_frac([[W(B3)[i][j] for i in range(3)] for j in range(2)]) < 2:
        continue
    if rank_frac([[W(B4)[i][j] for i in range(3)] for j in range(2)]) < 2:
        continue
    # W_3 != W_4: combined columns span 3 dims
    cols = [[W(B)[i][j] for i in range(3)] for B in (B3, B4) for j in range(2)]
    if rank_frac(cols) < 3:
        continue
    kept += 1
    if all(B3[i][0] == 0 for i in range(3)):
        kept_zero_branch += 1
        assert all(B4[i][0] == 0 for i in range(3))  # beta at z_0
    det = a5 * b6 - b5 * a6
    dim = rank_frac([flat(B3), flat(B4), flat(B5), flat(B6)])
    assert (dim == 3) == (det != 0), (dim, det)
    assert dim <= 3
assert kept > 200 and kept_zero_branch > 50, (kept, kept_zero_branch)
print(f"random premises: {kept} kept ({kept_zero_branch} in B_3z_0=0 branch), "
      "dim span{B3..B6}=3 iff det!=0  OK")
print("ALL PASS")
