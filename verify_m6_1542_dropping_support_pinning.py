#!/usr/bin/env python3
"""Sanity checks for claim-196 (dropping pairs pin relation supports).

Hand proof is in docs/m6-1542-dropping-support-pinning.md. This script
only checks (a) the support combinatorics: for 2-subsets T, U of a
4-set, the type (|T\\U|, |U\\T|, |T cap U|) is determined by
|T cap U|, with values (2,2,0), (1,1,1), (0,0,2); and (b) that every
dropping-pair intersection type (same / intersect in 1 / complementary)
is realised by explicit abstract V, U over Q with rank 2 and exactly
two dropping terms on each side, so Corollary 2's cases are not
vacuous at the abstract level. It does not prove the Lemma.
"""
from itertools import combinations

S = (0, 1, 2, 3)
pairs = [set(p) for p in combinations(S, 2)]


def support_type(T, U):
    return (len(T - U), len(U - T), len(T & U))


# (a) combinatorics
expected = {0: (2, 2, 0), 1: (1, 1, 1), 2: (0, 0, 2)}
for T in pairs:
    for U in pairs:
        assert support_type(T, U) == expected[len(T & U)]
print("combinatorics: type determined by |T cap U| for all 36 pairs OK")

# remaining (5,5) types both have |T| = |U| = 2
assert all(len(T) == 2 for T in pairs)


# (b) explicit abstract V with a prescribed dropping pair, over Q.
# V_i is a 2x2 block; rows of V_S grouped by term. Dropping pair P:
# the two terms in P carry rank-1 blocks on distinct lines, the other
# two blocks are zero (claim-195 characterisation).
def make_V(P):
    lines = [(1, 0), (0, 1)]
    V = {}
    for idx, i in enumerate(sorted(P)):
        a, b = lines[idx]
        V[i] = [[a, b], [0, 0]]
    for i in S:
        V.setdefault(i, [[0, 0], [0, 0]])
    return V


def rank(rows):
    rows = [list(map(float, r)) for r in rows]
    r = 0
    for c in range(2):
        piv = next((k for k in range(r, len(rows)) if rows[k][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for k in range(len(rows)):
            if k != r and rows[k][c] != 0:
                f = rows[k][c] / rows[r][c]
                rows[k] = [x - f * y for x, y in zip(rows[k], rows[r])]
        r += 1
    return r


def dropping(V):
    out = set()
    for i in S:
        rows = [row for j in S if j != i for row in V[j]]
        if rank(rows) < 2:
            out.add(i)
    return out


for P in pairs:
    V = make_V(P)
    assert rank([row for j in S for row in V[j]]) == 2
    assert dropping(V) == P, (P, dropping(V))
print("abstract examples: every pair realised as dropping pair OK")

seen = set()
for PV in pairs:
    for PU in pairs:
        seen.add(len(PV & PU))
        # Corollary 2 reading: T = PV, U = PU gives the stated type
        assert support_type(PV, PU) == expected[len(PV & PU)]
assert seen == {0, 1, 2}
print("all three intersection types occur abstractly OK")
print("ALL PASS")
