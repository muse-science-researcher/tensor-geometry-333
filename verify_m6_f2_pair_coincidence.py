"""Exact controls for claim-127 (docs/m6-f2-pair-coincidence.md).

Question (8336 >>198): in the (5,5) branch of claim-125, must the
A-side same-right-kernel pair and the B-side same-left-kernel pair be
the same unordered pair of rank-2 terms?

Answer: no.  The local rational example of docs/m6-f2.md section 5
already has disjoint supports T={1,2} (A relation) and U={3,4}
(B relation) inside I={1,2,3,4}.  This script checks that example
exactly, enumerates the support patterns not excluded by the stated
constraints (|T|,|U|>=2, each support has an element outside the
other), and rechecks the >>198 arithmetic (226^3 and the opponent
rank-pair counts).  Local example only: no 21-term decomposition is
asserted.
"""
from itertools import combinations

import sympy as s

I3 = s.eye(3)


def E(i, j):
    return I3[:, i - 1] * I3[:, j - 1].T


D = I3 - E(1, 1)
G = E(2, 1) + E(3, 3)
alpha = s.Matrix([1, 1, 0, 0, 1, 1])   # A relation, docs/m6-f2.md (5,5)
beta = s.Matrix([0, 0, 1, 1, 1, 1])    # B relation
C = [D, G.T, D, G, I3, -I3]

assert [c.rank() for c in C] == [2, 2, 2, 2, 3, 3]
T = {i + 1 for i in range(4) if alpha[i] != 0}
U = {i + 1 for i in range(4) if beta[i] != 0}
assert T == {1, 2} and U == {3, 4} and not (T & U), (T, U)


def right_kernel(c):
    ns = c.nullspace()
    assert len(ns) == 1
    return ns[0]


def left_kernel(c):
    ns = c.T.nullspace()
    assert len(ns) == 1
    return ns[0]


def proportional(u, v):
    return s.Matrix.hstack(u, v).rank() == 1


# A-side pair T shares the right kernel, left kernels independent.
assert proportional(right_kernel(C[0]), right_kernel(C[1]))
assert not proportional(left_kernel(C[0]), left_kernel(C[1]))
# B-side pair U shares the image plane (left kernel), right kernels differ.
assert proportional(left_kernel(C[2]), left_kernel(C[3]))
assert not proportional(right_kernel(C[2]), right_kernel(C[3]))

# Support patterns in I={1,2,3,4} not excluded by |T|,|U|>=2 and
# each support having an element outside the other (claim-125 sec.4).
patterns = set()
for t_size in range(2, 5):
    for u_size in range(2, 5):
        for t in combinations(range(4), t_size):
            for u in combinations(range(4), u_size):
                ts, us = set(t), set(u)
                if ts - us and us - ts:
                    patterns.add((t_size, u_size, len(ts & us)))
assert patterns == {(2, 2, 0), (2, 2, 1), (2, 3, 1), (3, 2, 1), (3, 3, 2)}, patterns

# >>198 arithmetic: one residual type closing; opponent rank pairs.
assert 226 ** 3 == 11543176 and 227 ** 3 == 11697083


def pair_counts(n1, n2, n3):
    ranks = [1] * n1 + [2] * n2 + [3] * n3
    counts = {}
    for a, b in combinations(ranks, 2):
        counts[(a, b)] = counts.get((a, b), 0) + 1
    return counts


assert pair_counts(0, 0, 21) == {(3, 3): 210}
assert pair_counts(0, 1, 20) == {(2, 3): 20, (3, 3): 190}
assert pair_counts(1, 0, 20) == {(1, 3): 20, (3, 3): 190}

print("T =", sorted(T), "U =", sorted(U), "disjoint")
print("support patterns (|T|,|U|,|T cap U|):", sorted(patterns))
print("PASS")
