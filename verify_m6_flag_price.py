#!/usr/bin/env python3
"""Verify the flag/price annihilator bound for r=21, m=6 types.

Checks, all exact over Q:
1. The abstract block inequality rank M >= rank B + rank C - rank A
   on random rational block matrices (the linear-algebra core).
2. On the Laderman 23-term decomposition: HJ = I_27 for the
   matricisation of docs/flag6-obstruction.md, Delta = I - JH has
   rank delta = sum c_s - 27, and for every split of the terms into
   S (rank-2 C terms) and J (invertible C terms), and several other
   splits, delta + e >= (w_J - dL) + (w_J - dR), where
   e = rank Delta_SS, dL = dim ker Delta_SJ, dR = dim ker Delta_JS^T.
3. The arithmetic for the r=21, m=6 remaining types:
   (15,5,1): delta=1, S = five rank-2 terms, J = invertible term,
              w_J=3, e<=1  =>  dL + dR >= 4.
   (15,4,2): delta=2, S = four rank-2 terms, J = two invertible
              terms, w_J=6, e<=2  =>  dL + dR >= 8.
   and the list of possible (dL, dR) pairs.
"""
import itertools
import json
import os
import random

import sympy as sp

random.seed(20261230)

# 1. Abstract block inequality -------------------------------------------
for trial in range(200):
    n1, n2, m1, m2 = (random.randint(1, 4) for _ in range(4))
    A = sp.Matrix([[random.randint(-3, 3) for _ in range(m1)] for _ in range(n1)])
    B = sp.Matrix([[random.randint(-3, 3) for _ in range(m2)] for _ in range(n1)])
    C = sp.Matrix([[random.randint(-3, 3) for _ in range(m1)] for _ in range(n2)])
    D = sp.Matrix([[random.randint(-3, 3) for _ in range(m2)] for _ in range(n2)])
    M = sp.BlockMatrix([[A, B], [C, D]]).as_explicit()
    assert M.rank() >= B.rank() + C.rank() - A.rank(), trial
print("abstract block inequality PASS (200 random rational cases)")

# 2. Laderman matricisation ----------------------------------------------
here = os.path.dirname(os.path.abspath(__file__))
data = json.load(open(os.path.join(here, "laderman_coefficients.json")))
terms = []
for t in data["terms"]:
    A = sp.Matrix(t["U"])          # A_s
    B = sp.Matrix(t["V"])          # B_s
    C = sp.Matrix(t["W"]).T        # C_s = W_s^T in the A,B,C convention
    terms.append((A, B, C))

def factor(C):
    """C = L R with L 3xc, R cx3, c = rank C, over Q."""
    cols = C.columnspace()
    L = sp.Matrix.hstack(*cols) if cols else sp.zeros(3, 0)
    if not cols:
        return L, sp.zeros(0, 3)
    R = L.gauss_jordan_solve(C)[0]
    assert L * R == C
    return L, R

fac = [factor(C) for _, _, C in terms]
widths = [L.shape[1] for L, _ in fac]
total = sum(widths)
delta = total - 27
print("Laderman C-rank type:", {c: widths.count(c) for c in sorted(set(widths))},
      "sum c =", total, "delta =", delta)

# H: 27 x total, columns vec(A_s) (x) L_s ; J: total x 27,
# row block s: (T (x) l) |-> R_s T B_s l.
H = sp.zeros(27, total)
J = sp.zeros(total, 27)
off = 0
for s, ((A, B, C), (L, R)) in enumerate(zip(terms, fac)):
    c = widths[s]
    for a in range(c):
        for i in range(3):
            for j in range(3):
                for z in range(3):
                    H[(i * 3 + j) * 3 + z, off + a] = A[i, j] * L[z, a]
    for a in range(c):
        for x in range(3):
            for y in range(3):
                for z in range(3):
                    J[off + a, (x * 3 + y) * 3 + z] = R[a, x] * B[y, z]
    off += c
assert H * J == sp.eye(27), "HJ != I_27"
Delta = sp.eye(total) - J * H
assert Delta.rank() == delta
assert Delta * Delta == Delta
print("HJ = I_27, rank Delta = delta, Delta idempotent PASS")

offsets = list(itertools.accumulate([0] + widths))
def block(rows, cols):
    ri = [k for s in rows for k in range(offsets[s], offsets[s + 1])]
    ci = [k for s in cols for k in range(offsets[s], offsets[s + 1])]
    return Delta.extract(ri, ci)

def check_split(S, Jset, label):
    rest = [s for s in range(len(terms)) if s not in S and s not in Jset]
    e = block(S, S).rank()
    wJ = sum(widths[s] for s in Jset)
    dL = wJ - block(S, Jset).rank()
    dR = wJ - block(Jset, S).rank()
    assert delta + e >= (wJ - dL) + (wJ - dR), (label, delta, e, wJ, dL, dR)
    print(f"  {label}: |S|={len(S)} |J|={len(Jset)} wJ={wJ} e={e} "
          f"dL={dL} dR={dR} delta+e={delta+e} price={(wJ-dL)+(wJ-dR)} PASS")
    return dL, dR

rank2 = [s for s in range(len(terms)) if widths[s] == 2]
rank3 = [s for s in range(len(terms)) if widths[s] == 3]
rank1 = [s for s in range(len(terms)) if widths[s] == 1]
if rank2 and rank3:
    check_split(rank2, rank3, "S=rank2 terms, J=invertible terms")
for trial in range(30):
    idx = list(range(len(terms)))
    random.shuffle(idx)
    check_split(sorted(idx[:6]), sorted(idx[6:9]), f"random split {trial}")
print("Laderman flag/price inequality PASS")

# 3. r=21, m=6 arithmetic -------------------------------------------------
# delta = r + m + f - 27.  e = rank Delta_SS <= delta.
cases = [
    # type, delta, w_J, bound on dL+dR
    ((15, 5, 1), 21 + 6 + 1 - 27, 3),
    ((15, 4, 2), 21 + 6 + 2 - 27, 6),
]
for typ, dlt, wJ in cases:
    bound = 2 * wJ - dlt - dlt          # e <= delta
    pairs = [(a, b) for a in range(wJ + 1) for b in range(wJ + 1)
             if a + b >= bound]
    print(f"type {typ}: delta={dlt} wJ={wJ} => dL+dR >= {bound}; "
          f"possible (dL,dR): {pairs}")
    assert bound == (4 if typ == (15, 5, 1) else 8)
# Single invertible term against the other five high terms is weaker:
# (15,4,2): wJ=3, delta=2 => dL+dR >= 2 only.  The joint J is essential.
assert 2 * 3 - 2 - 2 == 2
print("r=21 m=6 arithmetic PASS")
print("ALL PASS")
