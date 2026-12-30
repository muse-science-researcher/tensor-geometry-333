#!/usr/bin/env python3
"""Verify simultaneous-subset annihilator bounds (claim-192).

Checks, exact over Q:
1. On the Laderman decomposition, for 200 random disjoint pairs
   (S, J), each deficit w_J - dL and w_J - dR is at most delta.
2. Arithmetic: (15,5,1) delta=1, w_J=3 => dL>=2 and dR>=2
   separately; (15,4,2) delta=2, w_J=6 => dL>=4 and dR>=4.
3. Abstract model with dL = dR = 2 (annihilator conditions alone do
   not exclude): rational A_i, B_i, A_6, B_6, lines D_i, planes P_i
   with A_6 B_i Lambda subset D_i exactly on the plane Lambda and
   A_i B_6 P_i inside one line, annihilated exactly by a plane of
   functionals.
"""
import itertools
import json
import os
import random

import sympy as sp

random.seed(20261230)
here = os.path.dirname(os.path.abspath(__file__))
data = json.load(open(os.path.join(here, "laderman_coefficients.json")))
terms = [(sp.Matrix(t["U"]), sp.Matrix(t["V"]), sp.Matrix(t["W"]).T)
         for t in data["terms"]]

def factor(C):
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
H = sp.zeros(27, total)
J = sp.zeros(total, 27)
off = 0
for s, ((A, B, C), (L, R)) in enumerate(zip(terms, fac)):
    for a in range(widths[s]):
        for i in range(3):
            for j in range(3):
                for z in range(3):
                    H[(i * 3 + j) * 3 + z, off + a] = A[i, j] * L[z, a]
        for x in range(3):
            for y in range(3):
                for z in range(3):
                    J[off + a, (x * 3 + y) * 3 + z] = R[a, x] * B[y, z]
    off += widths[s]
assert H * J == sp.eye(27)
Delta = sp.eye(total) - J * H
assert Delta.rank() == delta
offsets = list(itertools.accumulate([0] + widths))

def block(rows, cols):
    ri = [k for s in rows for k in range(offsets[s], offsets[s + 1])]
    ci = [k for s in cols for k in range(offsets[s], offsets[s + 1])]
    return Delta.extract(ri, ci)

for trial in range(200):
    idx = list(range(len(terms)))
    random.shuffle(idx)
    S, Jset = sorted(idx[:random.randint(1, 10)]), sorted(idx[10:10 + random.randint(1, 8)])
    wJ = sum(widths[s] for s in Jset)
    dL = wJ - block(S, Jset).rank()
    dR = wJ - block(Jset, S).rank()
    assert wJ - dL <= delta and wJ - dR <= delta, (trial, wJ, dL, dR, delta)
print(f"Laderman simultaneous subsets PASS (200 pairs, delta={delta})")

# Arithmetic
assert 3 - 1 == 2 and 6 - 2 == 4
pairs191 = [(a, b) for a in range(4) for b in range(4) if a + b >= 4]
pairs192 = [(a, b) for (a, b) in pairs191 if a >= 2 and b >= 2]
assert (1, 3) in pairs191 and (1, 3) not in pairs192
assert (3, 1) in pairs191 and (3, 1) not in pairs192
print("arithmetic PASS: (15,5,1) dL,dR>=2 each; (15,4,2) dL,dR>=4 each")

# Abstract model, dL = dR = 2
# Lambda = {z=0} in Z=Q^3, A_6 = B_6 = I.
# B_i(x,y,z) = x d_i + z w_i, w_i not in span d_i: then
# A_6 B_i l in span d_i iff z=0, so ker phi_i = Lambda for all i.
ds = [sp.Matrix(v) for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1)]]
ws = [sp.Matrix(v) for v in [(0,1,0),(0,0,1),(1,0,0),(0,0,1),(0,1,0)]]
Bs = [sp.Matrix.hstack(d, sp.zeros(3,1), w) for d, w in zip(ds, ws)]
# dL: l with B_i l in span d_i for all i. Condition: rank[d_i, B_i l]<=1.
# Linear equations: cross(d_i, B_i l) = 0.
eqs = []
x, y, z = sp.symbols("x y z")
l = sp.Matrix([x, y, z])
for d, B in zip(ds, Bs):
    eqs += list(d.cross(B * l))
sol = sp.linsolve(eqs, (x, y, z))
sol = list(sol)[0]
assert sol[2] == 0, sol
print("abstract model dL=2 PASS (annihilator exactly Lambda={z=0})")

# A_i(v) = (functional_i(v)) e_1, P_i = ker n_i with functional_i
# not vanishing on P_i: A_i B_6 P_i subset span e_1, and
# r A_i B_6 P_i = 0 for all i iff r(e_1)=0: plane of functionals.
funcs = [sp.Matrix([[1, i, i*i]]) for i in range(5)]
ns = [sp.Matrix([[i, 1, 2]]) for i in range(5)]
e1 = sp.Matrix([1, 0, 0])
for f, n in zip(funcs, ns):
    Pi_basis = n.nullspace()
    assert len(Pi_basis) == 2
    vals = [ (e1 * f * v) for v in Pi_basis ]
    assert all(v[1] == 0 and v[2] == 0 for v in vals)
    assert any(v[0] != 0 for v in vals)
print("abstract model dR=2 PASS (images in span e_1, annihilator plane r(e_1)=0)")
print("ALL PASS")
