#!/usr/bin/env python3
"""claim-225 sanity checks (board >>366 criterion, re-verified).

Both-zero pattern, (15,4,2) equality case, (5,5) branch, support
(2,2,0), both-sides branch-A z=2 overlap.  Claim-224: span
compatibility is exactly det[[a_5,b_5],[a_6,b_6]] != 0.
Board >>366 criterion: if further inputs give per-j linear equations
L_j(a_j,b_j) = 0, what matters is proportionality of L_5, L_6:
proportional nonzero -> det = 0 forced; independent -> det != 0
automatic for nonzero vectors; one-sided -> det != 0 iff the free
vector avoids the kernel line.  Quadratic a_j b_j = 0 on both j
still leaves det != 0 pairs (rank pair (1,1)).

Counts checked over F_q for q = 2,3,5,7, all choices of L_5, L_6
(including zero), v_j != 0:
  both nonzero proportional : 0 pairs with det != 0
  independent               : (q-1)^2
  exactly one zero          : q (q-1)^2
  a_j b_j = 0 both j        : 2 (q-1)^2  (8 over F_3, as >>366)
The block-appearance statement (B_j, j in J, occurs in the
vanishing-block translation only in (J2)) is a hand argument in
docs/m6-1542-bothzero-j1-no-condition.md, not checked here.
"""
import itertools

def det(v, w, q):
    return (v[0] * w[1] - v[1] * w[0]) % q

for q in (2, 3, 5, 7):
    vecs = [(a, b) for a in range(q) for b in range(q) if (a, b) != (0, 0)]
    forms = [(a, b) for a in range(q) for b in range(q)]
    for L5 in forms:
        for L6 in forms:
            n = sum(1 for v in vecs for w in vecs
                    if det(v, w, q) != 0
                    and (L5[0] * v[0] + L5[1] * v[1]) % q == 0
                    and (L6[0] * w[0] + L6[1] * w[1]) % q == 0)
            if L5 == (0, 0) and L6 == (0, 0):
                exp = (q * q - 1) * (q * q - q)
            elif L5 == (0, 0) or L6 == (0, 0):
                exp = q * (q - 1) ** 2
            elif det(L5, L6, q) == 0:
                exp = 0
            else:
                exp = (q - 1) ** 2
            assert n == exp, (q, L5, L6, n, exp)
    quad = sum(1 for v in vecs for w in vecs
               if det(v, w, q) != 0 and (v[0] * v[1]) % q == 0
               and (w[0] * w[1]) % q == 0)
    assert quad == 2 * (q - 1) ** 2, (q, quad)
    print(f"F_{q}: linear criterion all L_5,L_6 OK; a_j b_j=0 count {quad}")

print("ALL PASS")
