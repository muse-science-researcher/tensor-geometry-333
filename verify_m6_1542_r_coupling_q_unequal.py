"""Claim-214 exact check: claim-213 model fails the R test.

Board >>347: if A_2B_1|_{P_2} != 0 then D = im(A_2B_1|_{P_2}) must
meet the diagonal plane im(A_2B_2|_{P_2}) only in 0 (ker R_2 = D,
R_2 injective on the diagonal plane). In the claim-213 rational
model the D-candidate is K e_1 and lies inside the diagonal plane,
so no such R_2 exists; the one-sided equal branch is empty once R
is imposed. Exact rational arithmetic; the proof itself is in
docs/m6-1542-r-coupling-q-unequal.md.
"""
from fractions import Fraction as F


def M(rows):
    return [[F(x) for x in r] for r in rows]


def rank(mat):
    m = [r[:] for r in mat]
    r = 0
    for c in range(len(m[0])):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
    return r


def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def apply(X, v):
    return [sum(X[i][j] * v[j] for j in range(3)) for i in range(3)]


# claim-213 model (board >>345), A_2 and B_1, B_2 only
A2 = M([[1, 0, 0], [0, 1, 0], [0, -1, 0]])
B1 = M([[0, 0, 1], [0, 1, 0], [1, -1, -1]])
B2 = M([[1, 0, 0], [0, 0, 1], [0, 0, 0]])
e1, e2, e3 = [F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)]
P2 = [e1, e3]

d_cand = [apply(mul(A2, B1), g) for g in P2]      # im(A_2 B_1|_{P_2})
diag = [apply(mul(A2, B2), g) for g in P2]        # im(A_2 B_2|_{P_2})
checks = {
    "rank A_2 = 2 (model)": rank(A2) == 2,
    "rank B_1 = 3, rank B_2 = 2 (model)": (rank(B1), rank(B2)) == (3, 2),
    "D-candidate im(A_2B_1|P_2) is line K e_1":
        rank(d_cand) == 1 and rank(d_cand + [e1]) == 1,
    "diagonal plane im(A_2B_2|P_2) rank 2": rank(diag) == 2,
    "D-candidate inside diagonal plane (R test FAILS as required)":
        rank(diag + [e1]) == 2,
    "diagonal plane = span(e_1,(0,1,-1))":
        rank(diag + [e1, [F(0), F(1), F(-1)]]) == 2,
}
for k, v in checks.items():
    print("PASS" if v else "FAIL", k)
print("ALL PASS" if all(checks.values()) else "SOME FAIL")
