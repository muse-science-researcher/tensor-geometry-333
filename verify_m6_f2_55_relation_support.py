"""claim-143 checks: relation-space dimension, support patterns, r22 families.

Sanity checks only; the hand proof in
docs/m6-f2-55-relation-support-r22-families.md is not machine-proved here.
Abstract linear algebra over F_5; realisation in an actual decomposition
is not claimed.
"""
from itertools import product

P = 5


def rank(rows):
    rows = [list(r) for r in rows if any(r)]
    r = 0
    for c in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], -1, P)
        rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


# 1. Pair proportionality with dim span = 3 (>>225 example) and dim 4 case.
e1, e2, e3, e4 = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
assert rank([e1, e1, e2, e3]) == 3          # H_p || H_q, relation dim 1
assert rank([e1, e2, e3, e4]) == 4          # no relation
assert rank([e1, e2, e1, e2]) == 2          # whole collapse, excluded by dim>=3
print("dim span 3 with proportional pair / 4 / 2-collapse OK")

# 2. Support patterns of a unique relation (c_p,c_q,c_5,c_6), H_p,H_q != 0:
#    realise each (c_5,c_6) zero-pattern abstractly with dim span = 3.
#    Relation c means sum c_i H_i = 0; build H from a basis of c-perp rows.
def realise(c):
    # H_i = i-th column of a 3x4 matrix whose row space is c-perp (dim 3)
    basis = []
    for v in product(range(P), repeat=4):
        if sum(a * b for a, b in zip(c, v)) % P == 0 and rank(basis + [v]) > len(basis):
            basis.append(v)
        if len(basis) == 3:
            break
    H = [tuple(basis[r][i] for r in range(3)) for i in range(4)]
    assert rank(H) == 3
    assert all(sum(c[i] * H[i][r] for i in range(4)) % P == 0 for r in range(3))
    return H


cases = {
    "A c5=c6=0 (H_p||H_q)": (1, P - 1, 0, 0),
    "B one of c5,c6 nonzero": (1, 1, 1, 0),
    "B' support {5} only (H_5=0)": (0, 0, 1, 0),
    "C c5*c6!=0": (1, 1, 1, 1),
}
for name, c in cases.items():
    H = realise(c)
    if name.startswith("B'"):
        assert H[2] == (0, 0, 0)
    else:
        assert H[0] != (0, 0, 0) and H[1] != (0, 0, 0)
    print(name, "abstractly realised, dim span 3 OK")

# 3. r=22 families from (17,5,0): m=n2+n3, S=n1+2n2+3n3, delta=S-27.
fam_m = [(17, 5 - f, f) for f in range(6)]     # m=5 fixed
fam_n2 = [(17 - f, 5, f) for f in range(6)]    # n2=5 fixed
for f, (n1, n2, n3) in enumerate(fam_m):
    assert n1 + n2 + n3 == 22 and n2 + n3 == 5
    assert n1 + 2 * n2 + 3 * n3 == 27 + f
for f, (n1, n2, n3) in enumerate(fam_n2):
    assert n1 + n2 + n3 == 22 and n2 == 5 and n2 + n3 == 5 + f
    assert n1 + 2 * n2 + 3 * n3 == 27 + 2 * f
print("families: m=5 fixed S=27+f delta=f; n2=5 fixed S=27+2f delta=2f OK")
print("PASS")
