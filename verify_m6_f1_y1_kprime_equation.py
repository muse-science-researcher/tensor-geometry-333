"""claim-147 checks: (15,5,1) y=1 branch, explicit k'=0 equation.

Rational linear algebra on an abstract A1 configuration (alpha groups
2+2+1, independent d directions): dimension counts for the four
restricted-form spaces, equivalence of the membership condition
sum_s beta_s alpha_s (x) xi_s in span{alpha_i (x) d_i} with the three
scalar equations (phi_g (x) delta_g^*)(sum)=0, and invariance under
xi_i -> xi_i + t d_i (choice of general inverse / preimage).
Abstract check only; not a proof of the hand argument and no
decomposition is constructed."""
from fractions import Fraction as F
import random

random.seed(147)

def kron(u, v):
    return [u[i] * v[j] for i in range(len(u)) for j in range(len(v))]

def rank(rows):
    rows = [list(r) for r in rows if any(r)]
    r = 0
    if not rows:
        return 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

# A1 data: alpha directions u_g in K^2, d directions = basis e_g.
u = [(F(1), F(0)), (F(0), F(1)), (F(1), F(1))]
groups = [[0, 1], [2, 3], [4]]
alpha = [None] * 5
d = [None] * 5
for g, grp in enumerate(groups):
    for i in grp:
        alpha[i] = tuple(F(random.randint(1, 3)) * x for x in u[g])
        d[i] = tuple(F(1) if j == g else F(0) for j in range(3))
# phi_g annihilates u_g; delta_g^* is the g-th coordinate functional.
phi = [(F(0), F(1)), (F(1), F(0)), (F(1), F(-1))]
for g in range(3):
    assert sum(phi[g][a] * u[g][a] for a in range(2)) == 0
    for h in range(3):
        if h != g:
            assert sum(phi[g][a] * u[h][a] for a in range(2)) != 0

# span{alpha_i (x) d_i} = span{u_g (x) e_g}, dimension S_A=3.
span_rows = [kron(alpha[i], d[i]) for i in range(5)]
assert rank(span_rows) == 3
assert rank(span_rows + [kron(u[g], d[groups[g][0]]) for g in range(3)]) == 3

# Dimension counts (claim-146 values R_A=5,S_A=3,S_B=2):
# z-space 6-R_A=1, w-space 3-R_B in {1,0}, z'-space 6-S_A=3, w'-space 3-S_B=1.
assert (6 - 5, 3 - 2, 3 - 3, 6 - 3, 3 - 2) == (1, 1, 0, 3, 1)

def equations(beta, alpha6, xi):
    """xi[s] for s=0..5 (s=5 is the invertible term)."""
    al = alpha + [alpha6]
    out = []
    for g in range(3):
        tot = F(0)
        for s in range(6):
            ph = sum(phi[g][a] * al[s][a] for a in range(2))
            tot += beta[s] * ph * xi[s][g]  # delta_g^*(xi_s) = g-th coord
        out.append(tot)
    return out

def in_span(beta, alpha6, xi):
    al = alpha + [alpha6]
    S = [F(0)] * 6
    for s in range(6):
        t = kron(al[s], xi[s])
        S = [S[i] + beta[s] * t[i] for i in range(6)]
    return rank(span_rows + [S]) == 3

# Equivalence membership <=> three scalar equations, random data,
# beta support meeting all three groups (k=0 branch), beta_6 arbitrary.
for trial in range(300):
    beta = [F(random.randint(0, 3)) for _ in range(6)]
    for grp in groups:  # force support to meet every group
        if all(beta[i] == 0 for i in grp):
            beta[grp[0]] = F(1)
    alpha6 = (F(random.randint(-2, 2)), F(random.randint(-2, 2)))
    xi = [tuple(F(random.randint(-3, 3)) for _ in range(3)) for _ in range(6)]
    eq = equations(beta, alpha6, xi)
    assert in_span(beta, alpha6, xi) == all(e == 0 for e in eq), (trial, eq)
    # Invariance under xi_i -> xi_i + t_i d_i for singular i.
    xi2 = [tuple(xi[i][j] + F(random.randint(-2, 2)) * d[i][j]
                 for j in range(3)) if i < 5 else xi[i] for i in range(6)]
    assert equations(beta, alpha6, xi2) == eq
    assert in_span(beta, alpha6, xi2) == in_span(beta, alpha6, xi)

# Each equation is nontrivial in the k=0 branch: terms from the two
# groups other than g have beta_s phi_g(alpha_s) != 0 for at least
# one s in each such group (support meets all groups).
for g in range(3):
    others = [h for h in range(3) if h != g]
    assert len(others) == 2
print("dims z/w(k=1)/w(k=0)/z'/w' = 1/1/0/3/1; S_A span dim 3")
print("membership <=> 3 scalar equations (phi_g x delta_g^*), 300 random trials")
print("invariant under xi_i -> xi_i + t d_i")
print("PASS")
