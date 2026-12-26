#!/usr/bin/env python3
"""F_5 sanity check for claim-137 (docs/m6-f2-55-block-collapse.md).

Checks, exhaustively over F_5:
1. claim-136 identically-zero count is 1920 (thread >>213 recount):
   independent u1,u2 and nonzero m1,m2 with delta(c) identically
   zero, out of 276480 instances.
2. (L) special form V_i = lam*alpha_i*z0*rho (i=1,2): for every
   nonzero rho and every 2x2 F_s, Delta_{i,s}=V_i F_s satisfies
   alpha_2*Delta_1 = alpha_1*Delta_2, image in span(z0), and
   tr(Delta_{i,i}) = lam*alpha_i*(rho F_i)(z0).
3. (R-i): functionals on P=F_5^2 vanishing on P are zero; functionals
   on Z=F_5^3 vanishing on P=span(e1,e2) are gamma*l_P; and the
   column collapse V_j F_s = v1'_j b_s for F_s=(c,1)^t b_s.
This is a linear-algebra sanity check; the proof in the doc is
field-independent.
"""

F = range(5)


def det(a, b):
    return (a[0] * b[1] - a[1] * b[0]) % 5


# 1. claim-136 identically-zero count
vecs = [(x, y) for x in F for y in F]
nonzero = [v for v in vecs if v != (0, 0)]
checked = ident = 0
for u1 in nonzero:
    for u2 in nonzero:
        if det(u1, u2) == 0:
            continue
        for m1 in nonzero:
            for m2 in nonzero:
                checked += 1
                coeffs = ((-det(u2, m2)) % 5,
                          (det(u2, m1) + det(u1, m2)) % 5,
                          (-det(u1, m1)) % 5)
                if coeffs == (0, 0, 0):
                    ident += 1
assert checked == 276480, checked
assert ident == 1920, ident
print("claim-136 identically zero 1920/276480 OK")

# 2. (L) row-block collapse. z0=(1,2), alpha=(2,3), lam=4.
z0 = (1, 2)
alpha = (2, 3)
lam = 4
mats = [[(a, b), (c, d)] for a in F for b in F for c in F for d in F]
# F_s as rows; (rho F_s)(x) with x column: rho is a row on K^2,
# F_s: P_s -> K^2 given by its two rows f_top, f_bot (functionals).
count2 = 0
for rho in nonzero:
    # V_i = lam*alpha_i * z0 (x) rho : 2x2 matrix, rows scaled z0
    V = [[[(lam * alpha[i] * z0[r] * rho[k]) % 5 for k in range(2)]
          for r in range(2)] for i in range(2)]
    for Fs in mats:
        # Delta_i = V_i @ Fs  (Fs rows are functionals on P_s=F_5^2)
        D = []
        for i in range(2):
            Di = [[sum(V[i][r][k] * Fs[k][col] for k in range(2)) % 5
                   for col in range(2)] for r in range(2)]
            D.append(Di)
        for r in range(2):
            for col in range(2):
                assert (alpha[1] * D[0][r][col]
                        - alpha[0] * D[1][r][col]) % 5 == 0
        # image in span(z0): each column is a multiple of z0
        for i in range(2):
            for col in range(2):
                assert det(z0, (D[i][0][col], D[i][1][col])) == 0
        # trace formula with F_i = Fs
        rhoFs_z0 = sum(rho[k] * sum(Fs[k][col] * z0[col]
                                     for col in range(2))
                       for k in range(2)) % 5
        for i in range(2):
            tr = (D[i][0][0] + D[i][1][1]) % 5
            assert tr == (lam * alpha[i] * rhoFs_z0) % 5
        count2 += 1
print(f"(L) row-block collapse OK ({count2} rho,F_s pairs)")

# 3a. g_3=g_4=0 and g_j=gamma*l_P
count3 = 0
for g in vecs:  # functional on P=F_5^2 vanishing on all of P
    if all((g[0] * x + g[1] * y) % 5 == 0 for x in F for y in F):
        assert g == (0, 0)
        count3 += 1
assert count3 == 1
gammas = set()
for g in [(a, b, c) for a in F for b in F for c in F]:
    # vanishes on P=span(e1,e2) in Z=F_5^3
    if g[0] % 5 == 0 and g[1] % 5 == 0:
        gammas.add(g[2])
assert gammas == set(F), gammas
print("(R-i) g_3=g_4=0, g_j=gamma*l_P OK")

# 3b. column collapse: V_j=[v0_j v1_j] columns in P_j=F_5^2,
# F_s=(c,1)^t b_s, v1'_j=v1_j+c*v0_j  =>  V_j F_s = v1'_j b_s.
count4 = 0
for v0 in vecs:
    for v1 in vecs:
        for c in F:
            v1p = ((v1[0] + c * v0[0]) % 5, (v1[1] + c * v0[1]) % 5)
            for bs in vecs:
                # F_s rows: c*bs, bs ; Delta = v0*(c bs) + v1*bs
                for r in range(2):
                    for col in range(2):
                        lhs = (v0[r] * c * bs[col]
                               + v1[r] * bs[col]) % 5
                        assert lhs == (v1p[r] * bs[col]) % 5
                count4 += 1
print(f"(R-i) column-block collapse OK ({count4} instances)")
print("ALL PASS")
