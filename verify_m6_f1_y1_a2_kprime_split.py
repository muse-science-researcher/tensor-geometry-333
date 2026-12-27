"""Claim-152 verification: case A2 of the (15,5,1) y=1 branch.

(*) sum_s beta_s alpha_s (x) xi_s in <alpha_i (x) d_i> splits, when the
d_i span a plane E, into a K^2 equation for the transverse coordinates
c_s and one scalar equation for eta_s = B(alpha_s, xi_s^E), where B is
the rank-2 form on K^2 x E annihilating all (alpha_i, d_i).
Checks, over Q:
 (1) abstract direction/support enumeration for the three partitions
     2+2+1, 2+1+1+1, 1+1+1+1+1: forced c_s (beta_6 term absent) iff
     alpha_s is outside the span of the other support alphas, with the
     support counts stated in the doc;
 (2) with a term-6 direction adjoined, the same span criterion, and
     c_6 is never forced (support touches >=2 directions);
 (3) random rational A2 configurations: (*) is equivalent to the two
     split equations, (c_s, eta_s) ranges over all of K^2 as the class
     xi_s mod K d_s varies, and c_s=0 iff C_s(E)=K z_1 for random
     rank-2 C_s with ker C_s = K d_s and z_1 in im C_s.
"""
import itertools, random
from fractions import Fraction as F

def rank(rows):
    rows = [list(r) for r in rows if any(r)]
    r = 0
    if not rows: return 0
    n = len(rows[0])
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

# direction representatives in Q^2
DIRS = [(F(1), F(0)), (F(0), F(1)), (F(1), F(1)), (F(1), F(2)), (F(2), F(1))]
PARTS = {"2+2+1": [0, 0, 1, 1, 2], "2+1+1+1": [0, 0, 1, 2, 3],
         "1+1+1+1+1": [0, 1, 2, 3, 4]}
EXPECT = {"2+2+1": (24, 10, 6, 8), "2+1+1+1": (25, 13, 3, 9),
          "1+1+1+1+1": (26, 16, 0, 10)}  # supports, 0/1/2 forced

for name, part in PARTS.items():
    counts = [0, 0, 0, 0]
    for mask in range(1, 32):
        supp = [i for i in range(5) if mask >> i & 1]
        if len({part[i] for i in supp}) < 2: continue
        counts[0] += 1
        forced = []
        for s in supp:
            others = [DIRS[part[t]] for t in supp if t != s]
            if rank(others + [DIRS[part[s]]]) > rank(others):
                forced.append(s)
            # classification: exactly 2 directions, s sole in its direction
            dirs = {part[t] for t in supp}
            sole = sum(1 for t in supp if part[t] == part[s]) == 1
            assert (s in forced) == (len(dirs) == 2 and sole), (name, supp, s)
        counts[1 + min(len(forced), 2)] += 1
        assert len(forced) <= 2
        # term 6 adjoined in every direction category: span criterion,
        # and c_6 never forced
        for d6 in range(6):  # 0..4 parallel/new, 5 = absent
            alphas = {t: DIRS[part[t]] for t in supp}
            if d6 < 5: alphas[5] = DIRS[d6]
            for s in alphas:
                others = [alphas[t] for t in alphas if t != s]
                f = rank(others + [alphas[s]]) > rank(others)
                if s == 5: assert not f, (name, supp, d6)
    assert tuple(counts) == EXPECT[name], (name, counts)
    print(name, "supports/0/1/2 forced:", counts)

# random rational A2 configurations
random.seed(20261228)
def rv(n, lo=-3, hi=3):
    while True:
        v = tuple(F(random.randint(lo, hi)) for _ in range(n))
        if any(v): return v

trials = 0
for _ in range(300):
    # alpha directions with partition 2+2+1, d_i in E=span(e1,e2) via
    # projective iso [alpha] -> [d]: d = M alpha for invertible M (2x2)
    while True:
        M = [[F(random.randint(-3, 3)) for _ in range(2)] for _ in range(2)]
        if M[0][0] * M[1][1] - M[0][1] * M[1][0] != 0: break
    base = [rv(2), rv(2), rv(2)]
    if any(rank([base[i], base[j]]) < 2
           for i in range(3) for j in range(i + 1, 3)): continue
    alphas = [base[0], tuple(2 * x for x in base[0]), base[1],
              tuple(-x for x in base[1]), base[2]]
    ds = []
    for a in alphas:
        d2 = (M[0][0] * a[0] + M[0][1] * a[1], M[1][0] * a[0] + M[1][1] * a[1])
        ds.append((d2[0], d2[1], F(0)))
    # B(alpha, e) = det(alpha, M^{-1} e): kernel in e is K M alpha = K d
    detM = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    Minv = [[M[1][1] / detM, -M[0][1] / detM], [-M[1][0] / detM, M[0][0] / detM]]
    def B(a, e2):
        w = (Minv[0][0] * e2[0] + Minv[0][1] * e2[1],
             Minv[1][0] * e2[0] + Minv[1][1] * e2[1])
        return a[0] * w[1] - a[1] * w[0]
    for a, d in zip(alphas, ds):
        assert B(a, d[:2]) == 0
    # W = span alpha_i (x) d_i has dim 3 and equals ker B in K^2 (x) E
    W = [[a[0] * d[0], a[0] * d[1], a[1] * d[0], a[1] * d[1]]
         for a, d in zip(alphas, ds)]
    assert rank(W) == 3
    # random beta (support >=2 directions), xi_s, alpha_6, xi_6, beta_6
    beta = [F(random.randint(-2, 2)) for _ in range(5)]
    supp_dirs = { [0,0,1,1,2][i] for i in range(5) if beta[i] != 0 }
    if len(supp_dirs) < 2: continue
    xis = [rv(3) for _ in range(5)]
    a6 = rv(2); xi6 = rv(3); b6 = F(random.randint(-2, 2))
    # (*) membership: sum in span(alpha_i (x) d_i) inside K^2 (x) K^3
    lhs = [F(0)] * 6
    terms = [(beta[i], alphas[i], xis[i]) for i in range(5)] + [(b6, a6, xi6)]
    for b, a, xi in terms:
        for i in range(2):
            for j in range(3):
                lhs[3 * i + j] += b * a[i] * xi[j]
    W6 = [[a[0] * d[0], a[0] * d[1], F(0), a[1] * d[0], a[1] * d[1], F(0)]
          for a, d in zip(alphas, ds)]
    in_star = rank(W6 + [lhs]) == rank(W6)
    # split equations: sum beta_s c_s alpha_s = 0 and sum beta_s eta_s = 0
    eq1 = [sum(b * xi[2] * a[i] for b, a, xi in terms) for i in range(2)]
    eq2 = sum(b * B(a, xi[:2]) for b, a, xi in terms)
    assert in_star == (eq1 == [F(0), F(0)] and eq2 == 0), (in_star, eq1, eq2)
    # (c_s, eta_s) is an isomorphism K^3 / K d_s -> K^2
    for a, d in zip(alphas, ds):
        imgs = []
        for e in [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]:
            imgs.append([e[2], B(a, e[:2])])
        assert rank(imgs) == 2
        assert [d[2], B(a, d[:2])] == [F(0), F(0)]
    trials += 1
print("random A2 split-equivalence trials:", trials)
assert trials >= 100

# c_s = 0 iff C_s(E) = K z_1, random rank-2 C with ker = K d, d in E
trials2 = 0
for _ in range(400):
    d = (F(random.randint(-3, 3)), F(random.randint(-3, 3)), F(0))
    if d[0] == d[1] == 0: continue
    # C rows: two forms vanishing on d, independent
    forms = []
    for _ in range(2):
        u = rv(3)
        # form x -> det(d, u, x)-style: cross(d,u) dot x vanishes on d
        cr = (d[1] * u[2] - d[2] * u[1], d[2] * u[0] - d[0] * u[2],
              d[0] * u[1] - d[1] * u[0])
        forms.append(cr)
    # C: K^3 -> K^3, third row zero; rank 2 iff forms independent
    if rank([list(forms[0]), list(forms[1])]) < 2: continue
    def C(x):
        return tuple(sum(forms[i][j] * x[j] for j in range(3)) for i in range(2)) + (F(0),)
    assert C(d) == (F(0), F(0), F(0))
    xi = rv(3)
    z1 = C(xi)
    if z1 == (F(0), F(0), F(0)): continue
    # C(E): images of e1, e2 span a line (d in E, rank drops by 1)
    imgE = [C((F(1), F(0), F(0))), C((F(0), F(1), F(0)))]
    assert rank([list(v) for v in imgE]) == 1
    aligned = rank([list(imgE[0]), list(imgE[1]), list(z1)]) == 1
    assert aligned == (xi[2] == 0), (xi, z1, imgE)
    trials2 += 1
print("alignment c_s=0 iff C_s(E)=K z_1 trials:", trials2)
assert trials2 >= 100
print("PASS")
