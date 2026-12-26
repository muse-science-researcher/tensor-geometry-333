"""claim-134 sanity check: kernel dichotomy in the (L) alternative
(docs/m6-f2-55-eq9-kernel-dichotomy.md), r=21, m=6, f=2, (5,5),
(t,w,h)=(2,1,1), u=13.

1. Restriction equation, exhaustive over F_5: alpha_1, alpha_2
   nonzero, c in F_5, nonzero g_1, g_2 in F_5^2 with
   alpha_1 (-c g_1) + alpha_2 g_2 = 0 (the two displays of
   pi A_1 B_* on L = P_1 cap P_2).  Claim: c != 0 and
   alpha_2 g_2 = c alpha_1 g_1 (i.e. m_2 = c m_1).

2. Phi = 0 contradiction, exhaustive over F_5: alpha != 0 and
   g != 0 in F_5^2 never satisfy alpha g = 0 (evaluation at
   z_0 in the Phi_1 = 0 / Phi_2 = 0 arguments).

3. Rank-1 combination samples over F_5: C_1, C_2 : X -> Z with
   common kernel D = span(e1), distinct image planes
   P_1 = span(z0, e2), P_2 = span(z0, e3), z0 = e1 in Z, and
   G_i : P_i -> X/D = F_5^2 (last two coordinates) satisfying
   alpha_2 G_2 z0 = c alpha_1 G_1 z0 with alpha_1, alpha_2, c
   nonzero.  Claim: alpha_2 C_1 - c alpha_1 C_2 has rank <= 1.

Finite-field checks are sanity checks of the linear algebra; the
proof in the doc is field-independent.  This does not verify
claim-129/132/133.
"""
import random
from itertools import product

P = 5
random.seed(20261226)


def rank(A):
    A = [row[:] for row in A]
    r = 0
    for col in range(len(A[0])):
        piv = next((i for i in range(r, len(A)) if A[i][col] % P), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], P - 2, P)
        A[r] = [x * inv % P for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][col]:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[r][j]) % P
                        for j in range(len(A[0]))]
        r += 1
    return r


# --- 1. restriction equation, exhaustive ---
n1 = 0
vecs = [v for v in product(range(P), repeat=2) if v != (0, 0)]
for a1 in range(1, P):
    for a2 in range(1, P):
        for c in range(P):
            for g1 in vecs:
                for g2 in vecs:
                    if all((a1 * (-c) * g1[k] + a2 * g2[k]) % P == 0
                           for k in range(2)):
                        assert c != 0, (a1, a2, c, g1, g2)
                        assert all((a2 * g2[k] - c * a1 * g1[k]) % P == 0
                                   for k in range(2))
                        n1 += 1
print(f"restriction equation: {n1} F_5 instances, "
      "c != 0 and m_2 = c m_1 forced")

# --- 2. Phi = 0 contradiction, exhaustive ---
n2 = 0
for a in range(1, P):
    for g in vecs:
        assert any(a * g[k] % P for k in range(2))
        n2 += 1
print(f"Phi=0 evaluation: {n2} F_5 instances, alpha g != 0 always")


# --- 3. rank-1 combination samples ---
def solve2(cols, u):
    """Coefficients (s, t) with s*cols[0] + t*cols[1] = u in F_5^2."""
    (p, q) = cols
    det = (p[0] * q[1] - p[1] * q[0]) % P
    assert det != 0
    inv = pow(det, P - 2, P)
    s = (u[0] * q[1] - u[1] * q[0]) * inv % P
    t = (p[0] * u[1] - p[1] * u[0]) * inv % P
    return s, t


def make_C(g_z0, g_w, w):
    """C : X=F_5^3 -> Z=F_5^3, kernel span(e1), image
    span(z0=e1, w), with G(z0)=g_z0, G(w)=g_w where
    G : image -> X/D = last two coordinates inverts C.
    C(d, u) = s z0 + t w where u = s g_z0 + t g_w."""
    cols = []
    for u in [(0, 0), (1, 0), (0, 1)]:  # images of e1, e2, e3 of X
        s, t = solve2((g_z0, g_w), u)
        cols.append(tuple((s * (1, 0, 0)[i] + t * w[i]) % P
                          for i in range(3)))
    return [[cols[j][i] for j in range(3)] for i in range(3)]


def rand_vec():
    while True:
        v = (random.randrange(P), random.randrange(P))
        if v != (0, 0):
            return v


def independent(p, q):
    return (p[0] * q[1] - p[1] * q[0]) % P != 0


n3 = 0
for _ in range(400):
    a1 = random.randrange(1, P)
    a2 = random.randrange(1, P)
    c = random.randrange(1, P)
    p = rand_vec()                      # G_1 z0
    while True:
        q = rand_vec()
        if independent(p, q):
            break
    # G_2 z0 = (c a1 / a2) p, from alpha_2 G_2 z0 = c alpha_1 G_1 z0
    scale = c * a1 * pow(a2, P - 2, P) % P
    p2 = tuple(scale * x % P for x in p)
    while True:
        r = rand_vec()
        if independent(p2, r):
            break
    C1 = make_C(p, q, (0, 1, 0))
    C2 = make_C(p2, r, (0, 0, 1))
    assert rank(C1) == 2 and rank(C2) == 2
    combo = [[(a2 * C1[i][j] - c * a1 * C2[i][j]) % P
              for j in range(3)] for i in range(3)]
    assert rank(combo) <= 1, (a1, a2, c, C1, C2)
    n3 += 1
print(f"rank-1 combination: {n3} F_5 samples, "
      "rank(alpha_2 C_1 - c alpha_1 C_2) <= 1")
print("PASS")
