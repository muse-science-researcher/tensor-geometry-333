"""claim-133 sanity check: consequences of the eq.(9) classification
(docs/m6-f2-55-eq9-consequences.md), r=21, m=6, f=2, (5,5),
(t,w,h)=(2,1,1), u=13.

1. B_* elimination: with pi A_i B_j|_{P_i} = delta_ij G_j - Phi_j F_i
   (j=1,2) and Phi_2 = c Phi_1, the combination B_* = B_2 - c B_1
   satisfies pi A_i B_*|_{P_i} = -c G_1 (i=1), G_2 (i=2), 0 else.
   Checked as a matrix identity over F_5 for all (Phi_1, c) and
   random F_i, G_j (seeded).

2. (R-ii) rank-1 combination: C_3, C_4 rank-2 maps X=F_5^3 -> Z=F_5^3
   with common image plane P = span(e1,e2), kernels D_3, D_4 inside
   ker(ell), ell = e3^*, and ell G_4 proportional to ell G_3
   (G_i: P -> X/D_i inverse of induced C_i).  Claim: some
   a C_3 + b C_4 with a,b both nonzero has rank <= 1.
   Checked on constructed samples over F_5 by searching all (a,b).

Finite-field checks are sanity checks of the linear algebra; the
proofs in the doc are field-independent.  This does not verify
claim-129/132.
"""
import random
from itertools import product

P = 5
random.seed(20261226)


def mat(rows):
    return [list(r) for r in rows]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] % P for k in range(len(B))) % P
             for j in range(len(B[0]))] for i in range(len(A))]


def madd(A, B):
    return [[(A[i][j] + B[i][j]) % P for j in range(len(A[0]))]
            for i in range(len(A))]


def mscale(c, A):
    return [[c * x % P for x in row] for row in A]


def msub(A, B):
    return madd(A, mscale(P - 1, B))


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


# --- 1. B_* elimination, all (Phi_1, c) over F_5, random F_i, G_j ---
# Phi_j: 2x2 (K^2 -> X/D coords), F_i: 2x2, G_j: 2x2.
n1 = 0
for phi1_flat in product(range(P), repeat=4):
    phi1 = mat([phi1_flat[:2], phi1_flat[2:]])
    for c in range(P):
        phi2 = mscale(c, phi1)
        for _ in range(3):
            G = {j: mat([[random.randrange(P) for _ in range(2)]
                         for _ in range(2)]) for j in (1, 2)}
            F = {i: mat([[random.randrange(P) for _ in range(2)]
                         for _ in range(2)]) for i in range(1, 7)}
            phi = {1: phi1, 2: phi2}
            # pi A_i B_j := delta_ij G_j - Phi_j F_i  (definition (star))
            def piAB(i, j):
                base = G[j] if i == j else [[0, 0], [0, 0]]
                return msub(base, mm(phi[j], F[i]))
            for i in range(1, 7):
                lhs = msub(piAB(i, 2), mscale(c, piAB(i, 1)))
                if i == 1:
                    rhs = mscale((-c) % P, G[1])
                elif i == 2:
                    rhs = G[2]
                else:
                    rhs = [[0, 0], [0, 0]]
                assert lhs == rhs, (phi1, c, i)
            n1 += 1
print(f"B_* elimination: {n1} F_5 instances, identity (10') holds")

# --- 2. (R-ii): ell G_4 proportional to ell G_3 => rank-1 combination ---
# ell = e3^*, ker ell = span(e1,e2) in X.  P = span(e1,e2) in Z.
# C_i: X -> Z, image P, kernel D_i a line in ker ell.
# Parametrize C by its values on e1,e2,e3 (each in P).
# G_i: P -> X/D_i inverse of induced map; ell G_i is the functional
# on P whose kernel is C_i(ker ell) and which sends C_i(e3) to 1
# (ell(e3)=1).  So ell G_i is determined by: value 1 on C_i(e3),
# kernel = line C_i(ker ell) (when C_i(e3) not in that line).
# Proportionality of ell G_3, ell G_4 <=> same kernel line in P
# (both nonzero).  Construct samples with a common kernel line L.


def rand_in_P():
    return (random.randrange(P), random.randrange(P), 0)


def make_C(L):
    """Rank-2 C: X->Z, image P, kernel a line in ker ell,
    C(ker ell) = L (a line in P)."""
    while True:
        cols = [rand_in_P(), rand_in_P(), rand_in_P()]
        C = [[cols[j][i] for j in range(3)] for i in range(3)]
        if rank(C) != 2:
            continue
        # image inside P automatically (third row zero)
        # kernel inside ker ell: C e3 not in span(C e1, C e2) is
        # equivalent to rank of first two cols <= 1 with... check
        # directly: kernel vector must have z=0, i.e. C restricted
        # to span(e1,e2) has rank 1 and C e3 outside its image.
        first = [[C[i][0], C[i][1]] for i in range(3)]
        if rank(first) != 1:
            continue
        # C(ker ell) = span(C e1, C e2) must equal L
        img = [tuple(C[i][j] for i in range(3)) for j in (0, 1)]
        if not all(any(img[k][t] for t in range(3)) and
                   all(img[k][0] * L[1] % P == img[k][1] * L[0] % P
                       for _ in [0])
                   for k in range(2) if any(img[k])):
            continue
        if not any(any(v) for v in img):
            continue
        return C


n2 = 0
for trial in range(400):
    # random line L in P
    while True:
        L = (random.randrange(P), random.randrange(P))
        if L != (0, 0):
            break
    C3 = make_C(L)
    C4 = make_C(L)
    found = False
    for a in range(1, P):
        for b in range(1, P):
            if rank(madd(mscale(a, C3), mscale(b, C4))) <= 1:
                found = True
    assert found, (C3, C4, L)
    n2 += 1
print(f"(R-ii) rank-1 combination: {n2} F_5 samples, "
      "a,b both nonzero exist")
print("PASS")
