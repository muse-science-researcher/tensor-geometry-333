#!/usr/bin/env python3
"""Hessian formula for the second radical direction (claim-057).

Let c_J be the degree-6 radical coefficients of claim-051 and
F(X) = sum_J c_J X^J the associated ternary cubic.  Claim: the
coefficients h_J of the Hessian determinant
H(X) = det(d^2 F / dX_i dX_j) give the second radical direction:
G h = 0, Omega_18 = sum_J h_J D_J satisfies Omega_18,D =
-Omega_18,E, and h is generically independent of c.  So the
18-degree formula of claim-054/055 is the Hessian of the
degree-6 formula.

Key identity (checked exactly below): with m_J the product of
multiplicity factorials of J and G the Gram matrix of the D_J,
    sum_{I,J} G_IJ/(m_I m_J) X^I Y^J = -F(X x Y).
Hence G c = 0 and G h = 0 reduce to identities for an arbitrary
ternary cubic F, which are verified here as exact polynomial
identities in the 10 generic coefficients of F (no sampling):
G is then defined by the identity above, h by the Hessian.

Relayed from an external collaborator; independently re-derived
and checked here.  Characteristic 0.  Not Lean-formalised.
"""
import itertools
from collections import Counter
from fractions import Fraction
from math import factorial
from random import Random

from verify_koszul_slice_radical_proof import MULTI, data, pair

# --- exact polynomial arithmetic in 10 variables (coefficients of F)
def pmul(P, Q):
    R = {}
    for e, v in P.items():
        for f, w in Q.items():
            g = tuple(e[i] + f[i] for i in range(10))
            R[g] = R.get(g, 0) + v * w
    return {e: v for e, v in R.items() if v}

def padd(P, Q, s=1):
    R = dict(P)
    for e, v in Q.items():
        R[e] = R.get(e, 0) + s * v
    return {e: v for e, v in R.items() if v}

def pvar(i):
    e = [0] * 10; e[i] = 1
    return {tuple(e): 1}

def mult(J):
    r = 1
    for v in Counter(J).values():
        r *= factorial(v)
    return r

# -F(X x Y) coefficients: G_IJ/(m_I m_J) as linear forms in c
CROSS = [[(1, 2, 1), (2, 1, -1)], [(2, 0, 1), (0, 2, -1)],
         [(0, 1, 1), (1, 0, -1)]]
def gram_from_cubic():
    G = [[{} for _ in range(10)] for _ in range(10)]
    for a, J in enumerate(MULTI):
        for choice in itertools.product(*[CROSS[j] for j in J]):
            I = tuple(sorted(ch[0] for ch in choice))
            K = tuple(sorted(ch[1] for ch in choice))
            s = 1
            for ch in choice:
                s *= ch[2]
            i, k = MULTI.index(I), MULTI.index(K)
            # G_IK/(m_I m_K) gets -s*c_J, so G_IK gets -s*m_I*m_K*c_J
            term = {e: -s * mult(I) * mult(K) * v
                    for e, v in pvar(a).items()}
            G[i][k] = padd(G[i][k], term)
    return G

def hessian_coeffs_generic():
    # F = sum_a c_a X^{J_a}; second derivatives are linear in X
    # with coefficients linear in c.  Represent entries as dicts
    # exponent-in-X (len 3) -> polynomial in c.
    F = {}
    for a, J in enumerate(MULTI):
        e = tuple(J.count(i) for i in range(3))
        F[e] = pvar(a)
    def deriv(P, i):
        Q = {}
        for e, v in P.items():
            if e[i]:
                ee = list(e); ee[i] -= 1; ee = tuple(ee)
                Q[ee] = padd(Q.get(ee, {}),
                             {k: val * e[i] for k, val in v.items()})
        return Q
    def mul(P, Q):
        R = {}
        for e, v in P.items():
            for f, w in Q.items():
                g = tuple(e[i] + f[i] for i in range(3))
                R[g] = padd(R.get(g, {}), pmul(v, w))
        return R
    H = [[deriv(deriv(F, i), j) for j in range(3)] for i in range(3)]
    det = {}
    for p in itertools.permutations(range(3)):
        inv = sum(1 for a in range(3) for b in range(a + 1, 3)
                  if p[a] > p[b])
        term = {(0, 0, 0): {tuple([0] * 10): -1 if inv % 2 else 1}}
        for i in range(3):
            term = mul(term, H[i][p[i]])
        for e, v in term.items():
            det[e] = padd(det.get(e, {}), v)
    return [det.get(tuple(J.count(i) for i in range(3)), {})
            for J in MULTI]

def main():
    G = gram_from_cubic()
    h = hessian_coeffs_generic()
    c = [pvar(i) for i in range(10)]
    for vec, name in ((c, "c"), (h, "h")):
        for i in range(10):
            total = {}
            for j in range(10):
                total = padd(total, pmul(G[i][j], vec[j]))
            assert not total, (name, i, total)
    print("PASS: G c = 0 and G h = 0 as polynomial identities "
          "in the 10 generic coefficients of a ternary cubic.")

    # Identity linking the actual Gram matrix to F, plus the
    # transpose identity and independence, on exact examples.
    def hessian_numeric(cc):
        F = {}
        for J, v in zip(MULTI, cc):
            e = tuple(J.count(i) for i in range(3))
            F[e] = F.get(e, 0) + v
        def deriv(P, i):
            Q = {}
            for e, v in P.items():
                if e[i]:
                    ee = list(e); ee[i] -= 1; ee = tuple(ee)
                    Q[ee] = Q.get(ee, 0) + v * e[i]
            return Q
        def mul(P, Q):
            R = {}
            for e, v in P.items():
                for f, w in Q.items():
                    g = tuple(e[i] + f[i] for i in range(3))
                    R[g] = R.get(g, 0) + v * w
            return R
        H = [[deriv(deriv(F, i), j) for j in range(3)]
             for i in range(3)]
        det = {}
        for p in itertools.permutations(range(3)):
            inv = sum(1 for a in range(3) for b in range(a + 1, 3)
                      if p[a] > p[b])
            term = {(0, 0, 0): -1 if inv % 2 else 1}
            for i in range(3):
                term = mul(term, H[i][p[i]])
            for e, v in term.items():
                det[e] = det.get(e, 0) + v
        return [det.get(tuple(J.count(i) for i in range(3)), 0)
                for J in MULTI]

    def combine(coeffs, vecs):
        return tuple(sum(coeffs[k] * vecs[k][i]
                         for k in range(len(vecs)))
                     for i in range(len(vecs[0])))

    rng = Random(5706)
    for trial in range(8):
        phi = [tuple(rng.randint(-2, 2) for _ in range(6))
               for _ in range(9)]
        D, cc, _ = data(phi)
        Gm = [[pair(u, v) for v in D] for u in D]
        # generating identity, coefficient by coefficient
        coeff = {}
        for a, J in enumerate(MULTI):
            for choice in itertools.product(
                    *[CROSS[j] for j in J]):
                I = tuple(sorted(ch[0] for ch in choice))
                K = tuple(sorted(ch[1] for ch in choice))
                s = 1
                for ch in choice:
                    s *= ch[2]
                coeff[(I, K)] = coeff.get((I, K), 0) - cc[a] * s
        for a, I in enumerate(MULTI):
            for b, J in enumerate(MULTI):
                assert Fraction(Gm[a][b], mult(I) * mult(J)) == \
                    coeff.get((I, J), 0)
        hh = hessian_numeric(cc)
        assert all(sum(Gm[a][b] * hh[b] for b in range(10)) == 0
                   for a in range(10))
        transposed = [phi[3 * j + i] for i in range(3)
                      for j in range(3)]
        E, ce, _ = data(transposed)
        he = hessian_numeric(ce)
        assert combine(hh, D) == tuple(-v for v in combine(he, E))
    print("PASS: generating identity, G h = 0, "
          "Omega_18,D = -Omega_18,E on 8 exact examples.")

    e = [tuple(int(i == j) for i in range(6)) for j in range(6)]
    phi = [e[k] for k in (3, 0, 1, 2, 1, 3, 4, 5, 0)]
    D, cc, _ = data(phi)
    hh = hessian_numeric(cc)
    assert cc[4] == -1 and cc[9] == 1
    assert hh[4] == -2 and hh[9] == -6
    assert any(cc[a] * hh[b] != cc[b] * hh[a]
               for a in range(10) for b in range(10))
    print("PASS: witness F = -X0X1X2 + X2^3, "
          "H = -2X0X1X2 - 6X2^3, independent of c.")

if __name__ == "__main__":
    main()
