#!/usr/bin/env python3
"""Bridge claim-055 (explicit 19-orbit degree-18 coefficients)
and claim-057 (Hessian of the degree-6 cubic F).

Exact rational check on integer Phi samples: the coefficient
vector c18 from radical_degree18_coefficients.json and the
Hessian coefficient vector h of F(X)=sum_J c_J X^J (c = degree-6
coefficients) satisfy

    c18 - h/24 = beta(Phi) * c        componentwise,

i.e. they agree modulo the degree-6 line, with the universal
constant 1/24 (beta is a degree-12 scalar depending on Phi;
sample values are printed).  At the Omega level,
Omega_18(claim-055) = Omega_hessian/24 + beta * Omega_6, so
modulo the first radical direction the sparse 19-orbit formula
is exactly the Hessian formula scaled by 1/24; there is no
second, competing degree-18 formula.  Characteristic 0.
Not Lean-formalised.
"""
import itertools
import random
from fractions import Fraction

from verify_koszul_slice_explicit import MULTIS
from verify_koszul_slice_radical_degree6 import SIDX
from verify_koszul_slice_radical_degree18_explicit import (
    D_of, brackets, load_var_coefficients)


def c18_of(phi, vars_, var_coeff):
    br = brackets(phi)
    c = [Fraction(0)] * 10
    for idx, coef in var_coeff.items():
        Jidx, mono = vars_[idx]
        c[Jidx] += coef * br[mono[0]] * br[mono[1]] * br[mono[2]]
    return c


def c6_of(phi):
    br = brackets(phi)
    c = []
    for J in MULTIS:
        tot = sum(
            br[SIDX[tuple(k for k in range(9)
                          if k not in {3 * i + a[i]
                                       for i in range(3)})]]
            for a in set(itertools.permutations(J)))
        c.append(Fraction((-1) ** sum(J) * tot))
    return c


def hessian_coeffs(cc):
    F = {}
    for J, v in zip(MULTIS, cc):
        e = tuple(J.count(i) for i in range(3))
        F[e] = F.get(e, 0) + v

    def deriv(P, i):
        Q = {}
        for e, v in P.items():
            if e[i]:
                ee = list(e)
                ee[i] -= 1
                ee = tuple(ee)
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
        term = {(0, 0, 0): Fraction(-1 if inv % 2 else 1)}
        for i in range(3):
            term = mul(term, H[i][p[i]])
        for e, v in term.items():
            det[e] = det.get(e, 0) + v
    return [det.get(tuple(J.count(i) for i in range(3)),
                    Fraction(0)) for J in MULTIS]


def main():
    vars_, var_coeff = load_var_coefficients()
    rng = random.Random(58018)
    betas = []
    for trial in range(10):
        phi = [[[rng.randint(-2, 2) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        c18 = c18_of(phi, vars_, var_coeff)
        c6 = c6_of(phi)
        h = hessian_coeffs(c6)
        assert any(h) and any(c6), trial
        diff = [c18[k] - h[k] / 24 for k in range(10)]
        # diff must be parallel to c6; recover beta
        beta = None
        for k in range(10):
            if c6[k]:
                beta = diff[k] / c6[k]
                break
        assert diff == [beta * v for v in c6], trial
        betas.append(beta)
        # Omega-level form of the same identity
        Ds = [D_of(phi, J) for J in MULTIS]
        om = lambda c: [sum(c[J] * Ds[J][t] for J in range(10))
                        for t in range(20)]
        om18, omh, om6 = om(c18), om(h), om(c6)
        assert om18 == [omh[t] / 24 + beta * om6[t]
                        for t in range(20)], trial
    print("c18 - hessian(c6)/24 = beta * c6 componentwise on "
          "10 exact integer Phi; beta samples %s"
          % [str(b) for b in betas])
    print("PASS")


if __name__ == "__main__":
    main()
