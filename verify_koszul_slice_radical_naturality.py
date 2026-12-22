#!/usr/bin/env python3
"""GL-naturality of the degree-6/18 radical formulas
(claim-056).

Claims 051/055 give explicit natural formulas for a basis
of the radical W cap W^T: Omega_6 (degree 6 in Phi, total
degree 9 with D_J) and Omega_18 (degree 18, total 21).
The ansatz that produced them imposed only balanced
row/column weights and S3 x S3 character equivariance
(sector (1,1,-1)), not full GL_3 x GL_3 equivariance.
This script checks the full transformation law in exact
rational arithmetic: for integer A, B in GL_3(Q) acting by
  Phi'_{ij} = sum_{k,l} A_{ik} B_{jl} Phi_{kl},
  Omega_6(Phi')  = (det A det B)^3 Omega_6(Phi),
  Omega_18(Phi') = (det A det B)^7 Omega_18(Phi),
on 4 random integer Phi with random integer A, B of
nonzero determinant.  The exponents are forced by scaling
(A = tI gives Phi -> t Phi, Omega of total degree 9 resp.
21, det A = t^3); the content is that no other GL action
appears, i.e. both formulas are genuine GL_3 x GL_3
covariants, so the radical basis they define is canonical
up to the character det^3 / det^7.

Also sampled: both Omegas vanish on symmetric Phi
(phi_ij = phi_ji; forced by Omega_D = -Omega_E, since
then D and E families and coefficients coincide), on
Phi with a zero row, and on additive Phi_ij = u_i + w_j
(3 samples each, exact arithmetic; the last two are
sampled observations, not proved here).

Sampled exact checks, not a structural proof.
Necessary-condition exploration only; does not exclude
r = 22.  Not Lean-formalised.
"""
import itertools
import random
from fractions import Fraction

from verify_koszul_slice_explicit import MULTIS
from verify_koszul_slice_radical_degree6 import SIDX
from verify_koszul_slice_radical_degree18_explicit import (
    D_of, brackets, det_int, load_var_coefficients)

VARS, VAR_COEFF = load_var_coefficients()


def c18(phi):
    br = brackets(phi)
    c = [Fraction(0)] * 10
    for idx, coef in VAR_COEFF.items():
        jidx, mono = VARS[idx]
        c[jidx] += (coef * br[mono[0]] * br[mono[1]]
                    * br[mono[2]])
    return c


def c6(phi):
    br = brackets(phi)
    c = []
    for J in MULTIS:
        tot = sum(
            br[SIDX[tuple(
                k for k in range(9)
                if k not in {3 * i + a[i]
                             for i in range(3)})]]
            for a in set(itertools.permutations(J)))
        c.append(Fraction((-1) ** sum(J) * tot))
    return c


def omega(phi, cfun):
    ds = [D_of(phi, J) for J in MULTIS]
    c = cfun(phi)
    return [sum(c[J] * ds[J][t] for J in range(10))
            for t in range(20)]


def act(A, B, phi):
    return [[[sum(A[i][k] * B[j][l] * phi[k][l][r]
                   for k in range(3) for l in range(3))
              for r in range(6)]
             for j in range(3)] for i in range(3)]


def main():
    rng = random.Random(20261222)
    for trial in range(4):
        phi = [[[rng.randint(-2, 2) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        while True:
            A = [[rng.randint(-2, 2) for _ in range(3)]
                 for _ in range(3)]
            B = [[rng.randint(-2, 2) for _ in range(3)]
                 for _ in range(3)]
            if det_int(A) and det_int(B):
                break
        phi2 = act(A, B, phi)
        for cfun, p in ((c6, 3), (c18, 7)):
            o1, o2 = omega(phi, cfun), omega(phi2, cfun)
            factor = (det_int(A) * det_int(B)) ** p
            assert any(o1), trial
            assert all(o2[t] == factor * o1[t]
                       for t in range(20)), trial
    for trial in range(3):
        base = [[[rng.randint(-2, 2) for _ in range(6)]
                 for _ in range(3)] for _ in range(3)]
        sym = [[base[min(i, j)][max(i, j)]
                for j in range(3)] for i in range(3)]
        zrow = [[[0] * 6 if i == 0 else base[i][j]
                  for j in range(3)] for i in range(3)]
        u = [[rng.randint(-2, 2) for _ in range(6)]
             for _ in range(3)]
        w = [[rng.randint(-2, 2) for _ in range(6)]
             for _ in range(3)]
        add = [[[u[i][r] + w[j][r] for r in range(6)]
                for j in range(3)] for i in range(3)]
        for phi in (sym, zrow, add):
            assert not any(omega(phi, c6)), trial
            assert not any(omega(phi, c18)), trial
    print('GL-naturality exact: Omega_6 scales by '
          '(det A det B)^3, Omega_18 by (det A det B)^7 '
          'on 4 integer (Phi,A,B); both vanish on '
          'symmetric / zero-row / additive Phi '
          '(3 samples each)')
    print('PASS')


if __name__ == '__main__':
    main()
