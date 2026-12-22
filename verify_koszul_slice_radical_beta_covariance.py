#!/usr/bin/env python3
"""Covariance and vanishing locus of beta(Phi) (claim-060).

Claim-059 identified beta(Phi) in c18 - h/24 = beta * c
(claim-058) as the balanced quadratic bracket invariant
beta = O0/3 + O2/6 - O3/12 - O5/6.  The ansatz imposed
only row/column weight (4,4,4), S3 x S3 invariance and
transpose symmetry.  This script checks, in exact
rational arithmetic, the full transformation law the
quotient of the (det A det B)^7 and (det A det B)^3
formulas (claim-056) requires:

  beta(Phi') = (det A det B)^4 beta(Phi),
  Phi'_{ij} = sum_{k,l} A_{ik} B_{jl} Phi_{kl},

on 6 integer (Phi, A, B) with nonzero determinants,
and transpose invariance beta(Phi^T) = beta(Phi) on
the same samples.  So beta is a genuine GL_3 x GL_3
relative invariant of weight det^4, not merely an
S3 x S3 invariant.

Vanishing locus (sampled, 4 integer samples each):
beta = 0 on Phi with a zero row and on additive
Phi_ij = u_i + w_j -- the same two families on which
both radical Omegas vanish (claim-056), consistent
with c18 - h/24 = beta * c there.  In contrast beta
is generally NONZERO on symmetric Phi (phi_ij =
phi_ji), where c6 = 0 identically in the samples:
the bridge identity is then vacuous (0 = beta * 0
componentwise at the coefficient level, since
c18 = h/24 = 0 there), and beta carries no radical
information on the symmetric locus.  This separates
beta's vanishing locus from that of Omega_6.

Sampled exact verification, not a structural proof;
characteristic 0.  Necessary-condition exploration
only; does not exclude r = 22.  Not Lean-formalised.
"""
import random
from fractions import Fraction

from verify_koszul_slice_radical_beta import (
    balanced_pairs, orbits)
from verify_koszul_slice_radical_degree18_explicit import (
    brackets, det_int)
from verify_koszul_slice_radical_naturality import act, c6

PAIRS = balanced_pairs()
ORBS = orbits(PAIRS)


def beta(phi):
    br = brackets(phi)
    O = [sum(sg * br[PAIRS[cur][0]] * br[PAIRS[cur][1]]
             for cur, sg in members) if cons else 0
         for members, cons in ORBS]
    return (Fraction(O[0], 3) + Fraction(O[2], 6)
            - Fraction(O[3], 12) - Fraction(O[5], 6))


def main():
    rng = random.Random(20261223)
    for trial in range(6):
        phi = [[[rng.randint(-3, 3) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        while True:
            A = [[rng.randint(-2, 2) for _ in range(3)]
                 for _ in range(3)]
            B = [[rng.randint(-2, 2) for _ in range(3)]
                 for _ in range(3)]
            if det_int(A) and det_int(B):
                break
        b0 = beta(phi)
        assert b0 != 0, trial
        assert beta(act(A, B, phi)) == \
            (det_int(A) * det_int(B)) ** 4 * b0, trial
        phi_t = [[phi[j][i] for j in range(3)]
                 for i in range(3)]
        assert beta(phi_t) == b0, trial
    for trial in range(4):
        base = [[[rng.randint(-3, 3) for _ in range(6)]
                 for _ in range(3)] for _ in range(3)]
        zrow = [[[0] * 6 if i == 0 else base[i][j]
                  for j in range(3)] for i in range(3)]
        u = [[rng.randint(-3, 3) for _ in range(6)]
             for _ in range(3)]
        w = [[rng.randint(-3, 3) for _ in range(6)]
             for _ in range(3)]
        add = [[[u[i][r] + w[j][r] for r in range(6)]
                for j in range(3)] for i in range(3)]
        assert beta(zrow) == 0, trial
        assert beta(add) == 0, trial
        sym = [[base[min(i, j)][max(i, j)]
                for j in range(3)] for i in range(3)]
        assert not any(c6(sym)), trial
        assert beta(sym) != 0, trial
    print("beta covariance exact: beta(Phi') = "
          "(det A det B)^4 beta(Phi) and transpose "
          "invariance on 6 integer (Phi,A,B); beta = 0 "
          "on zero-row / additive Phi, beta != 0 with "
          "c6 = 0 on symmetric Phi (4 samples each)")
    print("PASS")


if __name__ == "__main__":
    main()
