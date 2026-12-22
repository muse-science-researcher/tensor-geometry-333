#!/usr/bin/env python3
"""Closed form for beta(Phi) in claim-058 (claim-059).

Claim-058: c18 - h/24 = beta(Phi) * c componentwise, where
c is the degree-6 radical coefficient vector (claim-051),
h the Hessian coefficients of F(X) = sum_J c_J X^J
(claim-057), c18 the explicit 570-term degree-18 vector
(claim-055), and beta a degree-12 scalar left unidentified.

Beta must be a quadratic polynomial in the 84 6-brackets
[det of six phi_ij] with row and column weight (4,4,4)
(Omega_18 has weight (7,7,7), Omega_6 weight (3,3,3)),
invariant under row/column permutations (both c18 and c
lie in sector (1,1)) and symmetric under transpose
(both have eps = -1).  There are 93 balanced bracket
pairs; under S3 x S3 plus transpose, with the bracket
reordering signs, they fall into 6 orbits, of sizes
18, 36, 18, 6, 9, 6.  The size-9 orbit is sign-
inconsistent (a stabiliser forces its orbit sum to
vanish), leaving 5 orbit sums O0..O5 (skipping the
inconsistent one).  Their values span a 4-dimensional
space on samples, with the single Pluecker-type syzygy

    O0 + O1 = 3 * O5,

and beta is, in this basis,

    beta = O0/3 + O2/6 - O3/12 - O5/6

(equivalently, using the syzygy, -O1/3 + O2/6 - O3/12
+ 5*O5/6).  Representatives (cells numbered row-major
0..8, brackets as 6-subsets):
  O0: [(0,1,2,3,4,6), (2,4,5,6,7,8)]   size 18
  O1: [(0,1,2,3,4,8), (0,4,5,6,7,8)]   size 36
  O2: [(0,1,2,3,4,8), (2,3,4,6,7,8)]   size 18
  O3: [(0,1,3,5,7,8), (0,1,3,5,7,8)]   size 6
  O5: [(0,1,3,5,7,8), (0,2,4,5,6,7)]   size 6
Orbit sums are taken with the sign each group element
induces on the two brackets.  This identifies beta
explicitly as a balanced quadratic bracket invariant;
in particular beta is a genuine polynomial in Phi of
degree 12, GL-covariant of weight (det A det B)^4 as
the quotient of the (det A det B)^7 and ^3 formulas
requires.  Exact rational checks on 15 integer Phi
samples (entries in [-3,3]): the syzygy, the beta
formula, and c18 - h/24 = beta * c componentwise.
Sampled exact verification, not a structural proof;
characteristic 0.  Necessary-condition exploration
only; does not exclude r = 22.  Not Lean-formalised.
"""
import itertools
import random
from fractions import Fraction

from verify_koszul_slice_radical_degree18 import BW, GROUP, bracket_sign
from verify_koszul_slice_radical_degree6 import SIDX, SUBSETS
from verify_koszul_slice_radical_degree18_explicit import (
    brackets, load_var_coefficients)
from verify_koszul_slice_radical_hessian_bridge import (
    c18_of, c6_of, hessian_coeffs)


def balanced_pairs():
    pairs = []
    for a in range(84):
        for b in range(a, 84):
            r = tuple(BW[a][0][i] + BW[b][0][i] for i in range(3))
            c = tuple(BW[a][1][j] + BW[b][1][j] for j in range(3))
            if r == (4, 4, 4) and c == (4, 4, 4):
                pairs.append((a, b))
    return pairs


def transpose_move(pair):
    """Transpose phi_ij -> phi_ji on a bracket pair, with sign."""
    sgn, out = 1, []
    for k in pair:
        tcells = [(s % 3, s // 3) for s in SUBSETS[k]]
        order = sorted(range(6), key=lambda t: tcells[t])
        inv = sum(1 for x in range(6) for y in range(x + 1, 6)
                  if order[x] > order[y])
        if inv % 2:
            sgn = -sgn
        out.append(SIDX[tuple(sorted(3 * i + j for i, j in tcells))])
    return sgn, tuple(sorted(out))


def orbits(pairs):
    index = {p: i for i, p in enumerate(pairs)}
    visited, result = {}, []
    for v in range(len(pairs)):
        if v in visited:
            continue
        oid = len(result)
        stack, members, consistent = [(v, 1)], [], True
        visited[v] = (oid, 1)
        while stack:
            cur, sg = stack.pop()
            members.append((cur, sg))
            moves = []
            for pi, tau in GROUP:
                s, out = 1, []
                for k in pairs[cur]:
                    sk, sp = bracket_sign(pi, tau, SUBSETS[k])
                    s *= sk
                    out.append(SIDX[sp])
                moves.append((s, tuple(sorted(out))))
            moves.append(transpose_move(pairs[cur]))
            for s, p2 in moves:
                v2, want = index[p2], (oid, sg * s)
                if v2 not in visited:
                    visited[v2] = want
                    stack.append((v2, sg * s))
                elif visited[v2] != want:
                    consistent = False
        result.append((members, consistent))
    return result


def main():
    pairs = balanced_pairs()
    assert len(pairs) == 93, len(pairs)
    orbs = orbits(pairs)
    assert [len(m) for m, _ in orbs] == [18, 36, 18, 6, 9, 6]
    assert [c for _, c in orbs] == [True, True, True, True, False, True]
    reps = [(1, 82), (3, 55), (3, 80), (28, 28), None, (28, 45)]
    for (members, _), rep in zip(orbs, reps):
        if rep is not None:
            assert pairs[members[0][0]] == rep

    vars_, var_coeff = load_var_coefficients()
    rng = random.Random(20261222)
    for trial in range(15):
        phi = [[[rng.randint(-3, 3) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        br = brackets(phi)
        O = [sum(sg * br[pairs[cur][0]] * br[pairs[cur][1]]
                 for cur, sg in members) if cons else 0
             for members, cons in orbs]
        assert O[0] + O[1] == 3 * O[5], trial
        beta = (Fraction(O[0], 3) + Fraction(O[2], 6)
                - Fraction(O[3], 12) - Fraction(O[5], 6))
        beta_alt = (Fraction(-O[1], 3) + Fraction(O[2], 6)
                    - Fraction(O[3], 12) + Fraction(5 * O[5], 6))
        assert beta == beta_alt, trial
        c18, c6 = c18_of(phi, vars_, var_coeff), c6_of(phi)
        h = hessian_coeffs(c6)
        assert [c18[k] - h[k] / 24 for k in range(10)] == \
            [beta * v for v in c6], trial
    print("93 balanced bracket pairs, 6 orbits (18/36/18/6/9/6, "
          "size-9 sign-inconsistent); syzygy O0+O1=3*O5 and "
          "beta = O0/3 + O2/6 - O3/12 - O5/6 with "
          "c18 - h/24 = beta*c on 15 exact integer Phi")
    print("PASS")


if __name__ == "__main__":
    main()
