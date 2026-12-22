#!/usr/bin/env python3
"""Explicit degree-18 radical formula (claim-055).

Claim-054 showed the balanced-weight degree-18 ansatz in
sector (a,b,eps)=(1,1,-1) reaches the second radical
direction of W cap W^T, but did not extract coefficients.
This script fixes an explicit coefficient vector, stored
in radical_degree18_coefficients.json: 19 of the 248
signed S3xS3 orbits are nonzero, with exact rational
coefficients in {+-1/3, 2/3, +-1, -2}; expanded over the
orbit action, 570 of the 7741 balanced vars are nonzero.

Extraction (2026-12-22): the sampled solution basis of
claim-054 (rank 78, nullity 170 mod 1000003) contains 4
basis vectors whose fresh Omega is independent of the
degree-6 canonical line; the sparsest had orbit support
31.  Greedy sparsification by solution-basis vectors that
vanish on fresh samples (syzygies), with sideways moves,
reduced the support to 19, and every coefficient lifted
to a small rational with denominator dividing 3.

Verification here is exact rational arithmetic (no
modulus): for 8 random integer Phi (entries in [-2,2]),
with c_J cubic in the 6-brackets as above,
  Omega_D = sum_J c_J(Phi) D_J,
  Omega_E = sum_I c_I(Phi^T) E_I,
we assert Omega_D nonzero, Omega_D = -Omega_E exactly,
and Omega_D independent of the degree-6 canonical Omega
(some 2x2 minor of the pair is nonzero).  Together with
claim-051 this gives an explicit basis of the
2-dimensional radical by natural formulas of degrees 6
and 18.  Sampled exact checks, not a structural proof;
the identity Omega_D = -Omega_E for this coefficient
vector is not proved here.  Necessary-condition
exploration only; does not exclude r = 22.  Not
Lean-formalised.
"""
import itertools
import json
import os
import random
from fractions import Fraction

from verify_koszul_slice_explicit import MULTIS
from verify_koszul_slice_radical_degree6 import SIDX, SUBSETS
from verify_koszul_slice_radical_degree18 import (
    balanced_vars, orbits_char)

HERE = os.path.dirname(os.path.abspath(__file__))


def load_var_coefficients():
    data = json.load(open(os.path.join(
        HERE, 'radical_degree18_coefficients.json')))
    assert data['sector'] == {'a': 1, 'b': 1, 'eps': -1}
    orbit_coeff = {t['orbit']: Fraction(t['coefficient'])
                   for t in data['terms']}
    assert len(orbit_coeff) == 19
    vars_ = balanced_vars(3)
    var_to, norb = orbits_char(vars_, 1, 1)
    assert norb == data['orbits_total'] == 248
    # Representatives in the JSON must match the orbit
    # action regenerated here.
    seen = {}
    var_coeff = {}
    for idx, (Jidx, mono) in enumerate(vars_):
        vt = var_to[idx]
        if vt and vt[0] in orbit_coeff:
            if vt[0] not in seen:
                seen[vt[0]] = (list(MULTIS[Jidx]),
                               [list(SUBSETS[m])
                                for m in mono], vt[1])
            var_coeff[idx] = vt[1] * orbit_coeff[vt[0]]
    for t in data['terms']:
        rep = t['representative']
        assert seen[t['orbit']] == (rep['J'],
                                    rep['brackets'],
                                    rep['sign'])
    assert len(var_coeff) == 570, len(var_coeff)
    return vars_, var_coeff


def det_int(M):
    M = [row[:] for row in M]
    n = len(M)
    det, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            r = next((r for r in range(k + 1, n)
                      if M[r][k]), None)
            if r is None:
                return 0
            M[k], M[r] = M[r], M[k]
            det = -det
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k]
                           - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
        for i in range(k + 1, n):
            M[i][k] = 0
    return det * M[n - 1][n - 1]


BASIS = list(itertools.combinations(range(6), 3))
BIDX = {b: i for i, b in enumerate(BASIS)}


def wedge3(a, b, c):
    out = [Fraction(0)] * 20
    for i in range(6):
        for j in range(6):
            for k in range(6):
                if len({i, j, k}) < 3:
                    continue
                perm = [i, j, k]
                inv = sum(1 for x in range(3)
                          for y in range(x + 1, 3)
                          if perm[x] > perm[y])
                out[BIDX[tuple(sorted(perm))]] += (
                    (-1) ** inv * a[i] * b[j] * c[k])
    return out


def sgn(s):
    return -1 if sum(1 for x in range(3)
                     for y in range(x + 1, 3)
                     if s[x] > s[y]) % 2 else 1


def D_of(phi, J):
    out = [Fraction(0)] * 20
    for s in itertools.permutations(range(3)):
        w = wedge3(phi[s[0]][J[0]], phi[s[1]][J[1]],
                   phi[s[2]][J[2]])
        out = [o + sgn(s) * x for o, x in zip(out, w)]
    return out


def E_of(phi, I):
    out = [Fraction(0)] * 20
    for s in itertools.permutations(range(3)):
        w = wedge3(phi[I[0]][s[0]], phi[I[1]][s[1]],
                   phi[I[2]][s[2]])
        out = [o + sgn(s) * x for o, x in zip(out, w)]
    return out


def brackets(phi):
    flat = [phi[i][j] for i in range(3) for j in range(3)]
    return [det_int([[flat[s][r] for s in S]
                     for r in range(6)])
            for S in SUBSETS]


def main():
    vars_, var_coeff = load_var_coefficients()

    def c18(phi):
        br = brackets(phi)
        c = [Fraction(0)] * 10
        for idx, coef in var_coeff.items():
            Jidx, mono = vars_[idx]
            c[Jidx] += (coef * br[mono[0]] * br[mono[1]]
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

    def combine(c, fam):
        return [sum(c[J] * fam[J][t] for J in range(10))
                for t in range(20)]

    rng = random.Random(4242)
    for trial in range(8):
        phi = [[[rng.randint(-2, 2) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        Ds = [D_of(phi, J) for J in MULTIS]
        Es = [E_of(phi, I) for I in MULTIS]
        om_d = combine(c18(phi), Ds)
        phi_t = [[phi[j][i] for j in range(3)]
                 for i in range(3)]
        om_e = combine(c18(phi_t), Es)
        om_6 = combine(c6(phi), Ds)
        assert any(om_d), trial
        assert all(om_d[t] == -om_e[t]
                   for t in range(20)), trial
        assert any(om_d[a] * om_6[b] != om_d[b] * om_6[a]
                   for a in range(20)
                   for b in range(20)), trial
    print('19 nonzero orbits, 570/7741 expanded vars; '
          'exact Omega_D=-Omega_E and independence from '
          'degree-6 line on 8 integer Phi')
    print('PASS')


if __name__ == '__main__':
    main()
