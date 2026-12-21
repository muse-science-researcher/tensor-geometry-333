#!/usr/bin/env python3
"""Structural proof of W^T subset W^perp (claim-048),
closing the open point of claim-047.  The proof was
contributed in thread 8336 post >>86 and is re-derived
and checked here; it needs neither genericity of S nor
any rank assumption, and in fact works for an arbitrary
3x3 matrix Phi = (phi_ij) of vectors in a 6-dimensional
space V (the S-quotient origin of phi_ij = [E_ij] is
never used).

Setup as in verify_koszul_slice_dual.py: Theta(omega_j)
= (sum_j phi_ij ^ omega_j)_i, Theta^T(eta_i)
= (sum_i phi_ij ^ eta_i)_j, W = {Omega in Lambda^3 V :
Omega (x) K^3 subset Im Theta}, W^T likewise for
Theta^T, pairing by wedge into Lambda^6 V.

Proof.  Omega in W means: for each i there are
alpha_ij in Lambda^2 V with
    sum_j phi_pj ^ alpha_ij = delta_pi Omega   (1)
for all p, i.  Omega' in W^T means: for each j there
are B_ij in Lambda^2 V with
    sum_i phi_iq ^ B_ij = delta_qj Omega'      (2)
for all q, j.  In matrix form (wedge product of
entries) Phi A^T = Omega I and B^T Phi = Omega' I
(degrees 1 and 2 commute).  Associativity
B^T (Phi A^T) = (B^T Phi) A^T at entry (j, i) gives
    Omega ^ B_ij = Omega' ^ alpha_ij.          (*)
Wedging (*) with phi_ij and summing over i, j: the
left side is -Omega ^ sum_ij phi_ij ^ B_ij
= -Omega ^ (3 Omega') by (2) at q = j summed over j;
the right side is -Omega' ^ sum_ij phi_ij ^ alpha_ij
= -Omega' ^ (3 Omega) = +3 Omega ^ Omega' by (1) at
p = i summed over i.  Hence 6 Omega ^ Omega' = 0, so
Omega ^ Omega' = 0 whenever 6 is invertible (in
particular in characteristic 0).  That is W^T subset
W^perp.  Equality W^perp = W^T at full Theta rank 45
then follows by the dimension count of claim-047.

Checked computationally here (mod 1000003): the
inclusion for arbitrary random Phi (not coming from
any S), for degenerate Phi (zero, rank-one pattern),
and every step (1), (2), (*), and the two summed
identities sum_ij phi_ij ^ B_ij = 3 Omega',
sum_ij phi_ij ^ alpha_ij = 3 Omega, with explicit
lifts for generic S.  Necessary-condition exploration
only; does not exclude r = 22.  Not Lean-formalised.
"""
import itertools
import random

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator
from verify_koszul_direction0_kernel_types import wedge, rk
from verify_koszul_slice_canonical import nullspace
from verify_koszul_slice_dual import pair, perp, slice_all

SUBSETS = {d: list(itertools.combinations(range(6), d))
           for d in range(7)}


def wedge_coords(a, da, b, db):
    """Wedge of a in Lambda^da V, b in Lambda^db V,
    coordinates in the subset basis."""
    out = [0] * len(SUBSETS[da + db])
    pos = {s: k for k, s in enumerate(SUBSETS[da + db])}
    for i, si in enumerate(SUBSETS[da]):
        if not a[i]:
            continue
        for j, sj in enumerate(SUBSETS[db]):
            if not b[j] or set(si) & set(sj):
                continue
            perm = list(si) + list(sj)
            inv = sum(1 for x in range(len(perm))
                      for y in range(x + 1, len(perm))
                      if perm[x] > perm[y])
            out[pos[tuple(sorted(perm))]] = (
                out[pos[tuple(sorted(perm))]]
                + ((-1) ** inv) * a[i] * b[j]) % P
    return out


def theta_cols(phi, transpose=False):
    if transpose:
        phi = [[phi[j][i] for j in range(3)]
               for i in range(3)]
    cols = []
    for j in range(3):
        for pi in range(15):
            e = [1 if k == pi else 0 for k in range(15)]
            col = []
            for i in range(3):
                col += wedge(phi[i][j], e, 2)
            cols.append(col)
    return cols


def slice_of_phi(phi, transpose=False):
    cols = theta_cols(phi, transpose)
    eqs = []
    for a in nullspace(cols, 60):
        for i in range(3):
            eqs.append(a[i * 20:(i + 1) * 20])
    return nullspace(eqs, 20)


def solve(cols, target):
    """One solution x with sum_k x_k cols[k] = target."""
    n = len(target)
    M = [[cols[k][r] for k in range(len(cols))]
         + [target[r]] for r in range(n)]
    piv = []
    r = 0
    for c in range(len(cols)):
        p = next((i for i in range(r, n) if M[i][c] % P),
                  None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], -1, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(n):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % P
                        for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == n:
            break
    assert all(M[i][-1] % P == 0 for i in range(r, n)), \
        'target not in span'
    x = [0] * len(cols)
    for i, c in enumerate(piv):
        x[c] = M[i][-1] % P
    return x


def check_inclusion(phi, label):
    W = slice_of_phi(phi)
    Wt = slice_of_phi(phi, transpose=True)
    assert all(pair(a, b) == 0 for a in W for b in Wt), \
        label
    assert rk(perp(W) + Wt) == len(perp(W)), label
    return len(W), len(Wt)


def main():
    rng = random.Random(20261222)
    dims = []
    for trial in range(6):
        phi = [[[rng.randrange(P) for _ in range(6)]
                for _ in range(3)] for _ in range(3)]
        dims.append(check_inclusion(
            phi, f'arbitrary Phi trial {trial}'))
    print('arbitrary Phi (no S): W^T subset W^perp, '
          f'(dim W, dim W^T) = {dims}')

    zero = [[[0] * 6 for _ in range(3)] for _ in range(3)]
    assert check_inclusion(zero, 'zero Phi') == (0, 0)
    v = [rng.randrange(P) for _ in range(6)]
    rank_one = [[[((i + 1) * (j + 2) * x) % P for x in v]
                 for j in range(3)] for i in range(3)]
    d = check_inclusion(rank_one, 'rank-one Phi')
    print(f'degenerate Phi: zero (0, 0), rank-one {d}, '
          'inclusion holds')

    # Explicit lifts and every proof step, generic S.
    S = vk.families()['generic']
    annS = annihilator(S)
    phi = [[[annS[a][i * 3 + j] % P for a in range(6)]
            for j in range(3)] for i in range(3)]
    W, _ = slice_all(S)
    Wt, _ = slice_all(S, transpose=True)
    Om, Omp = W[0], Wt[0]
    cols = theta_cols(phi)
    colsT = theta_cols(phi, transpose=True)
    alpha = [[None] * 3 for _ in range(3)]  # alpha[i][j]
    for i in range(3):
        target = [0] * 60
        target[i * 20:(i + 1) * 20] = Om
        x = solve(cols, target)
        for j in range(3):
            alpha[i][j] = x[j * 15:(j + 1) * 15]
    B = [[None] * 3 for _ in range(3)]      # B[i][j]
    for j in range(3):
        target = [0] * 60
        target[j * 20:(j + 1) * 20] = Omp
        x = solve(colsT, target)
        for i in range(3):
            B[i][j] = x[i * 15:(i + 1) * 15]
    for p in range(3):
        for i in range(3):
            s = [0] * 20
            for j in range(3):
                w = wedge(phi[p][j], alpha[i][j], 2)
                s = [(a + b) % P for a, b in zip(s, w)]
            assert s == (Om if p == i else [0] * 20), (1)
    for q in range(3):
        for j in range(3):
            s = [0] * 20
            for i in range(3):
                w = wedge(phi[i][q], B[i][j], 2)
                s = [(a + b) % P for a, b in zip(s, w)]
            assert s == (Omp if q == j else [0] * 20), (2)
    for i in range(3):
        for j in range(3):
            lhs = wedge_coords(Om, 3, B[i][j], 2)
            rhs = wedge_coords(Omp, 3, alpha[i][j], 2)
            assert lhs == rhs, ('*', i, j)
    sB = [0] * 20
    sA = [0] * 20
    for i in range(3):
        for j in range(3):
            sB = [(a + b) % P for a, b in
                  zip(sB, wedge(phi[i][j], B[i][j], 2))]
            sA = [(a + b) % P for a, b in
                  zip(sA, wedge(phi[i][j], alpha[i][j], 2))]
    assert sB == [3 * x % P for x in Omp]
    assert sA == [3 * x % P for x in Om]
    assert pair(Om, Omp) == 0
    print('explicit lifts: (1), (2), (*) entrywise, and '
          'summed identities = 3 Omega\' / 3 Omega, '
          'hence 6 Omega ^ Omega\' = 0')
    print('PASS')


if __name__ == '__main__':
    main()
