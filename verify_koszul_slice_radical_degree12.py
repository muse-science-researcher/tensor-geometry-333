#!/usr/bin/env python3
"""No character-sector degree-12 radical formula beyond
the canonical line (claim-052).

Setup as in claims 049-051: Phi = (phi_ij) a 3x3 matrix
of vectors in a 6-dimensional V, D_J / E_I span W / W^T
generically, radical W cap W^T is 2-dimensional, and
claim-051 gave one canonical radical line by degree-6
SL(V)-invariant coefficients c_J (bracket polynomials),
with Omega_D = -Omega_E.  The second radical direction
is the quotient radical / canonical line; claim-050
reaches it with degree-24 Pfaffian coefficients.  This
script asks whether degree 12 (products of two brackets)
already reaches it, in the sectors where a formula has
a definite character under row/column permutations and
a definite transpose parity.

Ansatz: c_J = sum_{S<=T} x_{J,S,T} bracket(S)bracket(T)
(3570 bracket pairs, 35700 unknowns), subject to
  Omega_D(phi) = eps * Omega_E(phi),  eps = +-1,
where Omega_E uses the same coefficient formula at
phi^T in the E basis (as in claim-051), and to
equivariance Omega(g phi) = sgn(pi)^a sgn(tau)^b
Omega(phi) for row/column permutations g = (pi, tau),
(a, b) in {0,1}^2.  Equivariance reduces the unknowns
to signed orbits of (J, S, T) under S3 x S3
(922-1096 orbits depending on the character); the
equations are sampled at 80 generic Phi mod 1000003
(1600 equations; ranks already saturated: identical
ranks at 80 and 160 samples in exploration).

Result: in every character sector and both parities,
the sampled solution space (nullity 278-305, mostly
trivial solutions with Omega = 0) evaluates at fresh
generic Phi into the canonical degree-6 line only:
rank{Omega values} <= 1 and adjoining the degree-6
Omega does not raise the rank.  Nonzero values occur
only in sectors (a,b,eps) = (0,0,-1), (1,1,-1),
(1,1,+1) -- i.e. the canonical line times a degree-6
invariant multiplier of the appropriate parity.  Since
true polynomial formulas form a subspace of the sampled
solution space, no character-sector degree-12 formula
gives the second radical direction.  A degree-12
formula outside these sectors would have to live in a
higher-dimensional irrep sector of S3 x S3 (the
standard representations); degree 18 and the
degree-24 Pfaffian formula remain the routes to the
second direction.

Necessary-condition exploration only; does not exclude
r = 22.  Not Lean-formalised.
"""
import itertools
import random

import numpy as np

from verify_hitting_koszul import P
from verify_koszul_slice_explicit import D_of, E_of, MULTIS
from verify_koszul_slice_radical_degree6 import (
    brackets_of, c_degree6, SUBSETS)
from verify_koszul_slice_radical_pfaffian import combine

PAIRS = [(a, b) for a in range(84) for b in range(a, 84)]
GROUP = [(pi, tau)
         for pi in itertools.permutations(range(3))
         for tau in itertools.permutations(range(3))]
SUB_INDEX = {s: i for i, s in enumerate(SUBSETS)}


def sgn_perm(p):
    inv = sum(1 for a in range(len(p))
              for b in range(a + 1, len(p)) if p[a] > p[b])
    return -1 if inv % 2 else 1


def bracket_sign(pi, tau, S):
    lst = [3 * pi[s // 3] + tau[s % 3] for s in S]
    inv = sum(1 for a in range(len(lst))
              for b in range(a + 1, len(lst))
              if lst[a] > lst[b])
    return (-1 if inv % 2 else 1), tuple(sorted(lst))


def orbits_char(a_exp, b_exp):
    """Signed orbits of (J, S, T) under equivariance
    Omega(g phi) = sgn(pi)^a sgn(tau)^b Omega(phi).
    Returns (var_to, n_orbits): x_var = sign * x_orbit,
    or None if the orbit is forced to zero."""
    pair_index = {p: i for i, p in enumerate(PAIRS)}
    nvar = 10 * len(PAIRS)
    btrans, jtrans, factors = [], [], []
    for pi, tau in GROUP:
        bt = []
        for S in SUBSETS:
            sgn, Sp = bracket_sign(pi, tau, S)
            bt.append((sgn, SUB_INDEX[Sp]))
        btrans.append(bt)
        jtrans.append([MULTIS.index(
            tuple(sorted(tau[j] for j in J)))
            for J in MULTIS])
        # c_J(g phi) = sgn(pi)^(a-1) sgn(tau)^b c_{tau J}
        factors.append((sgn_perm(pi) ** (a_exp - 1))
                       * (sgn_perm(tau) ** b_exp))
    visited = [None] * nvar
    reps = []
    for v in range(nvar):
        if visited[v] is not None:
            continue
        oid = len(reps)
        reps.append(v)
        stack = [(v, 1)]
        visited[v] = (oid, 1)
        consistent = True
        while stack:
            cur, sgn_cur = stack.pop()
            Jidx = cur // len(PAIRS)
            a, b = PAIRS[cur % len(PAIRS)]
            for gi in range(len(GROUP)):
                sa, a2 = btrans[gi][a]
                sb, b2 = btrans[gi][b]
                v2 = (jtrans[gi][Jidx] * len(PAIRS)
                      + pair_index[tuple(sorted((a2, b2)))])
                sgn2 = factors[gi] * sa * sb * sgn_cur
                if visited[v2] is None:
                    visited[v2] = (oid, sgn2)
                    stack.append((v2, sgn2))
                elif visited[v2] != (oid, sgn2):
                    consistent = False
        if not consistent:
            reps[oid] = -1
    remap, newreps = {}, []
    for oid, r in enumerate(reps):
        if r >= 0:
            remap[oid] = len(newreps)
            newreps.append(r)
    var_to = [(remap[oid], sgn) if oid in remap else None
              for oid, sgn in visited]
    return var_to, len(newreps)


def nullspace_fast(A):
    A = A.copy() % P
    rows, cols = A.shape
    where = [-1] * cols
    r = 0
    for c in range(cols):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + int(nz[0])
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), P - 2, P)
        A[r] = (A[r] * inv) % P
        if r + 1 < rows:
            f = A[r + 1:, c].copy()
            if np.any(f):
                A[r + 1:] = (A[r + 1:]
                             - np.outer(f, A[r])) % P
        where[c] = r
        r += 1
        if r >= rows:
            break
    free = [c for c in range(cols) if where[c] == -1]
    pivots = [c for c in range(cols) if where[c] >= 0]
    basis = []
    for f in free:
        x = np.zeros(cols, dtype=np.int64)
        x[f] = 1
        for c in reversed(pivots):
            x[c] = (-(A[where[c], c + 1:] @ x[c + 1:])) % P
        basis.append(x)
    return r, basis


def rank_np(M):
    """Rank of the column span of M mod P."""
    A = M.T.copy() % P
    r = 0
    for c in range(A.shape[1]):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + int(nz[0])
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), P - 2, P)
        A[r] = A[r] * inv % P
        if r + 1 < A.shape[0]:
            f = A[r + 1:, c].copy()
            A[r + 1:] = (A[r + 1:]
                         - np.outer(f, A[r])) % P
        r += 1
    return r


# Transpose action on brackets: b_S(phi^T) =
# sign * b_{S^T}(phi).
TRANS = []
for S in SUBSETS:
    lst = [3 * (s % 3) + (s // 3) for s in S]
    inv = sum(1 for a in range(6) for b in range(a + 1, 6)
              if lst[a] > lst[b])
    TRANS.append(((-1 if inv % 2 else 1),
                  SUB_INDEX[tuple(sorted(lst))]))


def sample_data(rng, n):
    out = []
    for _ in range(n):
        phi = [[[rng.randrange(P) for _ in range(6)]
                for j in range(3)] for i in range(3)]
        br = np.array(brackets_of(phi), dtype=np.int64)
        br_t = np.array([TRANS[a][0] * br[TRANS[a][1]]
                         for a in range(84)],
                        dtype=np.int64) % P
        prod = np.array([br[a] * br[b] % P
                         for a, b in PAIRS], dtype=np.int64)
        prod_t = np.array([br_t[a] * br_t[b] % P
                           for a, b in PAIRS],
                          dtype=np.int64)
        Ds = np.array([D_of(phi, J) for J in MULTIS],
                      dtype=np.int64)
        Es = np.array([E_of(phi, I) for I in MULTIS],
                      dtype=np.int64)
        out.append((phi, prod, prod_t, Ds, Es))
    return out


def c_matrix(var_to, norb, prod):
    """C[J, orbit] = c_J as a linear form in orbit
    representatives, evaluated at bracket products."""
    oid_arr = np.full(len(var_to), -1)
    sgn_arr = np.zeros(len(var_to), dtype=np.int64)
    for v, vt in enumerate(var_to):
        if vt:
            oid_arr[v], sgn_arr[v] = vt
    J_of_var = np.repeat(np.arange(10), len(PAIRS))
    pair_of_var = np.tile(np.arange(len(PAIRS)), 10)
    valid = oid_arr >= 0
    idx = J_of_var[valid] * norb + oid_arr[valid]
    C = np.zeros(10 * norb, dtype=np.int64)
    np.add.at(C, idx,
              (sgn_arr[valid] * prod[pair_of_var[valid]]) % P)
    return (C % P).reshape(10, norb)


def main():
    rng = random.Random(7)
    samples = sample_data(rng, 80)
    fresh = sample_data(random.Random(99), 3)
    om6_fresh = []
    for phi, prod, prod_t, Ds, Es in fresh:
        om6 = np.array(combine(
            c_degree6(phi),
            [list(map(int, r)) for r in Ds]),
            dtype=np.int64)
        assert np.any(om6)
        om6_fresh.append(om6)
    expected = {
        (0, 0, -1): (922, 643), (0, 0, 1): (922, 644),
        (0, 1, -1): (946, 662), (0, 1, 1): (946, 662),
        (1, 0, -1): (1096, 791), (1, 0, 1): (1096, 791),
        (1, 1, -1): (1020, 727), (1, 1, 1): (1020, 728),
    }
    for a_exp in (0, 1):
        for b_exp in (0, 1):
            var_to, norb = orbits_char(a_exp, b_exp)
            for eps in (-1, 1):
                rows = []
                for phi, prod, prod_t, Ds, Es in samples:
                    rows.append(
                        (Ds.T @ c_matrix(var_to, norb, prod)
                         - eps * (Es.T @ c_matrix(
                             var_to, norb, prod_t))) % P)
                A = np.vstack(rows) % P
                rank, basis = nullspace_fast(A)
                assert (norb, rank) == expected[
                    (a_exp, b_exp, eps)], (
                    a_exp, b_exp, eps, norb, rank)
                # Verify basis really solves A x = 0.
                if basis:
                    B = np.array(basis, dtype=np.int64).T
                    assert not np.any((A @ B) % P)
                # Evaluate at fresh Phi: values must lie
                # in the canonical degree-6 line.
                max_rank = 0
                for k, (phi, prod, prod_t, Ds, Es) in \
                        enumerate(fresh):
                    if not basis:
                        continue
                    B = np.array(basis, dtype=np.int64).T
                    omegas = (Ds.T @ (
                        (c_matrix(var_to, norb, prod) @ B)
                        % P)) % P
                    r_om = rank_np(omegas)
                    r_with = rank_np(np.hstack(
                        [omegas, om6_fresh[k][:, None]]))
                    assert r_om <= 1 and r_with <= 1, (
                        a_exp, b_exp, eps, r_om, r_with)
                    max_rank = max(max_rank, r_om)
                print(f'char (a,b)=({a_exp},{b_exp}) '
                      f'eps={eps:+d}: orbits {norb}, '
                      f'rank {rank}, nullity {len(basis)}, '
                      f'fresh Omega rank {max_rank} '
                      f'(canonical line only)')
    print('PASS')


if __name__ == '__main__':
    main()
