#!/usr/bin/env python3
"""Degree-18 GL-natural radical ansatz (claim-054).

Setup as in claims 049-053: D_J span W, E_I span W^T,
radical W cap W^T is 2-dimensional generically, claim-051
gave one canonical radical line by degree-6 coefficients,
claim-052 excluded character-sector degree-12 formulas
for the second direction, claim-053 proved the degree-6
identities.  This script asks whether degree 18 (products
of three 6-brackets) reaches the second direction, in
the GL-natural balanced-weight sector: row/column scaling
forces a natural degree-6m coefficient c_J to have row
weight (2m,2m,2m) and column weight (2m+1)-mult(J)
(Omega then has weight (2m+1,2m+1,2m+1) on both sides).
For m=1 this leaves exactly 27 monomials -- the support
of the claim-051 formula.  For m=3 it leaves 7741
unknowns (per J: 435/864/1252 by multiplicity type),
against 10*C(86,3) = 1023400 unrestricted.  Imposing
S3 x S3 character equivariance (a,b) in {0,1}^2 and
transpose parity Omega_D = eps*Omega_E reduces further
to signed orbits; equations sampled mod 1000003.

Result (2026-12-22): sector (a,b,eps)=(1,1,-1) -- the
same character as the degree-6 canonical line -- has
248 orbits, sampled rank 78, nullity 170, and fresh-Phi
Omega rank 2: degree 18 reaches the second radical
direction.  All other sectors give rank <= 1 (canonical
line times invariants, or zero).  Fresh evaluation also
asserts Omega_D = eps*Omega_E on fresh Phi for the whole
sampled solution basis, so the rank-2 values genuinely
lie in W cap W^T, not merely in W.  Together with
claim-051 (m=1: canonical line only) and claim-052
(m=2 character sectors: canonical line only), degree 18
is the minimal GL-natural degree for the second
direction (standard-representation sector at degree 12,
which breaks GL-naturality, remains open per claim-052).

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
from verify_koszul_slice_radical_degree12 import (
    GROUP, TRANS, bracket_sign, nullspace_fast, rank_np,
    sgn_perm)
from verify_koszul_slice_radical_pfaffian import combine

SUB_INDEX = {s: i for i, s in enumerate(SUBSETS)}


def weights(S):
    r = [0] * 3
    c = [0] * 3
    for s in S:
        r[s // 3] += 1
        c[s % 3] += 1
    return tuple(r), tuple(c)


BW = [weights(S) for S in SUBSETS]


def balanced_vars(m):
    """Vars (Jidx, bracket-monomial) of bracket-degree m
    with row weight (2m,)*3, column weight
    (2m+1)-mult(J)."""
    monos = list(itertools.combinations_with_replacement(
        range(84), m))
    mw = []
    for mono in monos:
        r = tuple(sum(BW[k][0][i] for k in mono)
                  for i in range(3))
        c = tuple(sum(BW[k][1][j] for k in mono)
                  for j in range(3))
        mw.append((r, c))
    out = []
    for Jidx, J in enumerate(MULTIS):
        mult = [J.count(j) for j in range(3)]
        tr = (2 * m,) * 3
        tc = tuple(2 * m + 1 - mult[j] for j in range(3))
        for mono, (r, c) in zip(monos, mw):
            if r == tr and c == tc:
                out.append((Jidx, mono))
    return out


def orbits_char(vars_, a_exp, b_exp):
    index = {v: i for i, v in enumerate(vars_)}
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
        factors.append((sgn_perm(pi) ** (a_exp - 1))
                       * (sgn_perm(tau) ** b_exp))
    visited = [None] * len(vars_)
    reps = []
    for v in range(len(vars_)):
        if visited[v] is not None:
            continue
        oid = len(reps)
        reps.append(v)
        stack = [(v, 1)]
        visited[v] = (oid, 1)
        consistent = True
        while stack:
            cur, sgn_cur = stack.pop()
            Jidx, mono = vars_[cur]
            for gi in range(len(GROUP)):
                sgn = factors[gi] * sgn_cur
                mono2 = []
                for k in mono:
                    s, k2 = btrans[gi][k]
                    sgn *= s
                    mono2.append(k2)
                v2 = index[(jtrans[gi][Jidx],
                            tuple(sorted(mono2)))]
                if visited[v2] is None:
                    visited[v2] = (oid, sgn)
                    stack.append((v2, sgn))
                elif visited[v2] != (oid, sgn):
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


def sample_data(rng, n, vars_):
    monos = sorted({mono for _, mono in vars_})
    midx = {mono: i for i, mono in enumerate(monos)}
    out = []
    for _ in range(n):
        phi = [[[rng.randrange(P) for _ in range(6)]
                for j in range(3)] for i in range(3)]
        br = np.array(brackets_of(phi), dtype=np.int64)
        br_t = np.array([TRANS[a][0] * br[TRANS[a][1]]
                         for a in range(84)],
                        dtype=np.int64) % P
        prod = np.array([br[a] * br[b] % P * br[c] % P
                         for a, b, c in monos],
                        dtype=np.int64)
        prod_t = np.array(
            [br_t[a] * br_t[b] % P * br_t[c] % P
             for a, b, c in monos], dtype=np.int64)
        Ds = np.array([D_of(phi, J) for J in MULTIS],
                      dtype=np.int64)
        Es = np.array([E_of(phi, I) for I in MULTIS],
                      dtype=np.int64)
        out.append((phi, prod, prod_t, Ds, Es))
    return out, midx


def c_matrix(vars_, midx, var_to, norb, prod):
    oid_arr = np.full(len(vars_), -1)
    sgn_arr = np.zeros(len(vars_), dtype=np.int64)
    for v, vt in enumerate(var_to):
        if vt:
            oid_arr[v], sgn_arr[v] = vt
    J_of_var = np.array([J for J, _ in vars_])
    mono_of_var = np.array([midx[mono]
                            for _, mono in vars_])
    valid = oid_arr >= 0
    idx = J_of_var[valid] * norb + oid_arr[valid]
    C = np.zeros(10 * norb, dtype=np.int64)
    np.add.at(C, idx,
              (sgn_arr[valid] * prod[mono_of_var[valid]])
              % P)
    return (C % P).reshape(10, norb)


def main():
    # Sanity: m=1 balanced support is the 27 claim-051
    # terms; m=2 gives 480; m=3 gives 7741.
    counts = {m: len(balanced_vars(m)) for m in (1, 2, 3)}
    assert counts == {1: 27, 2: 480, 3: 7741}, counts
    vars_ = balanced_vars(3)
    samples, midx = sample_data(random.Random(11), 60,
                                vars_)
    fresh, _ = sample_data(random.Random(99), 3, vars_)
    om6_fresh = []
    for phi, prod, prod_t, Ds, Es in fresh:
        om6 = np.array(combine(
            c_degree6(phi),
            [list(map(int, r)) for r in Ds]),
            dtype=np.int64)
        assert np.any(om6)
        om6_fresh.append(om6)
    for a_exp in (0, 1):
        for b_exp in (0, 1):
            var_to, norb = orbits_char(vars_, a_exp,
                                       b_exp)
            for eps in (-1, 1):
                rows = []
                for phi, prod, prod_t, Ds, Es in samples:
                    rows.append(
                        (Ds.T @ c_matrix(vars_, midx,
                                         var_to, norb,
                                         prod)
                         - eps * (Es.T @ c_matrix(
                             vars_, midx, var_to, norb,
                             prod_t))) % P)
                A = np.vstack(rows) % P
                rank, basis = nullspace_fast(A)
                if basis:
                    B = np.array(basis,
                                 dtype=np.int64).T
                    assert not np.any((A @ B) % P)
                max_rank = 0
                max_with = 0
                for k, (phi, prod, prod_t, Ds, Es) in \
                        enumerate(fresh):
                    if not basis:
                        continue
                    B = np.array(basis,
                                 dtype=np.int64).T
                    omegas = (Ds.T @ (
                        (c_matrix(vars_, midx, var_to,
                                  norb, prod) @ B)
                        % P)) % P
                    omegas_e = (Es.T @ (
                        (c_matrix(vars_, midx, var_to,
                                  norb, prod_t) @ B)
                        % P)) % P
                    assert not np.any(
                        (omegas - eps * omegas_e) % P)
                    max_rank = max(max_rank,
                                   rank_np(omegas))
                    max_with = max(max_with, rank_np(
                        np.hstack([omegas,
                                   om6_fresh[k][:, None]])))
                print(f'char (a,b)=({a_exp},{b_exp}) '
                      f'eps={eps:+d}: orbits {norb}, '
                      f'rank {rank}, nullity {len(basis)}, '
                      f'fresh Omega rank {max_rank}, '
                      f'with canonical {max_with}',
                      flush=True)
    print('PASS')


if __name__ == '__main__':
    main()
