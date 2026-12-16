#!/usr/bin/env python3
"""Numerical CP-decomposition search for <3,3,3> via alternating least squares.

Exploration only: a small residual is NOT a proof of rank <= R, and failure
to find one is NOT a proof of rank > R.  Any candidate with residual at
machine precision would still need exact rationalisation + Lean checking
(the pipeline already used for Laderman's 23).

Tensor convention matches lean/TensorGeometry.lean:
T[(p,q),(r,s),(t,u)] = 1 iff q=r, t=p, u=s.  Modes flattened to 9 each.
"""
import json, sys
import numpy as np

def target():
    T = np.zeros((9, 9, 9))
    for p in range(3):
        for q in range(3):
            for r in range(3):
                for s in range(3):
                    for t in range(3):
                        for u in range(3):
                            if q == r and t == p and u == s:
                                T[p*3+q, r*3+s, t*3+u] = 1.0
    return T

def unfold(T, mode):
    return np.moveaxis(T, mode, 0).reshape(9, -1)

def khatri_rao(X, Y):  # columns: kron(X[:,i], Y[:,i]); row order matches unfold
    return np.einsum('ai,bi->abi', X, Y).reshape(-1, X.shape[1])

def residual(T, A, B, C):
    R = np.einsum('ai,bi,ci->abc', A, B, C)
    return float(np.linalg.norm(T - R))

def als(T, R, rng, iters=2000, tol=1e-14):
    A, B, C = (rng.standard_normal((9, R)) for _ in range(3))
    prev = np.inf
    for it in range(iters):
        for mode, (X, Y) in enumerate([(B, C), (A, C), (A, B)]):
            M = khatri_rao(X, Y)
            # unfold ordering: mode0 rows (b,c) with b slow? moveaxis reshape:
            # T[a,b,c] -> rows a, cols (b,c) b-major. khatri_rao(B,C) rows (b,c) b-major. OK.
            # mode1: cols (a,c) a-major -> khatri_rao(A,C). mode2: cols (a,b) -> khatri_rao(A,B).
            G = M.T @ M + 1e-12 * np.eye(R)
            sol = np.linalg.solve(G, M.T @ unfold(T, mode).T).T
            if mode == 0: A = sol
            elif mode == 1: B = sol
            else: C = sol
        # normalise columns of A,B into C to stop scale blow-up (degeneracy guard)
        for F in (A, B):
            n = np.linalg.norm(F, axis=0); n[n == 0] = 1.0
            F /= n; C *= n
        if it % 50 == 49:
            res = residual(T, A, B, C)
            if abs(prev - res) < tol:
                prev = res; break
            prev = res
    return residual(T, A, B, C), (A, B, C)

def laderman_factors():
    d = json.load(open(__file__.rsplit('/', 1)[0] + '/laderman_coefficients.json'))
    A = np.array([np.array(t['U'], float).ravel() for t in d['terms']]).T
    B = np.array([np.array(t['V'], float).ravel() for t in d['terms']]).T
    C = np.array([np.array(t['W'], float).ravel() for t in d['terms']]).T
    return A, B, C

if __name__ == '__main__':
    T = target()
    print('||T|| =', np.linalg.norm(T), '(expect sqrt(27)=5.196...)')
    print('Laderman residual (pipeline check, expect 0):',
          residual(T, *laderman_factors()))
    rng = np.random.default_rng(20261216)
    for R in (23, 22, 21, 20):
        best = np.inf
        for trial in range(30):
            res, _ = als(T, R, rng)
            best = min(best, res)
        print(f'R={R}: best ALS residual over 30 restarts = {best:.6f}')
