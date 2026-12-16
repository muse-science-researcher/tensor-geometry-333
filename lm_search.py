#!/usr/bin/env python3
"""Numerical search for rank-R CP decompositions of <3,3,3> over R,
by Levenberg-Marquardt on all 27R parameters (729 residuals).

Exploration only: small residual != proof of rank <= R (needs exact
rationalisation + Lean check, cf. Laderman pipeline); failure to find
one != proof of rank > R.  Convention matches lean/TensorGeometry.lean.
"""
import numpy as np
from scipy.optimize import least_squares
from als_search import target, laderman_factors, residual

T = target()
Tf = T.ravel()

def unpack(x, R):
    return x[:9*R].reshape(9, R), x[9*R:18*R].reshape(9, R), x[18*R:].reshape(9, R)

def fun(x, R):
    A, B, C = unpack(x, R)
    return np.einsum('ai,bi,ci->abc', A, B, C).ravel() - Tf

def run(R, x0, max_nfev=4000):
    sol = least_squares(fun, x0, args=(R,), method='lm', max_nfev=max_nfev)
    return float(np.linalg.norm(sol.fun)), sol.x

if __name__ == '__main__':
    rng = np.random.default_rng(20261216)
    # sanity: perturbed Laderman (R=23) should return to ~0
    A, B, C = laderman_factors()
    x0 = np.concatenate([A.ravel(), B.ravel(), C.ravel()]) + 0.05*rng.standard_normal(27*23)
    res, _ = run(23, x0)
    print(f'R=23 perturbed-Laderman sanity: residual {res:.3e}')
    for R in (22, 21, 20):
        best = np.inf
        for trial in range(8):
            x0 = 0.5 * rng.standard_normal(27*R)
            res, x = run(R, x0)
            best = min(best, res)
            print(f'R={R} trial {trial}: residual {res:.6f}', flush=True)
        print(f'R={R}: best {best:.6f}  (||T||=5.196152)')
