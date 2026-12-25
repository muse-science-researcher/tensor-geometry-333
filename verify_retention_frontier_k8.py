"""Retention frontier k=8/k=6 and global-sieve control (claim-105).

Run with Python 3 and NumPy, without -O. Integer operations only, mod 1009.
Reuses the Laderman term table, orbits and projected Koszul stack from
verify_sandwich22.py (importing it does not run its main()).

Part A: keep k of Laderman's 12 private terms, move 12-k into the residual
(base 11 terms + moved). Residual upper bound is 23-k. Excluding residual
rank <= 14 (for k=8, giving total >= 23) by one projected Koszul matrix
needs rank >= 85, since 14 terms contribute at most 6 each (90x90 matrix).
Part B: the 10 orbit representatives not excluded that way, 60 random
projections x 3 directions each: generic rank is stable at 79..84.
Part C: Laderman 23-term control for the global sieve (claim-101): with
Z chosen from the true rank-1 factors B_s (x) C_s extending the slice space
L to dimension 23, rank D = 253 = C(23,2) and rank D - rank D_* = 36,
both bounds exactly tight (generic auxiliary choice gives 262).
"""
import numpy as np
from itertools import combinations
from collections import Counter
import verify_sandwich22 as vs

ar = vs.kp(2)
P = np.random.default_rng(2372).integers(0, vs.p, size=(5, 9))

def frontier(move):
    stats = Counter(); special = []; total = 0
    for g, mul in vs.orbits(move):
        total += mul
        R = vs.S(vs.base + list(g))
        rs = [int(vs.rk2(vs.stack(np.moveaxis(R, j, 0), P, ar))) for j in range(3)]
        stats[max(rs)] += mul
        if max(rs) <= 84:
            special.append((g, mul, rs))
    return total, stats, special

total, stats, special = frontier(4)   # keep k=8
print('k=8 total', total, 'stats', sorted(stats.items()))
assert total == 495
assert sum(v for r, v in stats.items() if r >= 85) == 309
assert sum(v for r, v in stats.items() if r <= 84) == 186
print('k=8 excluded by one projection (>=85): 309/495; remaining 186 in',
      len(special), 'orbits')
for g, mul, rs in special:
    print('  remaining', g, 'orbit', mul, 'ranks', rs)

total6, stats6, special6 = frontier(6)  # keep k=6
print('k=6 total', total6, 'stats', sorted(stats6.items()))
assert total6 == 924
# >=85 only proves residual >=15; excluding 15 needs >90, impossible here.
assert sum(v for r, v in stats6.items() if r >= 85) == 918
print('k=6: 918/924 have rank>=85 (residual>=15 only; Koszul ceiling 90=15*6'
      ' cannot exclude residual 15)')

rng = np.random.default_rng(1032)
Ps = [rng.integers(-6, 7, (5, 9)) for _ in range(60)]
expected_best = {(2,4,5,7):[80,80,80], (2,4,5,8):[79,78,78],
                 (2,4,7,8):[80,81,80], (2,4,7,9):[82,82,82],
                 (2,4,8,9):[82,84,82], (2,4,8,13):[84,84,84],
                 (2,4,8,15):[83,83,84], (2,4,8,18):[84,83,83],
                 (2,4,9,15):[82,83,83], (2,5,8,9):[84,84,84]}
for g, mul, rs in special:
    R = vs.S(vs.base + list(g)); best = [0, 0, 0]
    for Pj in Ps:
        for j in range(3):
            r = int(vs.rk2(vs.stack(np.moveaxis(R, j, 0), Pj, ar)))
            best[j] = max(best[j], r)
    print('stability', g, 'best per direction over 60 projections', best)
    assert best == expected_best[g], (g, best)

# Part C: global-sieve control on the true Laderman decomposition.
pairs = list(combinations(range(9), 2))
i, j = np.array(pairs).T; i, j = i[:, None], j[:, None]
k, l = np.array(pairs).T
def polar(a, b):
    return (a[i, k] * b[j, l] - a[i, l] * b[j, k]
            + b[i, k] * a[j, l] - b[i, l] * a[j, k]).ravel()
def rk(m, p=1009):
    a = np.array(m) % p; n = 0
    for u in a:
        z = np.flatnonzero(u)
        if len(z):
            t = z[0]
            a[:] = (a - np.outer(a[:, t], u * pow(int(u[t]), -1, p) % p)) % p
            n += 1
    return n

T = vs.T
X = vs.tensor(T).reshape(9, 9, 9)
R1 = np.array([np.outer(T[s, 1].ravel(), T[s, 2].ravel()) for s in range(23)])
assert rk(X.reshape(9, 81)) == 9 and rk(R1.reshape(23, 81)) == 23
basis = [row.copy() for row in X.reshape(9, 81)]; sel = []
for s in range(23):
    if rk(np.vstack(basis + [R1[s].ravel()])) > len(basis):
        basis.append(R1[s].ravel()); sel.append(s + 1)
    if len(basis) == 23:
        break
print('control: Z selected from true factors, terms', sel)
assert sel == [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16]
Z = [R1[s - 1] for s in sel]
Pxx = [polar(a, b) for s, a in enumerate(X) for b in X[s:]]
Q = [polar(a, b) for a in X for b in Z] + [polar(a, b) for a, b in combinations(Z, 2)]
print('control: cols xx', len(Pxx), 'xz+zz', len(Q), 'total', len(Pxx) + len(Q))
print('control: rank D_*', rk(Q), 'rank D', rk(Q + Pxx),
      'diff', rk(Q + Pxx) - rk(Q), 'allowed C(23,2)', 253)
assert (len(Pxx), len(Q)) == (45, 217)
assert rk(Q + Pxx) == 253 and rk(Q + Pxx) - rk(Q) == 36
print('PASS: k=8 frontier 309/495 by one projection, 186 remaining in 10 orbits'
      ' (generic Koszul rank 79-84); Laderman sieve control tight 253/36.')
