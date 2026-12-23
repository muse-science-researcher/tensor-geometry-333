"""Exact polynomial-kernel certificate for column-pair families (claim-080).

Claim-078 measured the 15 column-pair families at the deepest GE9 type
(037,048), argmin s=015 (2 untouched chart columns, arbitrary 3x4 block
of A[s,:]) by seeded random evaluation: generic max Koszul rank <=79.
That was evidence, not proof.  This script certifies rank <=80 for
*every* parameter point of every column-pair family, in all 6 Koszul
directions, by exact polynomial kernel vectors.

Method.  For a family with parameters x (the 12 free entries) and a
direction d, the Koszul matrix is affine-linear, M(x) = M0 + sum_k
x_k M_k (120x90).  A polynomial right-kernel vector v(x) of degree
<=D satisfies M(x) v(x) = 0 identically; expanding gives one sparse
linear system in the coefficients of v.  Almost every equation has
1 or 2 terms with coefficients +-1, so the system is solved exactly
by signed union-find (x = +-y, x = 0) plus exact rational elimination
on the few remaining equations.  Degrees used: D=1 in directions
0,1,2,3,5 and D=3 in direction 4 (degree 1 spans only 6 dimensions
pointwise there, degree 2 only 8-9, degree 3 the full 11).

Certificate.  For each family and direction the script selects 10
kernel vectors, verifies M(x) v(x) = 0 coefficient by coefficient in
exact rational arithmetic, and checks the 10 evaluated vectors are
linearly independent at one seeded integer point (rank 10 mod 1009,
hence over Q).  Independence at one point means some 10x10 minor of
the evaluated kernel matrix is a nonzero polynomial, so the vectors
are independent on a Zariski-open set, where rank M(x) <= 90-10 = 80.
Every 81x81 minor of M(x) therefore vanishes on that open set, hence
as a polynomial, hence at every parameter point.  So all 6 Koszul
ranks are <=80 on the whole family: bound <=8.

Scope: this certifies the 10545 six-entry supports using <=4 columns
(the column-pair part of claim-078's split of the 13074 non-spread
supports).  The 1629 zero-row and 900 row-count (4,1,1) supports are
not certified here (zero-row direction 5 needs degree >=4 polynomial
kernel vectors: degree 3 spans only 8 pointwise).  Argmin coordinate
point of type (037,048) only; does not exclude r=22; not
Lean-formalised.
"""
import itertools as it, numpy as np, collections
from fractions import Fraction
exec(open('verify_koszul_residual8_column_pair_families.py').read().split("if __name__")[0])
base = mats6(T, Y, coordA(S)); coef = {}
for r in S:
    for c in range(6):
        A = np.zeros((9, 6), int); A[r, c] = 1; coef[(r, c)] = mats6(T, Y, A)
DEGREE = [1, 1, 1, 1, 3, 1]

def monomials(n, D):
    out = []
    def rec(i, rem, cur):
        if i == n - 1:
            for e in range(rem + 1): out.append(tuple(cur + [e]))
            return
        for e in range(rem + 1): rec(i + 1, rem - e, cur + [e])
    rec(0, D, [])
    return [m for m in out if sum(m) <= D]

def blocks_for(e, midx, Ms, d):
    """(block index, matrix) pairs contributing to monomial e of M(x)v(x)."""
    blocks = []
    if e in midx: blocks.append((midx[e], base[d]))
    for k in range(len(Ms)):
        if e[k] > 0:
            f = list(e); f[k] -= 1; f = tuple(f)
            if f in midx: blocks.append((midx[f], Ms[k]))
    return blocks

def kernel_basis(d, params, D):
    n = len(params); Ms = [coef[p][d] for p in params]
    mons = monomials(n, D); midx = {m: i for i, m in enumerate(mons)}
    rows = []
    for e in monomials(n, D + 1):
        blocks = blocks_for(e, midx, Ms, d)
        for i in range(120):
            row = {}
            for bi, M in blocks:
                for j in np.nonzero(M[i])[0]:
                    key = bi * 90 + int(j); row[key] = row.get(key, 0) + int(M[i, j])
            row = {k: v for k, v in row.items() if v}
            if row: rows.append(row)
    N = len(mons) * 90
    parent = list(range(N)); sign = [1] * N
    def find(x):
        if parent[x] != x:
            r, s = find(parent[x]); parent[x] = r; sign[x] *= s
        return parent[x], sign[x]
    zero = set(); rest = []
    for row in rows:
        items = list(row.items())
        if len(items) == 1:
            zero.add(items[0][0])
        elif len(items) == 2 and abs(items[0][1]) == 1 and abs(items[1][1]) == 1:
            (x, a), (y, b) = items
            rx, sx = find(x); ry, sy = find(y); rel = -a * b
            if rx == ry:
                if sx != rel * sy: zero.add(x)
            else:
                parent[rx] = ry; sign[rx] = rel * sy * sx
        else:
            rest.append(row)
    roots = {}
    for x in range(N):
        r, s = find(x); roots.setdefault(r, []).append((x, s))
    zero_roots = {find(z)[0] for z in zero}
    free = [r for r in roots if r not in zero_roots]
    idx = {r: i for i, r in enumerate(free)}
    mat = []
    for row in rest:
        agg = collections.Counter()
        for x, a in row.items():
            r, s = find(x)
            if r in idx: agg[idx[r]] += a * s
        agg = {k: Fraction(v) for k, v in agg.items() if v}
        if agg: mat.append(agg)
    pivots = []; r0 = 0
    for col in range(len(free)):
        piv = next((i for i in range(r0, len(mat)) if mat[i].get(col)), None)
        if piv is None: continue
        mat[r0], mat[piv] = mat[piv], mat[r0]; pv = mat[r0][col]
        mat[r0] = {k: v / pv for k, v in mat[r0].items()}
        for i in range(len(mat)):
            if i != r0 and mat[i].get(col):
                f = mat[i][col]
                for k, v in mat[r0].items():
                    mat[i][k] = mat[i].get(k, Fraction(0)) - f * v
                mat[i] = {k: v for k, v in mat[i].items() if v}
        pivots.append(col); r0 += 1
        if r0 >= len(mat): break
    vecs = []
    for fv in [c for c in range(len(free)) if c not in set(pivots)]:
        comp = {fv: Fraction(1)}
        for i, col in enumerate(pivots):
            if mat[i].get(fv): comp[col] = -mat[i][fv]
        v = {}
        for ci, cv in comp.items():
            for x, s in roots[free[ci]]: v[x] = cv * s
        vecs.append(v)
    return vecs, mons

def verify_kernel(d, params, D, v):
    """Exact coefficient-wise check M(x) v(x) = 0."""
    n = len(params); Ms = [coef[p][d] for p in params]
    mons = monomials(n, D); midx = {m: i for i, m in enumerate(mons)}
    for e in monomials(n, D + 1):
        acc = [Fraction(0)] * 120
        for bi, M in blocks_for(e, midx, Ms, d):
            for key, val in v.items():
                b, j = divmod(key, 90)
                if b != bi: continue
                for i in np.nonzero(M[:, j])[0]:
                    acc[i] += int(M[i, j]) * val
        assert all(a == 0 for a in acc), (d, e)
    return True

def evaluated(v, mons, x, p=1009):
    col = [0] * 90
    for key, val in v.items():
        bi, j = divmod(key, 90); mon = 1
        for k, e in enumerate(mons[bi]):
            if e: mon *= x[k] ** e
        col[j] = (col[j] + val.numerator * pow(val.denominator, -1, p) % p * mon) % p
    return col

def rank_mod_cols(cols, p=1009):
    M = [[cols[t][j] for t in range(len(cols))] for j in range(90)]
    r = 0
    for c in range(len(cols)):
        piv = next((i for i in range(r, 90) if M[i][c] % p), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p); M[r] = [a * inv % p for a in M[r]]
        for i in range(90):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r

if __name__ == '__main__':
    rng = np.random.default_rng(20261224)
    for untouched in it.combinations(range(6), 2):
        cols = [c for c in range(6) if c not in untouched]
        params = [(r, c) for r in S for c in cols]
        x = [int(v) for v in rng.integers(-5, 6, size=len(params))]
        dims = []; evalranks = []
        for d in range(6):
            vecs, mons = kernel_basis(d, params, DEGREE[d])
            dims.append(len(vecs))
            # greedy selection of 10 pointwise-independent kernel vectors
            chosen = []; chosen_cols = []
            for v in vecs:
                if len(chosen) == 10: break
                col = evaluated(v, mons, x)
                if rank_mod_cols(chosen_cols + [col]) > len(chosen_cols):
                    chosen.append(v); chosen_cols.append(col)
            assert len(chosen) == 10, (untouched, d, len(chosen))
            for v in chosen:
                verify_kernel(d, params, DEGREE[d], v)
            evalranks.append(rank_mod_cols(
                [evaluated(v, mons, x) for v in vecs]))
        print('pair', untouched, 'kernel dims', dims,
              'pointwise spans', evalranks, 'certificate PASS', flush=True)
    print('ALL 15 COLUMN-PAIR FAMILIES CERTIFIED rank<=80 in all 6 directions')
    print('DONE')
