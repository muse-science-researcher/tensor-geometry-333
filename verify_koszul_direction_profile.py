#!/usr/bin/env python3
"""Why fixed-image-line in the middle works (claim-041).

Claim-040 found that (generic, fixed-image-line, Y) reaches
Koszul bound 8 for mildly special Y, while the reverse order
(generic, Y, fixed-image-line) almost never does.  This script
measures the mechanism direction by direction.  p2 below lists
the p=2 Koszul ranks for wedge factor 0, 1, 2 (in that order);
bound 8 needs every entry <= 80, generic is [90, 90, 90].

Result (mod 1000003, seeded representatives as in claim-039,
identical on a second draw):

  * One special factor in the middle, (generic, X, generic):
    almost every family drops nothing ([90, 90, 90]).
    strict-upper drops all three directions to 87; two-rows /
    two-cols / fixed-kernel drop one direction to 87.
    fixed-image-line is the outlier: [90, 78, 78] -- it alone
    pre-drops two directions below the 80 threshold, leaving
    only the wedge-over-predecessor direction (wedge factor 0)
    at 90.  The same holds for a generic image line
    {u v^T}, v = (1,2,3) or (2,-1,5), in any slot: the
    bottleneck is always the wedge over the cyclically
    preceding factor, the other two directions are exactly 78
    with generic partners.
  * Hence (generic, fixed-image-line, Y): direction 2 is 78
    for every one of the 16 families Y, direction 1 is in
    {60, 72, 78}, and only direction 0 varies, in {70, 80, 90}.
    Bound 8 is exactly "Y drops direction 0 to <= 80", which
    mildly special Y does (80, kernel dimension 10) and
    diag / fixed-image-line do further (70).
  * Reverse order (generic, Y, fixed-image-line): direction 2
    is again pre-dropped (72 or 78), but now the bottleneck
    is direction 1
    (wedge over Y itself), which stays in [84, 90] except for
    Y = strict-upper (76) and Y = fixed-image-line (60).
    That is the chirality of claim-040 at direction level:
    a fixed-image-line factor cannot drop the wedge over its
    predecessor, so it must sit cyclically after the generic
    factor, not after Y.
  * The two pre-dropped directions are not an artefact of
    generic partners: with fixed-image-line in the middle,
    directions 1 and 2 are <= 78 over all 16x16 family pairs
    (S, U) and over all 84x84 coordinate pairs (S, U)
    (maxima [90, 78, 78] and [84, 78, 78]).
  * Structural input: the quotient by a fixed-image-line
    plane {u v^T} is K^3 (j-index) tensor K^3/span(v), and
    contraction of the residual tensor with a decomposable
    functional beta (x) phi of that quotient's dual
    (phi(v) = 0) is a sum of 3 rank-1 terms over the shared
    index i, hence has rank <= 3 (checked on basis and random
    decomposable contractions).  Proving the <= 78 Koszul
    bound from this tensor-product structure is left open;
    the bound itself here is computational.

Necessary-condition exploration only; does not exclude r = 22.
Not Lean-formalised.  Runtime ~2 minutes (coordinate census).
"""
import itertools
import random

import verify_koszul_families as vk
import verify_koszul_mixed_pairs as vm
from verify_hitting_koszul import P, annihilator, rank_mod, residual

# (generic, X, generic) p2 profiles, claim-039 families.
SINGLE_MIDDLE = {
    'generic': [90, 90, 90],
    'skew': [90, 90, 90],
    'diag': [90, 90, 90],
    'strict-upper': [87, 87, 87],
    'upper-tri-generic': [90, 90, 90],
    'two-rows-generic': [87, 90, 90],
    'two-cols-generic': [90, 87, 90],
    'fixed-image-line': [90, 78, 78],
    'fixed-kernel-generic': [90, 87, 90],
    'symmetric-generic': [90, 90, 90],
    'traceless-generic': [90, 90, 90],
    'circulant': [90, 90, 90],
    'poly-nilpotent': [90, 90, 90],
    'det-tangent-generic': [90, 90, 90],
    'contains-E00-generic': [90, 90, 90],
    'zero-diag-generic': [90, 90, 90],
}


def p2_of(trip):
    T = residual(*[annihilator(b) for b in trip])
    return vk.koszul_bound(T)[1]


def p2_only(T):
    out = []
    for order in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        U = [[[0] * 6 for _ in range(6)] for _ in range(6)]
        for a in range(6):
            for b in range(6):
                for c in range(6):
                    idx = (a, b, c)
                    U[idx[order[0]]][idx[order[1]]][idx[order[2]]] = \
                        T[a][b][c]
        out.append(vk.koszul_rank_p(U, 2))
    return out


def check_draw(fams):
    gen = fams['generic']
    fix = fams['fixed-image-line']
    for name, b in fams.items():
        got = p2_of((gen, b, gen))
        assert got == SINGLE_MIDDLE[name], (name, got)
    # Fixed-image-line position: bottleneck = wedge over the
    # cyclically preceding factor, other directions exactly 78.
    for v in [(1, 0, 0), (1, 2, 3), (2, -1, 5)]:
        X = fix if v == (1, 0, 0) else vm.fixed_line(v)
        assert p2_of((X, gen, gen)) == [78, 78, 90]
        assert p2_of((gen, X, gen)) == [90, 78, 78]
        assert p2_of((gen, gen, X)) == [78, 90, 78]
    # Middle slot: only direction 0 varies with Y.
    for name, b in fams.items():
        p2 = p2_of((gen, fix, b))
        assert p2[2] == 78 and p2[1] in (60, 72, 78), (name, p2)
        assert p2[0] in (70, 80, 90), (name, p2)
    # Reverse slot: bottleneck is direction 1 (wedge over Y).
    for name, b in fams.items():
        p2 = p2_of((gen, b, fix))
        assert p2[2] in (72, 78), (name, p2)
        if name == 'strict-upper':
            assert p2[1] == 76, p2
        elif name == 'fixed-image-line':
            assert p2[1] == 60, p2
        else:
            assert 84 <= p2[1] <= 90, (name, p2)


def main():
    fams = vk.families()
    check_draw(fams)
    print('single-special direction profiles and fixed-line '
          'position table match (draw 1)')
    check_draw(vk.families())
    print('identical on second draw')

    gen = fams['generic']
    fix = fams['fixed-image-line']
    # Directions 1, 2 <= 78 for arbitrary partners: family pairs.
    mx = [0, 0, 0]
    for sb in fams.values():
        for ub in fams.values():
            p2 = p2_of((sb, fix, ub))
            mx = [max(m, x) for m, x in zip(mx, p2)]
    assert mx == [90, 78, 78], mx
    print('max over 16x16 family pairs (S, U), fixed middle:', mx)
    # Coordinate pairs.
    cells = [(i, j) for i in range(3) for j in range(3)]
    ann_fix = annihilator(fix)
    mx = [0, 0, 0]
    for S in itertools.combinations(cells, 3):
        ann_s = annihilator(vk.B([vk.E(i, j) for i, j in S]))
        for U in itertools.combinations(cells, 3):
            ann_u = annihilator(vk.B([vk.E(i, j) for i, j in U]))
            p2 = p2_only(residual(ann_s, ann_fix, ann_u))
            mx = [max(m, x) for m, x in zip(mx, p2)]
    assert mx == [84, 78, 78], mx
    print('max over 84x84 coordinate pairs (S, U), fixed middle:',
          mx)

    # Decomposable contractions along the fixed factor have
    # rank <= 3: quotient coordinates are (j, k), k = 1, 2
    # (v = e0), a decomposable functional is beta_j * phi_k
    # with phi_0 = 0, and the contraction is
    # sum_i (sum_j beta_j a_ij) (x) (sum_k phi_k c_ki).
    T = residual(annihilator(gen), ann_fix, annihilator(gen))
    # Basis slices: free cells in order (0,1),(0,2),(1,1),(1,2),
    # (2,1),(2,2).
    for s in range(6):
        M = [[T[a][s][c] for c in range(6)] for a in range(6)]
        assert rank_mod(M) == 3, s
    rng = random.Random(20261221)
    for _ in range(50):
        beta = [rng.randrange(P) for _ in range(3)]
        phi = [rng.randrange(P) for _ in range(2)]
        # Functional on quotient coords (j, k), k = 1, 2:
        w = [beta[j] * phi[k - 1] % P
             for j in range(3) for k in (1, 2)]
        M = [[sum(w[s] * T[a][s][c] for s in range(6)) % P
              for c in range(6)] for a in range(6)]
        assert rank_mod(M) <= 3
    print('decomposable contractions along fixed factor: '
          'rank <= 3 (basis slices exactly 3, 50 random)')
    print('PASS')


if __name__ == '__main__':
    main()
