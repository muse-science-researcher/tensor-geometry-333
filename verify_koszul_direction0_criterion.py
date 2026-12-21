#!/usr/bin/env python3
"""Direction-0 criterion for a fixed-image-line middle factor
(claim-044).

Claims 041-043: with the middle factor T fixed-image-line
(here the plane of matrices supported in column 0, as in
verify_koszul_families), p=2 Koszul directions 1 and 2 are
<= 78 for all partners, and only direction 0 (wedge over the
first factor S) can stay at 90.  Claim-040 measured that
(generic, T, Y) reaches Koszul bound 8 exactly for mildly
special Y.  This script identifies the condition on Y.

Let R = {matrices supported in rows 1 and 2} (6-dimensional;
rows complementary to the fixed column index 0) and
m(Y) = dim(Y cap R).  Measured, for generic S (open
condition, random draws below) and T as above, mod 1000003:

  * direction-0 p=2 rank is 90 if m = 0, 80 if m = 1, and
    70 if m = 2 with dim(Y cap row_k) <= 1 for k = 1, 2.
    In particular rank <= 80 iff Y cap R != 0, a single
    Schubert condition.  This explains claim-040's list:
    skew / two-cols / fixed-kernel / zero-diag-generic have
    m = 1 (rank 80), diag / fixed-image-line have m = 2
    split 1+1 (rank 70), strict-upper has m = 1 (its E12),
    and every bound-9 family has m = 0.
  * Concentrated intersections drop further / differently:
    m = 2 inside one row gives 64, m = 3 generic inside R
    gives 57, m = 3 split 2+1 gives 54, Y = one full row
    gives 45.  So 90 - 10m holds only in the non-concentrated
    range above.
  * For the 16 families the full Koszul bound of
    (generic, T, Y) is 8 iff m(Y) >= 1 (directions 1, 2 are
    already <= 78 by claim-043; p=3 checked in the bound).

Mechanism (part proof, part measured): direction 0 splits
into k = 1, 2 sectors (B = J (x) K', k the row index of Y).
Sector k maps (alpha_j) in (Lambda^2 A)^3, A = M_3/S, to
sum_i (sum_j [E_ij] wedge alpha_j) (x) [E_ki] in
Lambda^3 A (x) C, C = M_3/Y.  Writing Psi for the map
(alpha_j) -> (sum_j [E_ij] wedge alpha_j)_i in
Lambda^3 A (x) K^3 and rho_k: K^3 -> C, e_i -> [E_ki], the
combined direction-0 map is (Psi, Psi) followed by
id (x) rho with rho = (rho_1, rho_2): K^6 -> C.  By duality
dim ker rho = dim(Y cap R) = m (ker rho^* is the
row-0-supported functionals annihilating Y).  Hence the
kernel of direction 0 is
Im(Psi (+) Psi) cap (Lambda^3 A (x) ker rho), and the
measured statement is that this intersection has dimension
10m for m <= 2 when ker rho is not concentrated in one
summand (generic S).  Proving that intersection dimension
from Psi's structure is open; the criterion itself here is
computational.  For special S it fails (e.g. S = diag,
Y = generic gives direction-0 rank 84, not 90), so
genericity of S is essential.

Necessary-condition exploration only; does not exclude
r = 22.  Not Lean-formalised.
"""
import itertools
import random

import verify_koszul_families as vk
from verify_hitting_koszul import P, annihilator, rank_mod, residual
from verify_koszul_78_decomposition import koszul_matrix

R_CELLS = [(k, i) for k in (1, 2) for i in range(3)]


def rk(rows):
    return rank_mod([r[:] for r in rows]) if rows else 0


def inter_dim(U, cells):
    bas = []
    for (i, j) in cells:
        v = [0] * 9
        v[i * 3 + j] = 1
        bas.append(v)
    return 3 + len(bas) - rk(U + bas)


def stats(S, T, Y):
    Tres = residual(annihilator(S), annihilator(T),
                    annihilator(Y))
    M, _, _ = koszul_matrix(Tres, (0, 1, 2))
    return (rk(M), inter_dim(Y, R_CELLS),
            inter_dim(Y, [(1, i) for i in range(3)]),
            inter_dim(Y, [(2, i) for i in range(3)]))


# (direction-0 rank, m, dim Y cap row1, dim Y cap row2)
FAMILY_EXPECTED = {
    'generic': (90, 0, 0, 0),
    'skew': (80, 1, 0, 0),
    'diag': (70, 2, 1, 1),
    'strict-upper': (80, 1, 1, 0),
    'upper-tri-generic': (90, 0, 0, 0),
    'two-rows-generic': (90, 0, 0, 0),
    'two-cols-generic': (80, 1, 0, 0),
    'fixed-image-line': (70, 2, 1, 1),
    'fixed-kernel-generic': (80, 1, 0, 0),
    'symmetric-generic': (90, 0, 0, 0),
    'traceless-generic': (90, 0, 0, 0),
    'circulant': (90, 0, 0, 0),
    'poly-nilpotent': (90, 0, 0, 0),
    'det-tangent-generic': (90, 0, 0, 0),
    'contains-E00-generic': (90, 0, 0, 0),
    'zero-diag-generic': (80, 1, 0, 0),
}


def main():
    fams = vk.families()
    gen, fix = fams['generic'], fams['fixed-image-line']
    for name, b in fams.items():
        got = stats(gen, fix, b)
        assert got == FAMILY_EXPECTED[name], (name, got)
        Tres = residual(annihilator(gen), annihilator(fix),
                        annihilator(b))
        bound = vk.koszul_bound(Tres)[0]
        assert (bound == 8) == (got[1] >= 1), (name, bound, got)
    print('16 families: direction-0 rank 90/80/70 by '
          'm = dim(Y cap R) = 0/1/2; Koszul bound 8 iff m >= 1')

    # All 84 coordinate Y: rank <= 80 iff m >= 1, exact
    # values by intersection type.
    cells = [(i, j) for i in range(3) for j in range(3)]
    seen = {}
    for Y in itertools.combinations(cells, 3):
        b = vk.B([vk.E(i, j) for i, j in Y])
        r, m, r1, r2 = stats(gen, fix, b)
        assert (r <= 80) == (m >= 1), (Y, r, m)
        seen.setdefault((m, r1, r2), set()).add(r)
    assert seen == {(0, 0, 0): {90}, (1, 1, 0): {80},
                    (1, 0, 1): {80}, (2, 1, 1): {70},
                    (2, 2, 0): {64}, (2, 0, 2): {64},
                    (3, 2, 1): {54}, (3, 1, 2): {54},
                    (3, 3, 0): {45}, (3, 0, 3): {45}}, seen
    print('84 coordinate Y: rank by (m, row1, row2) type '
          'matches, rank <= 80 iff m >= 1')

    # Random S and Y with imposed intersection type.
    rng = random.Random(20261221)

    def randvec(support=None):
        v = [0] * 9
        for (i, j) in (support or cells):
            v[i * 3 + j] = rng.randrange(P)
        return v

    row = lambda k: [(k, i) for i in range(3)]
    cases = [('m0', lambda: [randvec() for _ in range(3)], 90),
             ('m1', lambda: [randvec(R_CELLS), randvec(),
                             randvec()], 80),
             ('m2mixed', lambda: [randvec(R_CELLS),
                                  randvec(R_CELLS),
                                  randvec()], 70),
             ('m2split', lambda: [randvec(row(1)),
                                  randvec(row(2)),
                                  randvec()], 70),
             ('m2row1', lambda: [randvec(row(1)),
                                 randvec(row(1)),
                                 randvec()], 64),
             ('m3inR', lambda: [randvec(R_CELLS) for _ in
                                range(3)], 57)]
    for name, make, expect in cases:
        done = 0
        while done < 6:
            Y = make()
            S = [randvec() for _ in range(3)]
            if rk(Y) < 3 or rk(S) < 3:
                continue
            r, m, r1, r2 = stats(S, fix, Y)
            assert r == expect, (name, r, m, r1, r2)
            done += 1
        print(f'random {name}: direction-0 rank {expect} '
              f'(6 draws, random S and Y)')

    # Genericity of S is essential.
    r, m, _, _ = stats(fams['diag'], fix, gen)
    assert (r, m) == (84, 0), (r, m)
    print('special S counterexample: S = diag, Y = generic '
          'gives rank 84 with m = 0')
    print('PASS')


if __name__ == '__main__':
    main()
