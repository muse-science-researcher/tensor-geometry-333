"""Exact polynomial-kernel certificate for zero-row families (claim-085).

Claim-078 split the 13074 non-spread six-entry supports at the deepest
GE9 type (037,048), argmin s=015, into 10545 using <=4 columns
(certified by claim-080), 900 of row-count type (4,1,1) using >=5
columns (certified by claim-081), and 1629 with a zero row using >=5
columns.  The zero-row supports lie in 3 linear families (one killed
row of A[s,:] identically zero, the other 2x6 block arbitrary, 12
parameters).  This script certifies Koszul rank <=80 for *every*
parameter point of every zero-row family, in all 6 directions, by
exact polynomial kernel vectors, closing the non-spread identical
vanishing at the argmin point: all 13074 non-spread supports have
bound <=8 for all values on the support.

Method as in claim-080: M(x) affine-linear (120x90), polynomial
right-kernel vectors v(x) of degree <=D from the sparse coefficient
system (signed union-find plus exact rational elimination), 10 vectors
verified coefficient by coefficient in exact rational arithmetic and
checked linearly independent at one seeded integer point (rank 10 mod
1009).  Independence at one point forces every 81x81 minor of M(x) to
vanish identically, so rank <=80 on the whole family.

Degree table.  Pointwise span of the degree<=D polynomial kernel
(two seeded points agree except where noted), measured exactly:
zero row 0 or 1, direction 5: D=0,1,2,3,4 spans 0,2,2,8,13 -- the
jump at D=3 and D=4 is what makes the certificate possible;
direction 2: 0,1,8,10 (D=3, one seed gave 9), 11 at D=4.
Zero row 5, direction 5: 0,6,7,12; direction 2: 1,6,13.
All other directions already span >=10 at D=0 or D=1.
Degrees used: zero rows 0,1: [0,0,3,1,0,4]; zero row 5: [0,0,2,0,0,3].

Scope: argmin coordinate point of type (037,048) only; the statement
is about six-entry perturbations of that point, not about other
coordinate points or general S.  Does not exclude r=22; not
Lean-formalised.
"""
import itertools as it, numpy as np, collections
from fractions import Fraction
exec(open('verify_koszul_residual8_column_pair_certificate.py').read()
     .split("\nif __name__")[0])

DEGREES = {0: [0, 0, 3, 1, 0, 4], 1: [0, 0, 3, 1, 0, 4],
           5: [0, 0, 2, 0, 0, 3]}

if __name__ == '__main__':
    rng = np.random.default_rng(20261224)
    for zr in S:
        params = [(r, c) for r in S if r != zr for c in range(6)]
        dims = []; spans = []
        for d in range(6):
            D = DEGREES[zr][d]
            vecs, mons = kernel_basis(d, params, D)
            dims.append(len(vecs))
            chosen = []
            for _try in range(50):
                x = [int(v) for v in rng.integers(-5, 6, size=len(params))]
                cols = [evaluated(v, mons, x) for v in vecs]
                spans_d = rank_mod_cols(cols)
                chosen = []; chosen_cols = []
                for v, col in zip(vecs, cols):
                    if len(chosen) == 10: break
                    if rank_mod_cols(chosen_cols + [col]) > len(chosen_cols):
                        chosen.append(v); chosen_cols.append(col)
                if len(chosen) == 10: break
            assert len(chosen) == 10, (zr, d, len(chosen))
            for v in chosen:
                verify_kernel(d, params, D, v)
            spans.append(spans_d)
        print('zero row', zr, 'degrees', DEGREES[zr], 'kernel dims', dims,
              'pointwise spans', spans, 'certificate PASS', flush=True)
    print('ALL 3 ZERO-ROW FAMILIES CERTIFIED rank<=80 in all 6 directions')
    print('Non-spread supports at argmin point: 10545 (claim-080) + '
          '900 (claim-081) + 1629 (claim-085) = 13074, all bound<=8 '
          'for all values on the support')
    print('DONE')
