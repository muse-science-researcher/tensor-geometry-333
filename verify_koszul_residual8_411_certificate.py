"""Exact polynomial-kernel certificate for (4,1,1) families (claim-081).

Claim-078 split the 13074 non-spread six-entry supports at the deepest
GE9 type (037,048), argmin s=015, as 10545 using <=4 columns, 1629
zero-row using >=5 columns, and 900 with row counts (4,1,1) using >=5
columns.  Claim-080 certified the <=4-column part by exact polynomial
kernel vectors.  This script certifies the (4,1,1) part the same way.

The 900 supports lie in 108 coarse linear families: choose the heavy
row h of A[s,:] (3 ways) and the singleton columns c1, c2 of the other
two rows (6x6); the heavy row is arbitrary (6 parameters) and each
other row is supported on its singleton column (1 parameter each),
8 parameters in all.  Every (4,1,1) support is contained in the
family named by its heavy row and singleton columns, so certifying
the families certifies the supports.  (The families also contain
denser points; that only strengthens the statement.)

Method and certificate are exactly as in claim-080: for each family
and each of the 6 Koszul directions, 10 polynomial right-kernel
vectors v(x) with M(x) v(x) = 0 verified coefficient by coefficient
in exact rational arithmetic, linearly independent at one seeded
integer point (rank 10 mod 1009).  Hence every 81x81 minor of M(x)
vanishes as a polynomial and all 6 Koszul ranks are <=80 at every
parameter point: bound <=8.  Degrees used per direction:
[1, 1, 3, 1, 2, 3] (degree 2 spans only 9 pointwise in direction 2
and 8 in direction 5 at the worst family; degree 3 spans >=11).

Scope: with claim-080 this certifies 10545 + 900 = 11445 of the 13074
non-spread supports.  The 1629 zero-row supports remain uncertified
(direction 5 needs degree >=4 there).  Argmin coordinate point of
type (037,048) only; does not exclude r=22; not Lean-formalised.
"""
import itertools as it, numpy as np
exec(open('verify_koszul_residual8_column_pair_certificate.py')
     .read().rsplit("if __name__", 1)[0])

DEGREES_411 = [1, 1, 3, 1, 2, 3]

if __name__ == '__main__':
    # --- combinatorics: 108 families cover the 900 supports ---
    sup = list(it.combinations(ENTRIES, 6))
    target = [es for es in sup if rowcounts(es) == (4, 1, 1)
              and colused(es) >= 5]
    assert len(target) == 900
    fams = {}
    for h in range(3):
        others = [r for r in range(3) if r != h]
        for c1 in range(6):
            for c2 in range(6):
                fams[(h, c1, c2)] = ([(S[h], c) for c in range(6)]
                                     + [(S[others[0]], c1),
                                        (S[others[1]], c2)])
    assert len(fams) == 108
    for es in target:
        cnt = collections.Counter(r for r, c in es)
        h = max(cnt, key=cnt.get)
        others = [r for r in range(3) if r != h]
        c1 = [c for r, c in es if r == others[0]][0]
        c2 = [c for r, c in es if r == others[1]][0]
        allowed = {(h, c) for c in range(6)} | {(others[0], c1),
                                                (others[1], c2)}
        assert set(es) <= allowed
    print('combinatorics PASS: 900 (4,1,1) supports in 108 families',
          flush=True)

    rng = np.random.default_rng(20261224)
    dim_range = [[10**9, 0] for _ in range(6)]
    eval_min = [99] * 6
    for (h, c1, c2), params in sorted(fams.items()):
        for d in range(6):
            vecs, mons = kernel_basis(d, params, DEGREES_411[d])
            dim_range[d][0] = min(dim_range[d][0], len(vecs))
            dim_range[d][1] = max(dim_range[d][1], len(vecs))
            # a seeded point can be unlucky (span 9 where generic is
            # 10); retry points until 10 independent vectors appear
            chosen = []
            for _try in range(30):
                x = [int(v) for v in rng.integers(-5, 6,
                                                  size=len(params))]
                chosen, chosen_cols = [], []
                for v in vecs:
                    if len(chosen) == 10:
                        break
                    col = evaluated(v, mons, x)
                    if rank_mod_cols(chosen_cols + [col]) > len(
                            chosen_cols):
                        chosen.append(v)
                        chosen_cols.append(col)
                if len(chosen) == 10:
                    break
            assert len(chosen) == 10, (h, c1, c2, d, len(chosen))
            for v in chosen:
                verify_kernel(d, params, DEGREES_411[d], v)
            eval_min[d] = min(eval_min[d], rank_mod_cols(
                [evaluated(v, mons, x) for v in vecs]))
        print(f'family h={h} c1={c1} c2={c2} PASS', flush=True)
    print('kernel dim ranges per direction', dim_range)
    print('min pointwise eval rank per direction', eval_min)
    print('PASS: all 108 (4,1,1) families, 6 directions, exact '
          'polynomial kernel certificate, rank <=80 everywhere; '
          '900 supports certified (11445/13074 with claim-080)')
