"""All 30 good u=0 masks, direction 2, degree 4 (claim-092).

Board follow-up (8336 >>143, independently recomputed here) to
claim-091, whose degree table used one representative good mask
per unused column u and found the u=0 representative short in
direction 2 (pointwise kernel span 9 at degree 4).  >>143 pointed
out that one representative does not show all 30 u=0 masks need
degree >=5, proposed stratifying the 30 by (a=2?, d=5?) --
counts 16/8/4/2 -- plus b=2, and asked for the representative's
span progression over degrees 0..4.  This script measures all 30
u=0 masks (every u=0 mask is good: good masks by u are
30,22,22,30,30,30, claim-091) in direction 2 at degree 4, exact
polynomial-kernel basis (claim-080 method) with pointwise span
mod 1009, max over 5 seeded integer points, and the progression
for the claim-091 representative (a,b,u,d)=(0,1,0,1).

Result (claim-092): 16 of the 30 reach span >=10 at degree 4 and
14 do not (span 8 or 9 at all 5 seeded points).  By the >>143
strata: a=2 masks (10, both d strata) all reach >=10, with span
14 when also d=5 (2 masks); a!=2, d=5 masks (4) all span 9;
a!=2, d!=5 masks (16) split 6 reach / 10 short.  The sharper
split is by b: every b=2 mask (10) is short (span 8 for
d in {1,2}, 9 for d in {3,4,5}), and among b!=2 masks the short
ones are exactly (0,1,0,1), (0,1,0,5), (1,0,0,2), (1,0,0,5).
So degree >=5 in direction 2 is needed for at most 14 of the 30
u=0 families, not all 30, and the a=2 layer needs none of it.
Representative (0,1,0,1) progression over degrees 0..4:
span 5,5,7,8,9 -- a gradual climb, not stuck early, so degree 5
reaching 10 is plausible but unmeasured: a direct degree-5
kernel_basis run for this family (3003 monomials) did not finish
within about 4.5 minutes and was stopped, so the degree-5 cost
itself needs a cheaper method (e.g. incremental basis reuse)
before the 14 short families are attempted.

Scope: argmin coordinate point of type (037,048), s=015 only;
pointwise span at seeded points is a measurement (span >=10 at a
point is exact for that point; span <=9 at 5 points does not
prove the generic span is <=9); absence on the 1800 remains
census-level (claim-087); r=22 not excluded; not Lean-formalised.
"""
import collections, numpy as np, time
exec(open('verify_koszul_residual8_column_pair_certificate.py').read()
     .split("\nif __name__")[0])
exec(open('verify_koszul_residual8_absent1800_masks.py').read()
     .split("\nif __name__")[0])

def family_params(key):
    a, b, u, d = key; c = 3 - a - b
    rest = [x for x in range(6) if x not in (u, d)]
    ment = [(a, d), (b, d)] + [(b, x) for x in rest] \
        + [(c, x) for x in rest]
    return [(S[r], col) for r, col in ment]

# measured max spans (5 seeded points, rng 20261227, mask order)
EXPECTED = {
    (0, 1, 0, 1): 9, (0, 1, 0, 2): 10, (0, 1, 0, 3): 10,
    (0, 1, 0, 4): 11, (0, 1, 0, 5): 9,
    (0, 2, 0, 1): 8, (0, 2, 0, 2): 8, (0, 2, 0, 3): 9,
    (0, 2, 0, 4): 9, (0, 2, 0, 5): 9,
    (1, 0, 0, 1): 10, (1, 0, 0, 2): 9, (1, 0, 0, 3): 11,
    (1, 0, 0, 4): 10, (1, 0, 0, 5): 9,
    (1, 2, 0, 1): 8, (1, 2, 0, 2): 8, (1, 2, 0, 3): 9,
    (1, 2, 0, 4): 9, (1, 2, 0, 5): 9,
    (2, 0, 0, 1): 10, (2, 0, 0, 2): 10, (2, 0, 0, 3): 10,
    (2, 0, 0, 4): 10, (2, 0, 0, 5): 14,
    (2, 1, 0, 1): 10, (2, 1, 0, 2): 10, (2, 1, 0, 3): 10,
    (2, 1, 0, 4): 10, (2, 1, 0, 5): 14,
}

if __name__ == '__main__':
    t_start = time.time()
    keys = [k for k, _ in masks() if k[2] == 0]
    assert len(keys) == 30 and set(keys) == set(EXPECTED)
    rng = np.random.default_rng(20261227)
    spans = {}
    for key in keys:
        params = family_params(key)
        vecs, mons = kernel_basis(2, params, 4)
        vals = []
        for _ in range(5):
            x = [int(v) for v in rng.integers(-5, 6, size=len(params))]
            vals.append(rank_mod_cols(
                [evaluated(v, mons, x) for v in vecs]))
        spans[key] = max(vals)
        print(key, 'basis', len(vecs), 'spans', vals,
              'elapsed', round(time.time() - t_start, 1), flush=True)
    assert spans == EXPECTED, spans
    short = sorted(k for k, v in spans.items() if v < 10)
    print('reach >=10:', 30 - len(short), 'short:', len(short), short)
    strata = collections.Counter()
    for k, v in spans.items():
        strata[((k[0] == 2), (k[3] == 5), v >= 10)] += 1
    print('strata (a=2, d=5, reaches):', dict(sorted(strata.items())))
    assert strata[(True, False, True)] == 8
    assert strata[(True, True, True)] == 2
    assert strata[(False, True, False)] == 4
    assert strata[(False, False, True)] == 6
    assert strata[(False, False, False)] == 10
    assert all(spans[k] < 10 for k in keys if k[1] == 2)
    assert [k for k in short if k[1] != 2] == \
        [(0, 1, 0, 1), (0, 1, 0, 5), (1, 0, 0, 2), (1, 0, 0, 5)]
    # representative progression, degrees 0..4
    rng = np.random.default_rng(20261228)
    params = family_params((0, 1, 0, 1))
    prog = []
    for D in range(5):
        vecs, mons = kernel_basis(2, params, D)
        vals = []
        for _ in range(5):
            x = [int(v) for v in rng.integers(-5, 6, size=len(params))]
            vals.append(rank_mod_cols(
                [evaluated(v, mons, x) for v in vecs]))
        prog.append(max(vals))
        print('representative degree', D, 'basis', len(vecs),
              'spans', vals, flush=True)
    assert prog == [5, 5, 7, 8, 9], prog
    print('SUMMARY u=0 direction2 degree4: 16 reach span>=10, '
          '14 short (all b=2 masks plus 4 named); a=2 layer all '
          'reach; representative progression 5,5,7,8,9')
    print('DONE')
