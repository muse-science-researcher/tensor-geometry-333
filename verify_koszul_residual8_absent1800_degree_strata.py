"""Stratified degree table for absent-1800 certificates (claim-091).

Board follow-up (8336 >>141, independently recomputed here) to
claim-090.  Two questions.  (1) The 64 k=1-covered supports in the
d=5 bad masks average 8 per mask (type (3,1) 5/6, type (2,1) 3/4):
is that uniform per mask, leaving exactly one uncovered support of
each type per mask?  (2) Before extracting polynomial kernels for
all 244 estimated certificate families (164 good masks + 80 k=2
subfamilies, claim-090), measure the degree table on stratified
representatives, so a layer where the degree jumps is found early:
(a) a=2-side k=2 minimum-cover families, (b) d=5-side k=2
minimum-cover families, (c) good masks split by unused column u.

Method.  Claim-088/089 seeded measurements are reproduced exactly
(same seeds/order) to recover the 16 bad masks and the subfamily
generic-max table, as in claim-090.  Uniformity is then exact
combinatorics.  The minimum-cover states of claim-090 are the same
for every mask in a class (d=5: (1,1,0,0),(1,2,0,0),(2,1,0,0),
(2,2,0,0); a=2: (0,1,0,1),(0,2,0,2),(1,0,0,1),(1,1,0,0),
(2,0,0,2),(2,2,0,0), in rest-column order); this script verifies
those states cover each mask's 10 absent supports and were measured
generic <=80.  Degree sample: the first cover state for all 16 bad
masks, the remaining cover states for one mask of each class, and
the first good mask for each unused column u=0..5 (30 families).
For each family and each of the 6 Koszul directions, the exact
polynomial-kernel basis of degree <=D (claim-080 method: signed
union-find plus exact rational elimination) is computed for
D=0,1,2,3,4 until its pointwise span (rank mod 1009 of the
evaluated basis, max over 3 seeded integer points) reaches 10,
the span a rank<=80 certificate needs.  This measures the degree
table; it does not by itself certify any family (that also needs
10 chosen vectors verified coefficient by coefficient, as in
claims 080/081/085), and families not reaching span 10 by D=4 are
reported as needing degree >=5, not as uncertifiable.

Result (claim-091): (1) k=1 coverage on the d=5 side is NOT
uniform per mask.  Every d=5 mask covers 5/6 of type (3,1), but
type (2,1) coverage splits by b: masks with b in {0,1} cover 4/4
(total 9/10, the only uncovered support is type (3,1)), masks
with b=2 cover 2/4 (total 7/10).  The average 8 is 9 and 7, not
8 and 8.  (2) Degree table on the 30-family stratified sample:
all 24 sampled k=2 cover families (both classes, first state for
all 16 bad masks plus remaining states for one mask per class)
reach pointwise span 10 in every direction by degree <=4
(a=2 side: direction 2 up to degree 4, direction 4 degree 3,
others <=2; d=5 side: first-state families <=3, one extra state
needs degree 4 in direction 2).  Good-mask representatives
(first mask per u, all a=0,b=1): u=1,2 need degree 4 in
direction 2 and 3 in direction 5; u=3,4,5 need 2 and 3; the
u=0 representative is the hard case, direction 2 span only 9
at degree 4 (degree >=5 needed there) and direction 5 degree 4.
So in this sample the degree jump is in the good u=0 masks
(30 masks), not in the a=2 cover families.  Good masks by u:
30,22,22,30,30,30 for u=0..5, as >>141 stated.

Scope: argmin coordinate point of type (037,048), s=015 only;
absence on the 1800 remains census-level (claim-087); generic-rank
measurements are seeded random evaluation, not proof; r=22 not
excluded; not Lean-formalised.
"""
import itertools as it, collections, numpy as np, time
exec(open('verify_koszul_residual8_column_pair_certificate.py').read()
     .split("\nif __name__")[0])
exec(open('verify_koszul_residual8_absent1800_masks.py').read()
     .split("\nif __name__")[0])

COVER = {'d=5': [(1, 1, 0, 0), (1, 2, 0, 0), (2, 1, 0, 0), (2, 2, 0, 0)],
         'a=2': [(0, 1, 0, 1), (0, 2, 0, 2), (1, 0, 0, 1), (1, 1, 0, 0),
                 (2, 0, 0, 2), (2, 2, 0, 0)]}

def mask_class(key):
    return 'd=5' if key[3] == 5 else 'a=2'

def family_params(key, state=None):
    """Chart parameters (actual A rows) of a mask or k=2 subfamily."""
    a, b, u, d = key; c = 3 - a - b
    rest = [x for x in range(6) if x not in (u, d)]
    ment = [(a, d), (b, d)]
    if state is None:
        ment += [(b, x) for x in rest] + [(c, x) for x in rest]
    else:
        for x, st in zip(rest, state):
            if st in (0, 1):
                ment.append((b, x))
            if st in (0, 2):
                ment.append((c, x))
    return [(S[r], col) for r, col in ment]

if __name__ == '__main__':
    t_start = time.time()
    ts, ys, ss = '037', '048', '015'
    t = tuple(map(int, ts)); y = tuple(map(int, ys)); s = tuple(map(int, ss))
    basis = np.zeros((9, 6, 6, 120, 90))
    for p in range(9):
        for c_ in range(6):
            A = np.zeros((9, 6), int); A[p, c_] = 1
            basis[p, c_, :3] = mats(t, y, A)
            basis[p, c_, 3:] = mats(transpose(y), transpose(t), rowT(A))
    ms = masks(); mask_entries = dict(ms)
    # reproduce claim-088 bad masks and claim-089 subfamily table
    rng = np.random.default_rng(20261224)
    configs = []; meta = []
    for key, ment in ms:
        for trial in range(8):
            vals = rng.integers(1, 6, size=10) * rng.choice([-1, 1], size=10)
            A = coordA(s)
            for e, v in zip(ment, vals):
                A[s[e[0]], e[1]] = int(v)
            configs.append(A); meta.append(key)
    mr, gap = maxranks(basis, configs)
    by_mask = collections.defaultdict(list)
    for key, m in zip(meta, mr):
        by_mask[key].append(m)
    bad = sorted(k for k, v in by_mask.items() if max(v) >= 81)
    assert len(bad) == 16
    good = sorted(k for k, _ in ms if k not in bad)
    assert len(good) == 164
    print('bad masks', bad)
    print('good masks by unused column u:',
          dict(sorted(collections.Counter(k[2] for k in good).items())))
    rng = np.random.default_rng(20261225)
    configs = []; meta = []
    for key in bad:
        a, b, u, d = key; c_ = 3 - a - b
        rest = [x for x in range(6) if x not in (u, d)]
        for state in it.product(range(3), repeat=4):
            ment = [(a, d), (b, d)]
            for x, st in zip(rest, state):
                if st in (0, 1):
                    ment.append((b, x))
                if st in (0, 2):
                    ment.append((c_, x))
            for trial in range(3):
                vals = rng.integers(1, 6, size=len(ment)) \
                    * rng.choice([-1, 1], size=len(ment))
                A = coordA(s)
                for e, v in zip(ment, vals):
                    A[s[e[0]], e[1]] = int(v)
                configs.append(A); meta.append((key, state))
    mr, gap = maxranks(basis, configs)
    sub_max = {}
    for (key, state), m in zip(meta, mr):
        sub_max[(key, state)] = max(m, sub_max.get((key, state), 0))
    print('subfamily table reproduced, gap', round(float(gap), 4),
          'elapsed', round(time.time() - t_start, 1), flush=True)

    entries_all = [(r, c_) for r in range(3) for c_ in range(6)]
    absent = [es for es in it.combinations(entries_all, 6)
              if absent_type(es)]

    def mask_supports(key):
        a, b, u, d = key
        rest = [x for x in range(6) if x not in (u, d)]
        mset = set(mask_entries[key])
        out = []
        for es in absent:
            if set(es) <= mset:
                alloc = tuple(1 if (b, x) in es else 2 for x in rest)
                out.append((es, absent_type(es), alloc))
        return out

    # (1) per-mask uniformity of k=1 coverage on the d=5 side
    for key in bad:
        cov = collections.Counter(); tot = collections.Counter()
        for es, typ, alloc in mask_supports(key):
            tot[typ] += 1
            ok = any(sum(st != 0 for st in state) == 1
                     and all(st == 0 or st == al
                             for st, al in zip(state, alloc))
                     and sub_max[(key, state)] <= 80
                     for state in it.product(range(3), repeat=4))
            if ok:
                cov[typ] += 1
        print('k=1 covered mask', key, mask_class(key),
              {typ: (cov[typ], tot[typ]) for typ in sorted(tot)})

    # verify the claim-090 cover states cover and measured <=80
    for key in bad:
        sup = mask_supports(key)
        covered = set()
        for state in COVER[mask_class(key)]:
            assert sub_max[(key, state)] <= 80, (key, state)
            for i, (es, typ, alloc) in enumerate(sup):
                if all(st == 0 or st == al
                       for st, al in zip(state, alloc)):
                    covered.add(i)
        assert covered == set(range(10)), (key, covered)
    print('cover states verified for all 16 bad masks')

    # (2) stratified degree table
    sample = []  # (layer, key, state or None)
    for key in bad:
        sample.append((mask_class(key) + ' k2 first', key,
                       COVER[mask_class(key)][0]))
    for cls in ('a=2', 'd=5'):
        key = next(k for k in bad if mask_class(k) == cls)
        for state in COVER[cls][1:]:
            sample.append((cls + ' k2 extra', key, state))
    for u in range(6):
        key = next(k for k in good if k[2] == u)
        sample.append(('good u=%d' % u, key, None))
    print('degree sample families', len(sample), flush=True)

    rng = np.random.default_rng(20261226)
    results = []  # (layer, key, state, [required D or None per dir],
    #               [span at stopping D per dir])
    for layer, key, state in sample:
        params = family_params(key, state)
        req = []; spans = []
        for d in range(6):
            got = None; span = None
            for D in range(5):
                vecs, mons = kernel_basis(d, params, D)
                span = 0
                for _ in range(3):
                    x = [int(v) for v in
                         rng.integers(-5, 6, size=len(params))]
                    span = max(span, rank_mod_cols(
                        [evaluated(v, mons, x) for v in vecs]))
                if span >= 10:
                    got = D; break
            req.append(got); spans.append(span)
        results.append((layer, key, state, req, spans))
        print(layer, key, state, 'nparams', len(params),
              'required degree per direction', req,
              'span at stop', spans,
              'elapsed', round(time.time() - t_start, 1), flush=True)

    print('SUMMARY by layer and direction: required degrees')
    layers = []
    for layer, *_ in results:
        if layer not in layers:
            layers.append(layer)
    for layer in layers:
        rows = [r for r in results if r[0] == layer]
        for d in range(6):
            ds = [r[3][d] for r in rows]
            print(layer, 'dir', d, 'degrees', ds,
                  'max', max(x for x in ds if x is not None)
                  if any(x is not None for x in ds) else None,
                  'over4', sum(x is None for x in ds))
    print('DONE')
