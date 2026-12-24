"""Minimum k=2 cover of the bad-mask absent supports (claim-090).

Board follow-up (8336 >>139, independently recomputed here) to
claim-089.  Two questions.  (1) The 64 absent supports in the 16 bad
masks that already have an agreeing k=1 subfamily measured generic
<=80: are they exactly the (2,1)-type supports (64 of them), i.e. is
k=1 coverage decided by type?  (2) Of the 176 agreeing k=2
subfamilies measured generic <=80 (384-208), how many are needed to
cover the 160 absent supports in bad masks (minimum set cover), so
the total certificate-family count with the 164 good masks of
claim-088 can be estimated?

This script reproduces claim-088/089's seeded measurements exactly
(same seeds and order) to recover the same 16 bad masks and the same
subfamily generic-max table, then does the combinatorics exactly:
per-support k=1/k=2 coverage by absent type and mask class, support
counts per k=2 subfamily, and the exact minimum set cover per mask
(masks partition the supports, so the global minimum is the sum of
per-mask minima; each is found by exhaustive subset search over that
mask's <=80 k=2 subfamilies).  Random evaluation measures generic
rank with high probability; it is not a proof for every point, and a
polynomial-kernel certificate would still be needed per family.

Result (claim-090): the 16 bad masks are exactly u in {1,2} with
(a=2) xor (d=5) (>>139's xor reading).  k=1 coverage is NOT decided
by type: covered supports are 40/96 of type (3,1) and 24/64 of type
(2,1).  It is decided by mask class instead: all 64 covered
supports lie in the d=5 masks (64/80 there: 40/48 of type (3,1),
24/32 of type (2,1)) and none in the a=2 masks (0/80).  The 176 <=80 k=2 subfamilies split 14 per d=5 mask and 8 per
a=2 mask; a k=2 subfamily contains 1 absent support if both fixed
columns are b-only and 3 otherwise.  Minimum cover: 4 subfamilies
per d=5 mask (12 minimum covers each) and 6 per a=2 mask (2 minimum
covers each), total 80, so certifying the absent 1800 by this route
needs an estimated 164+80=244 families (164 good masks + 80 k=2
subfamilies), not 164+176.  Scope: argmin point only, absence on
the 1800 remains census-level (claim-087), r=22 not excluded, not
Lean-formalised.
"""
import itertools as it, collections, numpy as np
exec(open('verify_koszul_residual8_absent1800_masks.py').read().split("\nif __name__")[0])

if __name__ == '__main__':
    ts, ys, ss = '037', '048', '015'
    t = tuple(map(int, ts)); y = tuple(map(int, ys)); s = tuple(map(int, ss))
    basis = np.zeros((9, 6, 6, 120, 90))
    for p in range(9):
        for c in range(6):
            A = np.zeros((9, 6), int); A[p, c] = 1
            basis[p, c, :3] = mats(t, y, A)
            basis[p, c, 3:] = mats(transpose(y), transpose(t), rowT(A))
    ms = masks(); mask_entries = dict(ms)
    # reproduce claim-088 bad-mask identification (same seed/order)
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
    print('bad masks', len(bad), bad)
    assert len(bad) == 16
    assert all(k[2] in (1, 2) and ((k[0] == 2) != (k[3] == 5)) for k in bad)
    print('xor characterisation (a=2) xor (d=5), u in {1,2}: OK')
    # reproduce claim-089 subfamily table (same seed/order)
    rng = np.random.default_rng(20261225)
    configs = []; meta = []
    for key in bad:
        a, b, u, d = key
        c = 3 - a - b
        rest = [x for x in range(6) if x not in (u, d)]
        for state in it.product(range(3), repeat=4):
            ment = [(a, d), (b, d)]
            for x, st in zip(rest, state):
                if st in (0, 1):
                    ment.append((b, x))
                if st in (0, 2):
                    ment.append((c, x))
            for trial in range(3):
                vals = rng.integers(1, 6, size=len(ment)) * rng.choice([-1, 1], size=len(ment))
                A = coordA(s)
                for e, v in zip(ment, vals):
                    A[s[e[0]], e[1]] = int(v)
                configs.append(A); meta.append((key, state))
    mr, gap = maxranks(basis, configs)
    sub_max = {}
    for (key, state), m in zip(meta, mr):
        sub_max[(key, state)] = max(m, sub_max.get((key, state), 0))
    print('subfamily table reproduced, gap', round(float(gap), 4))
    n81 = {k: sum(m >= 81 for (key, state), m in sub_max.items()
                   if sum(st != 0 for st in state) == k) for k in range(5)}
    assert n81 == {0: 16, 1: 112, 2: 208, 3: 96, 4: 0}, n81

    entries_all = [(r, c) for r in range(3) for c in range(6)]
    absent = [es for es in it.combinations(entries_all, 6) if absent_type(es)]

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

    # (1) k=1 (and k=2) coverage by type and mask class
    for k in (1, 2):
        cov = collections.Counter(); tot = collections.Counter()
        for key in bad:
            cls = 'd=5' if key[3] == 5 else 'a=2'
            for es, typ, alloc in mask_supports(key):
                tot[(cls, typ)] += 1
                ok = any(sum(st != 0 for st in state) == k
                         and all(st == 0 or st == al for st, al in zip(state, alloc))
                         and sub_max[(key, state)] <= 80
                         for state in it.product(range(3), repeat=4))
                if ok:
                    cov[(cls, typ)] += 1
        print('k=', k, 'covered by (mask class, type):',
              {kk: (cov[kk], tot[kk]) for kk in sorted(tot)})
        if k == 1:
            by_type = {typ: sum(cov[(cls, typ)] for cls in ('d=5', 'a=2'))
                       for typ in ((3, 1), (2, 1))}
            print('k=1 covered by type:', by_type, 'of (3,1):96 (2,1):64')
            assert by_type == {(3, 1): 40, (2, 1): 24}, by_type
        else:
            assert sum(cov.values()) == 160

    # (2) exact minimum cover by <=80 k=2 subfamilies, per mask
    size_by_fb = collections.defaultdict(collections.Counter)
    total_min = 0; min_hist = collections.Counter(); n_le80 = 0
    for key in bad:
        sup = mask_supports(key)
        assert len(sup) == 10
        sets = []
        for state in it.product(range(3), repeat=4):
            if sum(st != 0 for st in state) != 2 or sub_max[(key, state)] > 80:
                continue
            cover = frozenset(i for i, (es, typ, alloc) in enumerate(sup)
                              if all(st == 0 or st == al
                                     for st, al in zip(state, alloc)))
            fb = sum(st == 1 for st in state)
            size_by_fb[fb][len(cover)] += 1
            sets.append((state, cover))
        n_le80 += len(sets)
        best = nbest = None; example = None
        for r in range(1, len(sets) + 1):
            cnt = 0; ex = None
            for combo in it.combinations(sets, r):
                if set().union(*[cv for _, cv in combo]) == set(range(10)):
                    cnt += 1; ex = combo
            if cnt:
                best, nbest, example = r, cnt, ex
                break
        cls = 'd=5' if key[3] == 5 else 'a=2'
        print('mask', key, cls, '<=80 k=2 subfamilies', len(sets),
              'min cover', best, 'num minimum covers', nbest,
              'example', [st for st, _ in example])
        assert best == (4 if cls == 'd=5' else 6)
        assert nbest == (12 if cls == 'd=5' else 2)
        total_min += best; min_hist[best] += 1
    print('<=80 k=2 subfamilies total', n_le80)
    assert n_le80 == 176
    print('supports per k=2 subfamily by fixed-b count:',
          {k: dict(v) for k, v in sorted(size_by_fb.items())})
    assert size_by_fb[2] == {1: 64}
    assert size_by_fb[0] == {3: 64} and size_by_fb[1] == {3: 48}
    print('minimum cover total', total_min, 'per-mask hist', dict(min_hist),
          'estimated certificate families 164 +', total_min, '=', 164 + total_min)
    assert total_min == 80
    print('DONE')
