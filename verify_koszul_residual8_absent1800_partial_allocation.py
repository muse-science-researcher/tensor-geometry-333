"""Partial-allocation split of the 16 bad masks (claim-089).

Claim-088 partitioned the 1800 absent-type supports into 180 masks
(10-parameter families); 164 masks had generic max Koszul rank <=80
at the argmin point (type (037,048), killed set s=015) but 16 masks
reached 81, so those families are too coarse for a polynomial-kernel
certificate.  This script first reproduces claim-088's seeded
measurement to identify the same 16 masks, then splits each bad mask
by partial allocation of the 4 singleton (rest) columns: each rest
column is free (both b and c entries allowed), b-only, or c-only,
giving 3^4=81 subfamilies per mask with 10-k parameters when k
columns are fixed.  Generic max rank of each subfamily is measured
at 3 seeded random integer points (values -5..5 excluding 0),
batched float SVD with gap check as claim-076/088.  Random
evaluation measures generic rank with high probability; it is not a
proof for every point, and a polynomial-kernel certificate would
still be needed.  Result (claim-089): the 16 bad masks are
(a,b,u,d) with u in {1,2} and either d=5, a in {0,1} or a=2,
d in {3,4}.  Subfamilies reaching 81 by fixed-column count k:
k=0: 16/16, k=1: 112/128, k=2: 208/384, k=3: 96/512 (exactly the
(fixed b, fixed c) = (1,2) and (2,1) patterns, 48 each), k=4: 0/256
(max 80).  So no uniform partial-allocation depth below full
allocation kills 81 everywhere, but per support it does: each of
the 160 absent supports in bad masks lies in some agreeing
k=2 subfamily (8 parameters) with measured generic max <=80,
while only 64/160 do at k=1 (9 parameters).  Hence splitting the
16 masks by fixing 2 singleton columns (choice depending on the
support) is measured to be fine enough for a polynomial-kernel
certificate attempt, and fixing only 1 is not.  Scope: argmin
point only, r=22 not excluded, not Lean-formalised.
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
    ms = masks()
    # reproduce claim-088 identification of bad masks (same seed/order)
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
    print('reproduced bad masks:', len(bad), bad, 'gap', round(float(gap), 4))
    assert len(bad) == 16

    mask_entries = dict(ms)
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
    print('subfamilies', len(sub_max), 'configs', len(configs),
          'gap', round(float(gap), 4))
    for k in range(5):
        vals = [m for (key, state), m in sub_max.items()
                if sum(st != 0 for st in state) == k]
        hist = dict(sorted(collections.Counter(vals).items()))
        print('fixed columns k=', k, 'subfamilies', len(vals),
              'max-rank hist', hist, 'reaching81', sum(m >= 81 for m in vals))
    # per bad mask: smallest k at which every subfamily is <=80
    for key in bad:
        line = []
        for k in range(5):
            vals = [m for (kk, state), m in sub_max.items()
                    if kk == key and sum(st != 0 for st in state) == k]
            line.append((k, max(vals), sum(m >= 81 for m in vals), len(vals)))
        print('mask', key, '(k,max,n81,n)=', line)
    # fully allocated (k=4) subfamilies contain the absent supports;
    # check none reaches 81 there
    full = [m for (key, state), m in sub_max.items() if all(st != 0 for st in state)]
    print('fully allocated subfamilies', len(full), 'max', max(full),
          'hist', dict(sorted(collections.Counter(full).items())))

    # pattern of 81-reaching subfamilies by fixed (b,c) counts
    for k in range(5):
        pat = collections.Counter()
        tot = collections.Counter()
        for (key, state), m in sub_max.items():
            if sum(st != 0 for st in state) != k:
                continue
            fb = sum(st == 1 for st in state); fc = sum(st == 2 for st in state)
            tot[(fb, fc)] += 1
            if m >= 81:
                pat[(fb, fc)] += 1
        print('k=', k, '81 by (fixed b, fixed c):', dict(sorted(pat.items())),
              'of', dict(sorted(tot.items())))
    # per absent support in bad masks: does a k-fixed agreeing
    # subfamily with measured generic max <=80 exist?
    entries_all = [(r, c) for r in range(3) for c in range(6)]
    absent = [es for es in it.combinations(entries_all, 6) if absent_type(es)]
    for k in range(5):
        ok = 0; total = 0
        for key in bad:
            a, b, u, d = key
            c = 3 - a - b
            rest = [x for x in range(6) if x not in (u, d)]
            mset = set(mask_entries[key])
            for es in absent:
                if not set(es) <= mset:
                    continue
                total += 1
                alloc = tuple(1 if (b, x) in es else 2 for x in rest)
                found = False
                for state in it.product(range(3), repeat=4):
                    if sum(st != 0 for st in state) != k:
                        continue
                    if all(st == 0 or st == al for st, al in zip(state, alloc)):
                        if sub_max[(key, state)] <= 80:
                            found = True; break
                ok += found
        print('absent supports in bad masks with a <=80 agreeing',
              'subfamily at k=', k, ':', ok, '/', total)
    n81 = {k: sum(m >= 81 for (key, state), m in sub_max.items()
                   if sum(st != 0 for st in state) == k) for k in range(5)}
    assert n81 == {0: 16, 1: 112, 2: 208, 3: 96, 4: 0}, n81
    print('DONE')
