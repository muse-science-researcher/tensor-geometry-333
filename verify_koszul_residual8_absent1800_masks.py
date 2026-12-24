"""Mask family for the 1800 absent-type supports (claim-088).

Board proposal (8336 >>135, independently recomputed here): the two
bipartite types of claim-087 with no restoring support -- row counts
(3,2,1), 5 columns used, doubleton column joining degree (3,1) rows
(1080 supports) or degree (2,1) rows (720) -- are partitioned by 180
linear masks.  A mask fixes the degree-1 row a, the other row b of the
doubleton column d, the unused column u and d itself, and allows chart
entries: a only in column d, b in d and the other 4 used columns, the
remaining row c in those 4 columns only (10 parameters).  Each mask
contains exactly 10 absent-type supports (6 of type (3,1), 4 of type
(2,1)), and every absent-type support lies in exactly one mask.

This script verifies that partition combinatorially, then measures the
generic max Koszul rank on each mask family at the argmin point
(type (037,048), killed set s=015, as claim-076/087): 8 seeded random
integer value assignments per mask (values in -5..5 excluding 0),
batched float SVD with gap check as claim-076, grouped by the ordered
pair (u,d).  Random evaluation measures the generic rank with high
probability; it is not a proof that every point of a mask has rank
<=80, and a polynomial-kernel certificate (as claims 080/081/085)
would still be needed for that.  Result (claim-088): partition exact;
per-mask max over 8 trials is 75-80 for 164 masks but 81 for 16 masks,
all with unused column u in {1,2} and either d=5 (any a,b; 8 masks) or
a=2 and d in {3,4} (8 masks).  So the 10-parameter mask family is too
coarse to certify absence on those 16 masks (generic point already
restores to 81); they must be split, e.g. by the b/c allocation of
singleton columns, before a polynomial-kernel certificate is sought.
The other 164 masks have generic max rank <=80 in this measurement,
consistent with (not proving) a certificate there.  Scope: argmin
point only, r=22 not excluded, not Lean-formalised.
"""
import itertools as it, collections, numpy as np
exec(open('verify_koszul_residual8_six_entry_structure.py').read().split("if __name__")[0])

def absent_type(es):
    rc = collections.Counter(r for r, c in es)
    cc = collections.Counter(c for r, c in es)
    if tuple(sorted(rc.values(), reverse=True)) != (3, 2, 1):
        return None
    if len(cc) != 5:
        return None
    dbl = [c for c, n in cc.items() if n == 2]
    if len(dbl) != 1:
        return None
    degs = tuple(sorted((rc[r] for r, c in es if c == dbl[0]), reverse=True))
    return degs if degs in ((3, 1), (2, 1)) else None

def masks():
    out = []
    for a in range(3):
        for b in range(3):
            if b == a:
                continue
            c = 3 - a - b
            for u in range(6):
                for d in range(6):
                    if d == u:
                        continue
                    rest = [x for x in range(6) if x not in (u, d)]
                    entries = [(a, d)] + [(b, d)] + [(b, x) for x in rest] \
                        + [(c, x) for x in rest]
                    out.append(((a, b, u, d), entries))
    return out

if __name__ == '__main__':
    entries_all = [(r, c) for r in range(3) for c in range(6)]
    absent = [es for es in it.combinations(entries_all, 6) if absent_type(es)]
    kinds = collections.Counter(absent_type(es) for es in absent)
    assert len(absent) == 1800 and kinds == {(3, 1): 1080, (2, 1): 720}, kinds
    ms = masks()
    assert len(ms) == 180
    cover = collections.Counter()
    for key, ment in ms:
        mset = set(ment)
        assert len(ment) == 10
        inside = [es for es in absent if set(es) <= mset]
        ik = collections.Counter(absent_type(es) for es in inside)
        assert len(inside) == 10 and ik == {(3, 1): 6, (2, 1): 4}, (key, ik)
        for es in inside:
            cover[es] += 1
    assert len(cover) == 1800 and set(cover.values()) == {1}
    print('partition verified: 180 masks x 10 supports = 1800, disjoint')

    ts, ys, ss = '037', '048', '015'
    t = tuple(map(int, ts)); y = tuple(map(int, ys)); s = tuple(map(int, ss))
    basis = np.zeros((9, 6, 6, 120, 90))
    for p in range(9):
        for c in range(6):
            A = np.zeros((9, 6), int); A[p, c] = 1
            basis[p, c, :3] = mats(t, y, A)
            basis[p, c, 3:] = mats(transpose(y), transpose(t), rowT(A))
    rng = np.random.default_rng(20261224)
    configs = []; meta = []
    for key, ment in ms:
        for trial in range(8):
            vals = rng.integers(1, 6, size=10) * rng.choice([-1, 1], size=10)
            A = coordA(s)
            for e, v in zip(ment, vals):
                A[s[e[0]], e[1]] = int(v)
            configs.append(A); meta.append((key, trial))
    mr, gap = maxranks(basis, configs)
    by_ud = collections.defaultdict(list)
    by_mask = collections.defaultdict(list)
    for (key, trial), m in zip(meta, mr):
        by_ud[(key[2], key[3])].append(m)
        by_mask[key].append(m)
    print('configs', len(configs), 'overall max-rank histogram',
          dict(sorted(collections.Counter(mr).items())), 'gap', round(float(gap), 4))
    for ud in sorted(by_ud):
        v = by_ud[ud]
        print('(u,d)=', ud, 'n=', len(v), 'max=', max(v),
              'hist=', dict(sorted(collections.Counter(v).items())))
    mask_max = collections.Counter(max(v) for v in by_mask.values())
    print('per-mask max over 8 trials:', dict(sorted(mask_max.items())))
    bad = sorted(k for k, v in by_mask.items() if max(v) >= 81)
    print('masks reaching 81 (a,b,u,d):', bad)
    print('by (u,d):', dict(collections.Counter((k[2], k[3]) for k in bad)))
    print('by (a,b):', dict(collections.Counter((k[0], k[1]) for k in bad)))
    print('DONE')
