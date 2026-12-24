"""Bipartite-type classification of the 178 restoring supports (claim-087).

Recomputes the claim-076 census restricted to spread supports for the
deepest GE9_generic type (037,048) at its argmin killed set s=015:
the 5490 spread sextuples x the two value patterns (1,1,1,1,1,1) and
(1,-1,2,-2,3,-3). Non-spread supports need no recheck: claims
080/081/085 prove rank <=80 for all values on them at this point.
Restoring = max of the 6 Koszul ranks >= 81 (float SVD with gap check,
as claim-076; restoring/borderline rechecked mod 1009 in claim-076).

New here: each support (6 edges of the 3x6 killed-row x surviving-column
grid) is classified up to row permutations S3 and column permutations S6,
i.e. by unlabelled bipartite graph type with bipartition sizes (3,6).
The script reports, per type, how many of the 178 restoring supports and
how many of all 5490 spread supports (claim-076 baseline) have that type,
so restoring rates per type are visible. This is a combinatorial
classification of the census output only: column permutations are not
claimed to be symmetries of the underlying Koszul point, and no support
is proved restoring for all values by this script (that is claim-077's
random-value evidence plus the open identical-vanishing question).
Result (claim-087): spread supports fall into exactly 6 bipartite
types; the 178 restoring supports occupy only 4 of them -- row counts
(2,2,2)/6 columns: 38 of 90; (3,2,1)/6 columns: 76 of 360;
(2,2,2)/5 columns: 16 of 1080; (3,2,1)/5 columns: 48 of 2160, and in
the last case the doubleton column must join the degree-3 and
degree-2 rows. The two (3,2,1)/5-column types whose doubleton column
joins degree (3,1) or (2,1) rows (1080 + 720 = 1800 spread supports)
contain no restoring support in this census.
Scope: argmin point only, two value patterns, r=22 not excluded,
not Lean-formalised.
"""
import itertools as it, collections, numpy as np
exec(open('verify_koszul_residual8_six_entry_structure.py').read().split("if __name__")[0])

def canon(es):
    # Column pattern counts: each column gives a nonzero pattern in
    # {0,1}^3 (which killed rows it touches); up to column permutation
    # the support is exactly the multiset of patterns, and row
    # permutations act on patterns. Canonical form = min count tuple
    # over the 6 row permutations, patterns ordered 1..7 (bit r = row r).
    cnt = collections.Counter()
    cols = collections.defaultdict(int)
    for r, c in es:
        cols[c] |= 1 << r
    for pat in cols.values():
        cnt[pat] += 1
    best = None
    for rp in it.permutations(range(3)):
        mapped = collections.Counter()
        for pat, n in cnt.items():
            q = 0
            for r in range(3):
                if pat >> r & 1:
                    q |= 1 << rp[r]
            mapped[q] += n
        cand = tuple(mapped.get(pat, 0) for pat in range(1, 8))
        if best is None or cand < best:
            best = cand
    return best

def spread(es):
    rc = collections.Counter(r for r, c in es)
    cc = collections.Counter(c for r, c in es)
    return tuple(sorted(rc.values(), reverse=True)) in ((2, 2, 2), (3, 2, 1)) and len(cc) >= 5

if __name__ == '__main__':
    ts, ys, ss = '037', '048', '015'
    t = tuple(map(int, ts)); y = tuple(map(int, ys)); s = tuple(map(int, ss))
    basis = np.zeros((9, 6, 6, 120, 90))
    for p in range(9):
        for c in range(6):
            A = np.zeros((9, 6), int); A[p, c] = 1
            basis[p, c, :3] = mats(t, y, A)
            basis[p, c, 3:] = mats(transpose(y), transpose(t), rowT(A))
    entries = [(r, c) for r in range(3) for c in range(6)]
    configs = []; meta = []
    for es in it.combinations(entries, 6):
        if not spread(es):
            continue
        for vals in ((1, 1, 1, 1, 1, 1), (1, -1, 2, -2, 3, -3)):
            A = coordA(s)
            for e, v in zip(es, vals):
                A[s[e[0]], e[1]] = v
            configs.append(A); meta.append((es, vals))
    mr, gap = maxranks(basis, configs)
    rest = [meta[i] for i, m in enumerate(mr) if m >= 81]
    sup = sorted(set(es for es, _ in rest))
    assert len(rest) == 344 and len(sup) == 178, (len(rest), len(sup))
    all_spread = [es for es in it.combinations(entries, 6) if spread(es)]
    assert len(all_spread) == 5490
    # canonical forms: cache by degree-sequence signature to cut work
    cache = {}
    def canon_cached(es):
        if es not in cache:
            cache[es] = canon(es)
        return cache[es]
    rest_types = collections.Counter(canon_cached(es) for es in sup)
    spread_types = collections.Counter(canon_cached(es) for es in all_spread)
    print('restoring supports', len(sup), 'bipartite types', len(rest_types))
    print('spread supports', len(all_spread), 'bipartite types', len(spread_types))
    for typ, n in sorted(rest_types.items(), key=lambda kv: -kv[1]):
        rc = tuple(sorted((sum(n for pat, n in enumerate(typ, 1) if pat >> r & 1)
                            for r in range(3)), reverse=True))
        cc = tuple(sorted((bin(pat).count('1') for pat, n in enumerate(typ, 1)
                            for _ in range(n)), reverse=True))
        print('type rows', rc, 'cols', cc, 'restoring', n,
              'of spread', spread_types[typ],
              'rate', round(n / spread_types[typ], 4), 'rep', typ)
    absent = [typ for typ in spread_types if typ not in rest_types]
    print('spread types with no restoring support:', len(absent),
          'covering', sum(spread_types[typ] for typ in absent), 'supports')
    for typ in sorted(absent, key=lambda typ: -spread_types[typ]):
        rc = tuple(sorted((sum(n for pat, n in enumerate(typ, 1) if pat >> r & 1)
                            for r in range(3)), reverse=True))
        cc = tuple(sorted((bin(pat).count('1') for pat, n in enumerate(typ, 1)
                            for _ in range(n)), reverse=True))
        print('absent type rows', rc, 'cols', cc, 'spread', spread_types[typ], 'rep', typ)
    assert sum(rest_types.values()) == 178
    expected = {(1, 2, 0, 3, 0, 0, 0): 76, (1, 1, 0, 2, 0, 1, 0): 48,
                (2, 2, 0, 2, 0, 0, 0): 38, (1, 1, 1, 2, 0, 0, 0): 16}
    assert dict(rest_types) == expected, dict(rest_types)
    print('gap', round(float(gap), 4))
    print('DONE')
