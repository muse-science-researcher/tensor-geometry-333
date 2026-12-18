"""Independent check of thread 8336 post 29 (coordinate-subspace layers).

One-step substitution scheme (as formalised in claim-014/016):
choose a probe row p (or, symmetrically, probe column), substitute every
surviving coordinate outside the probe line in terms of the surviving
probe-line coordinates.  This kills |U| terms, U = surviving coordinates
outside the probe line, and the residual tensor has second/third
flattening rank 3*|Q|, Q = surviving probe-line coordinates.
Scheme value for that probe = |U| + 3|Q|.  The scheme value of S is the
max over the 6 probe lines.  This is a lower bound for L(S); the claim
"exactly 13 / 10" is about this scheme only, not about L(S) itself.
"""
from itertools import combinations
from collections import Counter

cells = [(i, j) for i in range(3) for j in range(3)]

def scheme_value(S):
    S = set(S)
    best = -1
    for p in range(3):
        for line in ([(p, j) for j in range(3)], [(i, p) for i in range(3)]):
            Q = [c for c in line if c not in S]
            U = [c for c in cells if c not in S and c not in line]
            best = max(best, len(U) + 3 * len(Q))
    return best

for dim in (2, 3):
    vals = Counter()
    types = Counter()
    for S in combinations(cells, dim):
        v = scheme_value(S)
        vals[v] += 1
        rows = [i for i, _ in S]; cols = [j for _, j in S]
        if dim == 2:
            same_line = len(set(rows)) == 1 or len(set(cols)) == 1
            types[('same row/col' if same_line else 'diagonal-type', v)] += 1
        else:
            perm = len(set(rows)) == 3 and len(set(cols)) == 3
            full_line = len(set(rows)) == 1 or len(set(cols)) == 1
            kind = 'permutation diagonal' if perm else ('full row/col' if full_line else 'other')
            types[(kind, v)] += 1
    print(f"dim {dim}: total {sum(vals.values())}, scheme values {dict(sorted(vals.items()))}")
    for k in sorted(types):
        print(f"  {k}: {types[k]}")

# sanity: known representatives
assert scheme_value([(0, 0), (0, 1)]) == 13
assert scheme_value([(0, 0), (1, 1)]) == 13
assert scheme_value([(0, 0), (1, 1), (2, 2)]) == 10
assert scheme_value([(0, 0), (0, 1), (0, 2)]) == 12
print("representative asserts PASS")
