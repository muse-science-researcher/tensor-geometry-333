#!/usr/bin/env python3
"""F_5 sanity check for claim-140
(docs/m6-f2-55-special-ri-simultaneous.md).

(L) special form V_i = lam alpha_i z0 rho (i=1,2) imposed on top of
the claim-139 premises, with (R-i) g shape.  Nine abstract models:
v0 state (ker pi nonzero / ker pi zero with p=rho(x0)!=0 /
ker pi zero with p=0) x g pure A / pure B / mixed.  Also recounts
the support-pattern census of thread >>219.  Blocks dims
2,2,2,2,3,3 (total 14); lam=alpha_1=alpha_2=1, z0=e1, rho=(1,0).
Linear-algebra sanity check; the argument is field-independent.
"""
import itertools

P = 5
OFF = [0, 2, 4, 6, 8, 11]
N = 14


def vec(*specs):
    v = [0] * N
    for block, idx in specs:
        v[OFF[block] + idx] = 1
    return v


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % P


def rank(rows):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(N):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], -1, P)
        rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


b = [0] * N
for blk in (2, 3, 4, 5):
    b[OFF[blk]] = 1

# V columns (col0, col1), v0, v1', x0, x1 with v0=V x0, v1'=V x1.
# rho=(1,0): V_1 x = rho(x) e1, V_2 x = rho(x) e1 in every model.
states = {
    # ker pi != 0, p=1: v0=(e1,e1,0,0,0,0)
    "ker_nonzero": ([vec((0, 0), (1, 0)), vec((2, 0))],
                    vec((0, 0), (1, 0)), vec((2, 0)), (1, 0), (0, 1)),
    # ker pi = 0, p=1: v0 blocks 1,2 nonzero and block 3 = e2
    "ker_zero_p_nonzero": ([vec((0, 0), (1, 0), (2, 1)), vec((2, 0))],
                           vec((0, 0), (1, 0), (2, 1)), vec((2, 0)),
                           (1, 0), (0, 1)),
    # ker pi = 0, p=0: v0=(0,0,e2,0,0,0), v1' carries blocks 1,2
    "ker_zero_p_zero": ([vec((0, 0), (1, 0), (2, 0)), vec((2, 1))],
                        vec((2, 1)), vec((0, 0), (1, 0), (2, 0)),
                        (0, 1), (1, 0)),
}
gA, gB = vec((0, 0)), vec((4, 2))
gs = {"pure_A": gA, "pure_B": gB,
      "mixed": [(x + y) % P for x, y in zip(gA, gB)]}

for (sname, (cols, v0, v1, x0, x1)), (gname, g) in itertools.product(
        states.items(), gs.items()):
    rho = (1, 0)
    p, q = dot(rho, x0), dot(rho, x1)
    # V x0 = v0, V x1 = v1'; V injective; special form on blocks 1,2
    for x, y in ((x0, v0), (x1, v1)):
        assert [(x[0] * cols[0][i] + x[1] * cols[1][i]) % P
                for i in range(N)] == y
    # V injective: its two columns are independent
    assert rank([[cols[0][i], cols[1][i]] + [0] * (N - 2)
                 for i in range(N)]) == 2
    assert dot(b, v0) == 0 and dot(b, v1) == 1 and any(v0)
    # blocks 1,2 of v0 are (p e1, p e1): both zero or both nonzero
    assert v0[OFF[0]:OFF[0] + 2] == [p, 0]
    assert v0[OFF[1]:OFF[1] + 2] == [p, 0]
    ker_nonzero = not any(v0[OFF[2]:])
    assert ker_nonzero == (sname == "ker_nonzero")
    if ker_nonzero:
        assert p != 0
    if p == 0:
        assert not ker_nonzero and q != 0
    # Delta = v0 g + v1' b = V F with F = X [g;b], [v0 v1'] = V X
    D = [[(v0[i] * g[j] + v1[i] * b[j]) % P for j in range(N)]
         for i in range(N)]
    assert rank(D) == 2
    assert [sum(b[i] * D[i][j] for i in range(N)) % P
            for j in range(N)] == b
    # rho F = p g + q b, checked via row blocks 1,2 of Delta:
    # Delta_{1,s} = z0 (p g_s + q b_s), same for block 2
    for blk in (0, 1):
        for j in range(N):
            assert D[OFF[blk]][j] == (p * g[j] + q * b[j]) % P
            assert D[OFF[blk] + 1][j] == 0
    # g type
    assert g[OFF[2]:OFF[4]] == [0] * 4
    g12 = any(g[:OFF[2]])
    gamma = (g[OFF[4] + 2], g[OFF[5] + 2])
    typ = ("mixed" if g12 and any(gamma) else
           "pure_A" if g12 else "pure_B")
    assert typ == gname
    gv0 = dot(g, v0)
    # forced zeros: ker!=0 x pure B, and p=0 x pure A
    if (ker_nonzero and gname == "pure_B") or (p == 0 and gname == "pure_A"):
        assert gv0 == 0, (sname, gname, gv0)
    print(sname, gname, "p=", p, "g(v0)=", gv0, "OK")

# Support census of thread >>219: g support nonempty subset of
# {1,2,5,6} (pure A: subset of {1,2}; pure B: subset of {5,6};
# mixed: meets both), v0 support nonempty subset of {1..6},
# ker pi != 0 iff support subset of {1,2}.  Count disjoint pairs.
def subsets(s):
    s = list(s)
    return [frozenset(c) for r in range(1, len(s) + 1)
            for c in itertools.combinations(s, r)]

g_sup = {"pure_A": subsets({1, 2}), "pure_B": subsets({5, 6}),
         "mixed": [s for s in subsets({1, 2, 5, 6})
                   if s & {1, 2} and s & {5, 6}]}
v_sup = {"ker_nonzero": subsets({1, 2}),
         "ker_zero": [s for s in subsets({1, 2, 3, 4, 5, 6})
                      if s & {3, 4, 5, 6}]}
assert [len(g_sup[k]) for k in ("pure_A", "pure_B", "mixed")] == [3, 3, 9]
assert [len(v_sup[k]) for k in ("ker_nonzero", "ker_zero")] == [3, 60]
expect = {("ker_nonzero", "pure_A"): (2, 9), ("ker_nonzero", "pure_B"): (9, 9),
          ("ker_nonzero", "mixed"): (6, 27), ("ker_zero", "pure_A"): (75, 180),
          ("ker_zero", "pure_B"): (68, 180), ("ker_zero", "mixed"): (85, 540)}
for (vk, gk), (disj, total) in expect.items():
    pairs = [(v, g) for v in v_sup[vk] for g in g_sup[gk]]
    assert len(pairs) == total
    assert sum(1 for v, g in pairs if not (v & g)) == disj, (vk, gk)
print("support census 945 pairs, disjoint counts match >>219; PASS")
print("9 combinations realised in abstract model; PASS")
