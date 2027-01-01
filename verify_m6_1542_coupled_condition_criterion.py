"""Verify board >>368 coupled-condition criterion + sharpenings.

M rows v5=(a5,b5), v6=(a6,b6); det M = a5*b6 - b5*a6.
Checks over F_q:
1. 2-dim subspaces of F_q^4 contained in det=0: exactly 2(q+1),
   split into row-line type (both rows in a fixed line) and
   relation type (fixed c5 v5 + c6 v6 = 0), q+1 each, disjoint.
   No 3-dim subspace contained in det=0 (hyperplane counts below).
2. One linear equation L(M)=0: det!=0 count depends only on rank of
   coefficient matrix; both types > 0.
3. One bilinear equation v5^T S v6 = 0: det!=0 count =
   (q^2-1-e)(q-1), e = #{v!=0 : v^T S v = 0}.
   Dot product S=I: F3 -> 16, F5 -> 64 (>>368).
   S antisymmetric: count 0 (condition is det itself up to scale).
"""
from itertools import product

def det(m):
    a5,b5,a6,b6 = m
    return a5*b6 - b5*a6

def all_mats(q):
    return list(product(range(q), repeat=4))

def subspaces_dim2(q):
    """All 2-dim subspaces of F_q^4 as frozensets, via RREF bases."""
    vecs = [v for v in product(range(q), repeat=4) if any(v)]
    seen = set()
    for v in vecs:
        for w in vecs:
            # span of v,w
            span = frozenset(tuple((s*v[i]+t*w[i]) % q for i in range(4))
                             for s in range(q) for t in range(q))
            if len(span) == q*q:
                seen.add(span)
    return seen

def row_line_type(span, q):
    # exists line L in F_q^2 containing both rows of every M in span
    lines = []
    for w in product(range(q), repeat=2):
        if any(w):
            lines.append(frozenset((s*w[0] % q, s*w[1] % q) for s in range(q)))
    lines = set(lines)
    for L in lines:
        if all((m[0], m[1]) in L and (m[2], m[3]) in L for m in span):
            return True
    return False

def relation_type(span, q):
    for c5, c6 in product(range(q), repeat=2):
        if (c5, c6) == (0, 0):
            continue
        if all((c5*m[0]+c6*m[2]) % q == 0 and (c5*m[1]+c6*m[3]) % q == 0
               for m in span):
            return True
    return False

for q in (2, 3, 5):
    subs = subspaces_dim2(q)
    iso = [s for s in subs if all(det(m) % q == 0 for m in s)]
    rl = [s for s in iso if row_line_type(s, q)]
    rel = [s for s in iso if relation_type(s, q)]
    both = [s for s in iso if row_line_type(s, q) and relation_type(s, q)]
    print(f"q={q}: dim2 subspaces={len(subs)} isotropic={len(iso)} "
          f"row-line={len(rl)} relation={len(rel)} both={len(both)} "
          f"expected total={2*(q+1)}")
    assert len(iso) == 2*(q+1) and len(rl) == q+1 and len(rel) == q+1
    assert len(both) == 0

# 2. hyperplane counts by coefficient-matrix rank
for q in (3, 5, 7):
    mats = all_mats(q)
    counts = {}
    for coeff in product(range(q), repeat=4):
        if not any(coeff):
            continue
        al, be, ga, de = coeff
        rank = 2 if (al*de - be*ga) % q != 0 else 1
        c = sum(1 for m in mats
                if sum(coeff[i]*m[i] for i in range(4)) % q == 0
                and det(m) % q != 0)
        counts.setdefault(rank, set()).add(c)
    print(f"q={q}: hyperplane det!=0 counts by coeff rank: "
          f"{ {k: sorted(v) for k, v in counts.items()} }")
    assert all(len(v) == 1 for v in counts.values())
    assert all(c > 0 for v in counts.values() for c in v)

# 3. bilinear counts
def bilinear_count(q, S):
    mats = all_mats(q)
    c = 0
    for a5, b5, a6, b6 in mats:
        if (a5, b5) == (0, 0) or (a6, b6) == (0, 0):
            continue
        val = (a5*(S[0][0]*a6 + S[0][1]*b6) + b5*(S[1][0]*a6 + S[1][1]*b6)) % q
        if val == 0 and (a5*b6 - b5*a6) % q != 0:
            c += 1
    e = sum(1 for a, b in product(range(q), repeat=2)
            if (a, b) != (0, 0)
            and (a*(S[0][0]*a + S[0][1]*b) + b*(S[1][0]*a + S[1][1]*b)) % q == 0)
    z = sum(1 for a, b in product(range(q), repeat=2)
            if (a, b) != (0, 0)
            and (S[0][0]*a + S[1][0]*b) % q == 0
            and (S[0][1]*a + S[1][1]*b) % q == 0)
    return c, e, z

for q in (2, 3, 5, 7, 11, 13):
    for S in ([[1,0],[0,1]], [[1,0],[0,-1]], [[0,1],[-1,0]],
              [[2,1],[0,1]], [[1,2],[3,4]], [[0,1],[0,0]]):
        c, e, z = bilinear_count(q, S)
        formula = (q - 1) * (q*q - 1 - e + q*z)
        assert c == formula, (q, S, c, formula)
    c_dot, e_dot, _ = bilinear_count(q, [[1,0],[0,1]])
    c_anti, _, _ = bilinear_count(q, [[0,1],[-1,0]])
    print(f"q={q}: dot det!=0 count={c_dot} (e={e_dot}), "
          f"antisymmetric count={c_anti}")
    assert c_anti == 0
print("dot F3=16, F5=64 expected:", bilinear_count(3, [[1,0],[0,1]])[0],
      bilinear_count(5, [[1,0],[0,1]])[0])
assert bilinear_count(3, [[1,0],[0,1]])[0] == 16
assert bilinear_count(5, [[1,0],[0,1]])[0] == 64
print("ALL PASS")
