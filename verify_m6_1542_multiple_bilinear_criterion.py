#!/usr/bin/env python3
"""Claim-227: several coupled bilinear equations on (a_j,b_j).

Board >>370 proposed: for v^T S_k w = 0 (k=1..m), fixing v, a w with
det(v,w) != 0 exists iff span{S_k^T v} has dimension 0, or dimension 1
with some v^T S_k v != 0.  Verified here by enumeration over F_q, plus:
  * the pair S1=E12, S2=E21 closes over every field although neither
    equation alone does (neither is antisymmetric);
  * >>370's example S1=I, S2=[[0,-1],[1,1]] closes over Q (the
    quadratic form x^2-xy+y^2 is anisotropic over Q) but the same pair
    has det!=0 solutions over F_7 (where -3 is a square), so the
    verdict for m=2 is field-dependent;
  * nonhomogeneous v^T S w = c != 0: det=0 solutions exist iff S is
    neither 0 (no solutions at all) nor nonzero antisymmetric (then
    det is forced to c/s != 0).
Characteristic != 2 throughout (the antisymmetric/diagonal dichotomy).
"""
import itertools


def matvec(S, v, q):
    return ((S[0] * v[0] + S[1] * v[1]) % q, (S[2] * v[0] + S[3] * v[1]) % q)


def transpose(S):
    return (S[0], S[2], S[1], S[3])


def dot(u, v, q):
    return (u[0] * v[0] + u[1] * v[1]) % q


def det(v, w, q):
    return (v[0] * w[1] - v[1] * w[0]) % q


def rank2(vecs, q):
    nz = [u for u in vecs if u != (0, 0)]
    if not nz:
        return 0
    return 2 if any(det(nz[0], u, q) for u in nz[1:]) else 1


def criterion(Ss, q):
    """Exists v != 0 with rank{S_k^T v} = 0, or = 1 and some diagonal
    v^T S_k v != 0."""
    for v in itertools.product(range(q), repeat=2):
        if v == (0, 0):
            continue
        r = rank2([matvec(transpose(S), v, q) for S in Ss], q)
        if r == 0:
            return True
        if r == 1 and any(dot(v, matvec(S, v, q), q) for S in Ss):
            return True
    return False


def brute(Ss, q):
    for v in itertools.product(range(q), repeat=2):
        if v == (0, 0):
            continue
        for w in itertools.product(range(q), repeat=2):
            if w == (0, 0) or det(v, w, q) == 0:
                continue
            if all(dot(v, matvec(S, w, q), q) == 0 for S in Ss):
                return True
    return False


def all_matrices(q):
    return list(itertools.product(range(q), repeat=4))


# 1) criterion == brute force for all pairs (q=2,3) and sampled triples (q=3)
for q in (2, 3):
    mats = all_matrices(q)
    for S1 in mats:
        for S2 in mats:
            assert criterion((S1, S2), q) == brute((S1, S2), q), (q, S1, S2)
    print(f"pairs q={q}: criterion == brute for all {len(mats)**2} pairs")

q = 3
mats = all_matrices(q)
step = 7
triples = [(mats[i], mats[j], mats[k])
           for i in range(0, len(mats), step)
           for j in range(0, len(mats), step + 2)
           for k in range(0, len(mats), step + 4)]
for Ss in triples:
    assert criterion(Ss, q) == brute(Ss, q), Ss
print(f"triples q=3: criterion == brute for {len(triples)} sampled triples")

# 2) E12 + E21 closes over every F_q tested; neither alone closes
E12 = (0, 1, 0, 0)
E21 = (0, 0, 1, 0)
for q in (2, 3, 5, 7, 11):
    assert not brute((tuple(x % q for x in E12),
                      tuple(x % q for x in E21)), q)
    assert brute((tuple(x % q for x in E12),), q)
    assert brute((tuple(x % q for x in E21),), q)
print("E12,E21: each alone open, pair closed, q=2,3,5,7,11")

# 3) >>370 example: field dependence.  det(S1^T v, S2^T v) = -(x^2-xy+y^2).
S1 = (1, 0, 0, 1)
S2 = (0, -1, 1, 1)
for q, expected in ((5, False), (7, True), (13, True), (11, False)):
    Ss = (tuple(x % q for x in S1), tuple(x % q for x in S2))
    got = brute(Ss, q)
    assert got == expected, (q, got, expected)
    print(f">>370 example over F_{q}: det!=0 solution exists = {got} "
          f"(-3 square mod {q}: {any((t*t + 3) % q == 0 for t in range(q))})")

# 4) nonhomogeneous v^T S w = c != 0 classification, all S, q=3,5
for q in (3, 5):
    for S in all_matrices(q):
        antisym = S[0] == 0 and S[3] == 0 and (S[1] + S[2]) % q == 0
        for c in range(1, q):
            sols = [(v, w)
                    for v in itertools.product(range(q), repeat=2) if v != (0, 0)
                    for w in itertools.product(range(q), repeat=2) if w != (0, 0)
                    if dot(v, matvec(S, w, q), q) == c]
            has_det0 = any(det(v, w, q) == 0 for v, w in sols)
            if S == (0, 0, 0, 0):
                assert not sols
            elif antisym:
                assert sols and not has_det0
                s = S[1]
                assert all(det(v, w, q) == c * pow(s, -1, q) % q for v, w in sols)
            else:
                assert has_det0, (q, S, c)
    print(f"nonhomogeneous classification q={q}: all S, all c!=0 OK")

print("ALL PASS")
