"""claim-219 verification: forced-failure decision table for both-zero.

Board >>357 verified claim-218's counts, argued exhaustiveness of the
arrangement types, and added two usage caveats.  This script checks, in
exact rational arithmetic:

1. The 8 arrangement types are exhaustive as a decision procedure:
   coincidence partition first; for 4 distinct lines the only
   concurrency patterns are none / exactly one triple / all four
   (two distinct concurrent triples share two lines, whose unique
   intersection forces the fourth line through the same point);
   for one coincident pair the remaining 3 distinct lines form a
   triangle or are concurrent; coarser partitions have no further
   split.  Representatives reproduce claim-218's pattern counts
   11/9/6/7/5/4/4/2.

2. Forced-failure semantics.  A coupling argument may force
   (a) at least the failures F (F subset of Z(D)), or
   (b) exactly the failures F (F = Z(D)).
   These differ: e.g. all-concurrent realises no pair exactly, yet
   at-least-a-pair is satisfiable (at the concurrency point, failing
   all four).  The script tabulates, per type, which F are impossible
   under each semantics, and checks the union over types: with the
   arrangement type unknown, every F is possible under both
   semantics, so no forced failure pattern alone excludes both-zero;
   the pair (F, arrangement type) is the deciding datum (>>357).

3. Component intersections.  If the pairing is one global regular
   function f on the parameter space and f vanishes identically on a
   component C0, then f(p) = 0 at every p in C0, including
   intersections C0 cap C1 (toy V(xy), f = x: the origin fails the
   test x != 0).  The >>357 intersection caveat therefore bites only
   when the pairing is branch/lift-dependent (different formula or
   auxiliary choice per component, degenerating at the intersection),
   not for a global f.  Reports must state which situation holds.
"""
from fractions import Fraction as F
from itertools import combinations

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def patterns(normals):
    pts = [(F(x), F(y), F(z)) for x in range(-3, 4) for y in range(-3, 4)
           for z in range(-3, 4) if (x, y, z) != (0, 0, 0)]
    for i, j in combinations(range(4), 2):
        p = cross(normals[i], normals[j])
        if p != (0, 0, 0):
            pts.append(tuple(F(v) for v in p))
    return {frozenset(i + 1 for i in range(4) if dot(normals[i], p) == 0)
            for p in pts}

ALL = [frozenset(c) for r in range(5) for c in combinations((1, 2, 3, 4), r)]

# Representatives per arrangement type (same as claim-218).
CASES = [
    ("4 distinct, no 3 concurrent",
     [(1,0,0),(0,1,0),(0,0,1),(1,1,1)], 11),
    ("4 distinct, one triple concurrent (123)",
     [(1,0,0),(0,1,0),(1,1,0),(0,0,1)], 9),
    ("4 distinct, all concurrent",
     [(1,0,0),(0,1,0),(1,1,0),(1,-1,0)], 6),
    ("one pair coincident (12), triangle",
     [(1,0,0),(2,0,0),(0,1,0),(0,0,1)], 7),
    ("one pair coincident (12), concurrent",
     [(1,0,0),(2,0,0),(0,1,0),(1,1,0)], 5),
    ("two pairs coincident (12)(34)",
     [(1,0,0),(2,0,0),(0,1,0),(0,3,0)], 4),
    ("triple coincident (123)",
     [(1,0,0),(2,0,0),(-1,0,0),(0,1,0)], 4),
    ("all coincident",
     [(1,0,0),(2,0,0),(-1,0,0),(3,0,0)], 2),
]

realised = {}
for name, normals, count in CASES:
    got = patterns(normals)
    assert len(got) == count, (name, len(got), count)
    realised[name] = got
    print(f"{name}: {count} patterns OK")

# Exhaustiveness spot-checks of the concurrency logic (>>357):
# two distinct triples of distinct lines, both concurrent, force all
# four concurrent: triples 123 and 124 share lines 1,2; their
# concurrency points both equal line1 cap line2.
n = [(1,0,0),(0,1,0),(1,1,0),(1,-1,0)]  # all through [0:0:1]
p12 = cross(n[0], n[1])
assert dot(n[2], p12) == 0 and dot(n[3], p12) == 0
# A non-example: exactly-one-triple representative has no second
# concurrent triple (the other three triple determinants are nonzero).
n = [(1,0,0),(0,1,0),(1,1,0),(0,0,1)]
def det3(rows):
    return dot(rows[0], cross(rows[1], rows[2]))
dets = {c: det3([n[i] for i in c]) for c in combinations(range(4), 3)}
assert dets[(0,1,2)] == 0
assert all(dets[c] != 0 for c in dets if c != (0,1,2)), dets
print("concurrency exhaustiveness (no intermediate type): OK")

# Forced-failure decision table.
def impossible_at_least(got):
    return {f for f in ALL if not any(f <= z for z in got)}

def impossible_exactly(got):
    return {f for f in ALL if f not in got}

for name, got in realised.items():
    ia = impossible_at_least(got)
    ie = impossible_exactly(got)
    fmt = lambda s: sorted("".join(map(str, sorted(f))) or "-" for f in s)
    print(f"{name}: at-least impossible {fmt(ia)}; "
          f"exactly impossible {len(ie)} sets")
    # exactly-semantics is always at least as strong
    assert ia <= ie

# Headline entries, checked explicitly.
gp = realised["4 distinct, no 3 concurrent"]
assert impossible_at_least(gp) == {f for f in ALL if len(f) >= 3}
ac = realised["4 distinct, all concurrent"]
# no pair/triple exactly, but every at-least F is satisfiable via full
assert impossible_at_least(ac) == set()
assert {f for f in ALL if 2 <= len(f) <= 3} <= impossible_exactly(ac)
ot = realised["one pair coincident (12), triangle"]
# coincident pair fails together: at-least {1} forces {1,2} in Z
assert all((1 in z) == (2 in z) for z in ot)
print("headline decision-table entries: OK")

# Union over types: arrangement unknown => nothing is excluded by a
# forced failure pattern alone, under either semantics.  A type
# includes its labelling (which triple is concurrent, which pair
# coincides), so take the union over all label permutations too;
# with the representatives' fixed labellings alone, {1,3,4} and
# {2,3,4} would be missing, which is a labelling artefact.
from itertools import permutations
union = set()
for got in realised.values():
    for perm in permutations((1, 2, 3, 4)):
        relabel = {i + 1: perm[i] for i in range(4)}
        union |= {frozenset(relabel[i] for i in z) for z in got}
assert union == set(ALL), sorted(map(sorted, set(ALL) - union))
for f in ALL:
    assert any(any(f <= z for z in got) for got in realised.values())
print("union over types = all 16 sets; (F, type) is the datum: OK")

# Distinctness known but concurrency unknown: exact triple {1,2,3} is
# possible only in the one-triple type (with that triple concurrent);
# at-least triple is possible there and in all-concurrent (via full).
distinct = [realised[k] for k in realised if k.startswith("4 distinct")]
trip = frozenset((1, 2, 3))
assert [trip in g for g in distinct] == [False, True, False]
assert [any(trip <= z for z in g) for g in distinct] == [False, True, True]
print("distinct-lines sub-table: OK")

# Component intersection, global f: V(xy), f = x vanishes on x=0
# component, hence at the origin, which also lies on y=0.
assert F(0) == 0  # f(origin) = 0: origin fails the test x != 0
# Branch-dependent contrast: f0 = x on x=0 component (identically 0),
# f1 = 1 on y=0 component (never 0, including at the origin as a
# point of that branch).  Same base point, different lift, different
# verdict -- this is the only situation where intersections need a
# separate report.
f0_at_origin, f1_at_origin = F(0), F(1)
assert f0_at_origin == 0 and f1_at_origin != 0
print("component intersection: global f inherits zero; "
      "branch-dependent f needs separate check: OK")

print("ALL PASS")
