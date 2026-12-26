#!/usr/bin/env python3
"""F_5 sanity check for claim-138 (docs/m6-f2-55-kernel-g-support.md).

Abstract collapsed model: a vector is (y12, yrest) in F_5^2 x F_5^2,
b depends only on yrest (b_1=b_2=0), imV = span(v0, v1) with
b(v0)=0, b(v1)=1, pi projects to yrest.
1. ker pi is either K v0 (iff v0's rest blocks vanish) or 0;
   dim imV=2, dim im pi = 1 or 2 accordingly.
2. Column collapse equivalences: for v0 != 0 (two blocks),
   g_s=0 iff the column v0_j g_s is identically zero, and
   gamma_j=0 iff v0 g_j + v1' b_j equals v1' b_j as operators
   (g_j = gamma_j l_P, l_P nonzero).
3. The three g-support types (pure A, pure B, mixed) are all
   nonempty in the abstract model.
Linear-algebra sanity check; the proof in the doc is field-independent.
"""

F = range(5)
vecs = [(x, y) for x in F for y in F]
nonzero = [v for v in vecs if v != (0, 0)]


def add(a, b):
    return ((a[0] + b[0]) % 5, (a[1] + b[1]) % 5)


def scale(c, a):
    return ((c * a[0]) % 5, (c * a[1]) % 5)


def dot(a, b):
    return (a[0] * b[0] + a[1] * b[1]) % 5


# 1. kernel of pi: y=(y12,yrest), b(y)=dot(brest,yrest)
count1 = ker_line = ker_zero = 0
for brest in nonzero:
    for v0 in [(a, r) for a in vecs for r in vecs if (a, r) != ((0, 0), (0, 0))]:
        if dot(brest, v0[1]) != 0:
            continue
        for v1 in [(a, r) for a in vecs for r in vecs]:
            if dot(brest, v1[1]) != 1:
                continue
            # imV = {s v0 + t v1}; V injective iff v0,v1 independent,
            # automatic here since b(v0)=0, b(v1)=1, v0!=0.
            ker = []
            for s in F:
                for t in F:
                    y = (add(scale(s, v0[0]), scale(t, v1[0])),
                         add(scale(s, v0[1]), scale(t, v1[1])))
                    if y[1] == (0, 0):
                        ker.append((s, t))
            # ker pi subset K v0 means t=0 for all kernel elements
            assert all(t == 0 for (s, t) in ker), (brest, v0, v1, ker)
            if v0[1] == (0, 0):
                assert len(ker) == 5, ker  # ker pi = K v0
                ker_line += 1
            else:
                assert ker == [(0, 0)], ker  # ker pi = 0
                ker_zero += 1
            count1 += 1
print(f"kernel identification OK ({count1} instances, "
      f"K v0: {ker_line}, zero: {ker_zero})")

# 2. column equivalences, v0 = (v_a, v_b) != 0, functionals on F_5^2
count2 = 0
for va in vecs:
    for vb in vecs:
        if va == (0, 0) and vb == (0, 0):
            continue
        for g in vecs:
            col_zero = all(
                scale(dot(g, x), v) == (0, 0)
                for v in (va, vb) for x in vecs)
            assert col_zero == (g == (0, 0)), (va, vb, g)
            count2 += 1
print(f"g_s=0 iff column zero OK ({count2} instances)")

# gamma: g_j = gamma*l_P on Z=F_5^3, l_P=(0,0,1); column operator
# x -> v0_j*g_j(x) + v1'_j*b_j(x); collapse iff gamma=0 (v0 != 0).
count3 = 0
for va in vecs:
    for vb in vecs:
        if va == (0, 0) and vb == (0, 0):
            continue
        for w_a in vecs[:6]:  # v1' blocks, sampled deterministically
            for gamma in F:
                for bj in [(0, 0, 1), (1, 2, 3)]:
                    collapse = True
                    for x in [(a, b, c) for a in F for b in F for c in F]:
                        gjx = gamma * x[2] % 5
                        bjx = sum(bj[k] * x[k] for k in range(3)) % 5
                        lhs = (add(scale(gjx, va), scale(bjx, w_a)),
                               add(scale(gjx, vb), scale(bjx, w_a)))
                        rhs = (scale(bjx, w_a), scale(bjx, w_a))
                        if lhs != rhs:
                            collapse = False
                            break
                    assert collapse == (gamma == 0), \
                        (va, gamma)
                    count3 += 1
print(f"gamma_j=0 iff full column collapse OK ({count3} instances)")

# 3. three support types nonempty in the abstract model
types = set()
for g1 in vecs:
    for g2 in vecs:
        for gam5 in F:
            for gam6 in F:
                if g1 == g2 == (0, 0) and gam5 == gam6 == 0:
                    continue  # g != 0
                a = (g1, g2) != ((0, 0), (0, 0))
                b = (gam5, gam6) != (0, 0)
                types.add("mixed" if a and b else "pureA" if a else "pureB")
assert types == {"pureA", "pureB", "mixed"}, types
print("three g-support types all nonempty (abstract model) OK")
print("ALL PASS")
