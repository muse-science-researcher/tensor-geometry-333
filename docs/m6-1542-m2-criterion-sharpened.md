# 8336 (15,4,2): m=2 criterion sharpened; nonhomogeneous both signs; parameters

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration in
verify_m6_1542_m2_criterion_sharpened.py). Characteristic != 2.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claims 221-227 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern, M with rows v_5, v_6 and claim-224's criterion
(dim span{B_3..B_6} = 3 iff det M != 0). Board post >>372 sharpened
claim-227 in three places; each is re-verified here, and the
parameter case is completed with the generic/special distinction.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain
open. The J-idempotence translation itself is not computed here.

## Result 1: m = 2, exact equivalence (>>372, verified)

For two homogeneous equations v^T S_k w = 0 (k = 1, 2), put
A(v) = the matrix with rows (S_1^T v)^T, (S_2^T v)^T,
Q(v) = det(S_1^T v, S_2^T v), d(v) = (v^T S_1 v, v^T S_2 v).
Then a solution with det(v, w) != 0 exists iff there is v != 0 with

  Q(v) = 0 and (rank A(v) = 0 or d(v) != 0).

This is claim-227 Result 1 specialised: Q(v) = 0 is rank A(v) <= 1;
rank 0 always works, rank 1 works iff some diagonal value is
nonzero (the simultaneous kernel line is then not K v), and rank 1
with d(v) = 0 gives kernel exactly K v. In particular Q-isotropy
alone is not sufficient: E_12/E_21 has Q = -xy, zeros only on the
axes, where rank A = 1 and d = 0, so it closes over every field.
>>370's example S_1 = I, S_2 = [[0,-1],[1,1]]: over F_7,
v = (3,1) has Q(v) = 0 and d(v) = (3,1) != 0; det != 0 solutions
number 72 over F_7 and 288 over F_13, and 0 over F_5 and F_11
(enumeration). Equivalence checked for all pairs (S_1, S_2) over
F_3 and 2000 sampled pairs over F_5.

## Result 2: nonhomogeneous, both signs occur (>>372, verified)

For v^T S w = c != 0 with symmetric part of S nonzero (claim-227
Result 3, third case), solutions with det = 0 and with det != 0
both always exist, so the single equation decides neither sign.
Proof: some u has u^T S u != 0. Fixing v = u, the solution set in w
is an affine line containing (c / u^T S u) u (det = 0); its
direction is perpendicular to S^T u, and if the direction were
parallel to u then (S^T u).u = u^T S u would be 0, contradiction.
Hence the line is not contained in K u and contains w off K u
(det != 0). Verified for all S, c = 1, over F_5 and F_7: symmetric
part nonzero gives both det = 0 and det != 0 solutions; nonzero
antisymmetric gives a single nonzero det value; S = 0 gives none.

## Result 3: parameters -- function field per component, generic vs special

If the S_k depend on parameters, the verdict on each irreducible
component is read over that component's function field K, not over
Q: for m = 2, Q is a binary quadratic form over K. If Q is not
identically zero, its K-rational zero lines exist iff its
discriminant is a square in K (discriminant 0 giving one double
line); e.g. Q = x^2 - a y^2 turns on whether a is a square in K.
On each rational zero line one must still check rank A = 0 or
d != 0 (both are well-defined on the line: rank is scale-invariant,
d scales by the square of the scalar). If Q is identically zero,
rank A <= 1 everywhere and the check is whether some v has
rank A(v) = 0 or d(v) != 0.

Caveat (generic vs special): a verdict over K is a generic verdict
on the component. A det != 0 solution over K specialises to all
but a proper closed subset; conversely, closure over K does not
rule out det != 0 solutions on special subloci where the S_k
degenerate. Example: S_1 = t E_12, S_2 = E_21 closes for every
t != 0 (it is E_12/E_21 up to scale) and over Q(t), but at t = 0
the first equation vanishes and det != 0 solutions exist
(144 of them over F_5). So the translation report must state, per
component, the generic verdict and separately any special sublocus
where rank A, Q, or d degenerates further.

## Reporting checklist, updated

In addition to claims 226-227 (i)-(vii): (viii) for parametrised
translations, per irreducible component: the function field K,
whether disc(Q) is a square in K, rank A and d on each rational
zero line of Q (or Q identically zero), and the special subloci
where the generic verdict may flip.

## Caveats / next

Only elementary linear algebra and claim-224 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against claims 225-228;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_m2_criterion_sharpened.py
(example counts F_5/F_7/F_11/F_13, m=2 equivalence all pairs F_3
and sampled F_5, nonhomogeneous all S over F_5/F_7, specialisation
example t = 0 vs t != 0 over F_5). ALL PASS.
