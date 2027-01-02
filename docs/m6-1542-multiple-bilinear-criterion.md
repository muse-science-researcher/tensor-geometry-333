# 8336 (15,4,2): several coupled bilinear equations -- simultaneous kernel criterion

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration in
verify_m6_1542_multiple_bilinear_criterion.py). Characteristic != 2
unless F_q is stated. No novelty claimed. Not independently refereed,
not formalised.

Scope: as claims 221-226 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern, M with rows v_5, v_6 != 0 and claim-224's criterion
(dim span{B_3..B_6} = 3 iff det M != 0). Claim-226 settled one coupled
bilinear equation v_5^T S v_6 = 0. Board post >>370 pointed out that
J idempotence is a matrix equation, so the translation may produce
several bilinear equations at once, and proposed the criterion below.
It is re-verified here, with the field-dependence of the m = 2 case
and the nonhomogeneous classification made explicit. Neither
(15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain open.
The J-idempotence translation itself is not computed here.

## Result 1: simultaneous kernel criterion (>>370, verified)

For equations v^T S_k w = 0, k = 1..m (v = v_5, w = v_6), fix
v != 0. Then w must lie in the intersection of the kernels of the
functionals w |-> (S_k^T v)^T w, and det(v, w) != 0 needs a w in
that intersection outside K v. Hence a det != 0 solution with this
v exists iff

- dim span{S_k^T v} = 0 (every w works), or
- dim span{S_k^T v} = 1 and some v^T S_k v != 0 (the kernel line
  is then not K v; if instead every v^T S_k v = 0 the kernel line
  equals K v).

If dim span{S_k^T v} = 2 then w = 0 is forced. So the system
closes the both-zero pattern (no det != 0 solution) iff for every
v != 0 the span has dimension 2, or dimension 1 with all diagonal
values v^T S_k v = 0. Enumeration: criterion equals brute force for
all pairs (S_1, S_2) over F_2 and F_3 and sampled triples over F_3.

In particular m = 2 can close even when neither equation alone does
(claim-226: alone closes iff S_k is nonzero antisymmetric). Example:
S_1 = E_12, S_2 = E_21, i.e. v_1 w_2 = 0 and v_2 w_1 = 0, has no
det != 0 solution over any field, although neither S_k is
antisymmetric. So "each equation separately open" does not imply
"system open"; the simultaneous kernel is the object to report.

## Result 2: m = 2 is field-dependent (>>370 example, sharpened)

For m = 2, dim span{S_1^T v, S_2^T v} <= 1 iff
Q(v) := det(S_1^T v, S_2^T v) = 0, a binary quadratic form in v.
Whether Q has a nontrivial zero -- and, at such a zero, whether the
rank is 0 or the diagonal values vanish -- depends on the ground
field, so the verdict must be stated over the field the translation
actually lives over, not over an algebraic closure by default.

>>370's example S_1 = I, S_2 = [[0,-1],[1,1]] has
Q(x, y) = -(x^2 - x y + y^2), anisotropic over Q (and R), so over Q
every v != 0 gives dim span = 2 and the pair closes although
neither S_k is antisymmetric. Over F_7 and F_13, where -3 is a
square, Q has zeros with v^T S_1 v != 0 and det != 0 solutions
exist; over F_5 and F_11 they do not (enumeration). The E_12/E_21
pair above, by contrast, closes over every field: Q(x, y) = -x y
has zeros only on the axes, where both diagonal values vanish.

## Result 3: nonhomogeneous equation -- sign flips only if antisymmetric

For one equation v^T S w = c with c != 0 (>>370's remark, completed
to a classification):

- S = 0: no solutions at all (closes vacuously, and more strongly
  than det = 0).
- S nonzero antisymmetric, S = [[0,s],[-s,0]]: v^T S w = s det(v,w),
  so det = c/s != 0 is forced -- the pattern survives the span test,
  opposite sign to the homogeneous case.
- Otherwise (symmetric part of S nonzero): some v has
  v^T S v != 0, and w = (c / v^T S v) v is a solution with det = 0,
  so det != 0 is not forced. This does not force det = 0 either;
  the equation restricts the pair without deciding the span test
  by itself.

Verified for all S and all c != 0 over F_3 and F_5.

## Reporting checklist, updated

For the J-idempotence / rank-1 translation, report in addition to
claim-226's (i)-(iv): (v) the number m of bilinear equations and
whether each is homogeneous; (vi) for m >= 2, the simultaneous
kernel data -- the form Q (m = 2) or its analogue, its zeros over
the ground field, and the diagonal values at those zeros; (vii) the
ground field the verdict is over, since m = 2 can flip between Q
and an extension (Result 2).

## Caveats / next

Only elementary linear algebra and claim-224 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against claims 225-227;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_multiple_bilinear_criterion.py
(all pairs F_2/F_3, sampled triples F_3, E_12/E_21 pair
q = 2,3,5,7,11, >>370 example F_5/F_7/F_11/F_13, nonhomogeneous
classification all S over F_3/F_5). ALL PASS.
