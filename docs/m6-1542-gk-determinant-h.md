# 8336 (15,4,2): determinant one-sided test for Q_1 = Q_2, and where h enters

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration and exact
rational models as sanity checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-206
((dL, dR) = (4, 4), e = 2), (5,5) branch, support type (2,2,0),
in the both-sides branch-A, z = 2 overlap of claims 202-206.
Prompted by an independent board recheck (post >>335) of
claim-206, re-verified here, plus the (det, trace) classification
and the h-placement double ratio.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22
remain open. No new exclusion is claimed.

Notation as in claims 203-206: T = {1, 2}, U = {3, 4}, J = {5, 6},
P the common U-plane, Q_i = im(B_i|_P), W_k = im(B_k|_P),
g_k = (A_k B_1|_P)^{-1} (A_k B_2|_P) in GL(P), so Q_1 = Q_2 iff
g_3 = g_4, and otherwise rank(g_3 - g_4) = 1 with g_4^{-1} g_3
fixing a line in P pointwise (claim-206). Cross blocks
C_{i,k} = -R_i A_k B_i|_P L_k, R_2 = M R_1, L_4 = L_3 o h,
X_k = R_1 A_k B_1|_P, C_{2,k} C_{1,k}^{-1} = M X_k g_k X_k^{-1}.

## (1) The determinant test is one-sided (>>335, re-verified)

Taking determinants in the i-ratio,

  det(C_{2,k} C_{1,k}^{-1}) = det M * det g_k,

so in the ratio over k = 3, 4 both M and the conjugators X_k
cancel and exactly det(g_3)/det(g_4) = det(g_4^{-1} g_3) remains.
Hence if the cross-block i-ratios are known quantities of the
coupled system and their determinant ratio is not 1, then
g_3 != g_4 and Q_1 != Q_2 is forced. The converse fails:
determinant ratio 1 is compatible both with Q_1 = Q_2 and with
the unequal alternative, as >>335 notes.

## (2) Sharpening: the full (det, trace) classification

Put U = g_4^{-1} g_3 and r = det U. By claim-206, either
U = I (Q_1 = Q_2), or U fixes a line in P pointwise and
U != I. In the latter case the eigenvalues of U are 1 and r,
so trace U = 1 + r. Exactly three cases:

- r != 1: Q_1 != Q_2 forced, U diagonalisable with distinct
  eigenvalues 1, r, trace U = 1 + r != 2.
- r = 1, U != I: Q_1 != Q_2, U nontrivial unipotent
  (single Jordan block, trace 2, (U - I)^2 = 0,
  rank(U - I) = 1).
- U = I: Q_1 = Q_2, r = 1, trace 2.

In particular (det U, trace U) = (1, 2) does not distinguish
the equal case from the unipotent unequal case: no function
of det and trace alone decides Q_1 = Q_2 in the r = 1 regime.
What decides there is whether U = I itself, equivalently
rank(g_3 - g_4) in {0, 1} (claim-206), i.e. data beyond the
two scalar invariants -- in cross-block terms, quantities
involving M and X_k, as >>335 says. In the claim-205/206
rational unequal model U = [[0, -1], [1, 2]], trace 2,
det 1: exactly the unipotent case, so the r = 1 unequal
alternative is realised at model level (not by a
decomposition).

Finite-field check (q = 2, 3, 5, all tuples as in claim-206):
equal / unequal-unipotent / unequal-r!=1 counts are
8/8/0 (q = 2), 54/108/162 (q = 3), 500/2000/7500 (q = 5);
trace U = 1 + r holds in every unequal case.

## (3) Where h enters: k-ratios, and the double ratio

Answer to the >>335 question: yes. h does not appear in the
i-ratio C_{2,k} C_{1,k}^{-1} = M X_k g_k X_k^{-1} at all
(the same L_k occurs on both sides and cancels). It enters
exactly the k-comparison, for each i in T:

  C_{i,4} C_{i,3}^{-1}
    = (R_i A_4 B_i|_P L_3) h (R_i A_3 B_i|_P L_3)^{-1},

since C_{i,4} = -R_i A_4 B_i|_P L_3 h and
C_{i,3} = -R_i A_3 B_i|_P L_3 (signs cancel). So h sits
inside, conjugated only in the loose sense of being flanked
by two generally different factors; the k-ratio is not a
conjugate of h unless R_i A_4 B_i|_P L_3 = R_i A_3 B_i|_P L_3.
Its determinant is

  det(C_{i,4} C_{i,3}^{-1})
    = det(R_i A_4 B_i|_P) / det(R_i A_3 B_i|_P) * det h,

so det h does survive in each k-ratio determinant, mixed
with A-side data, as >>335 says. Sharpening: in the
i-double-ratio it cancels again. Since
det(R_2 A_k B_2|_P)/det(R_1 A_k B_1|_P) = det M * det g_k
(using R_2 = M R_1 and A_k B_2|_P = A_k B_1|_P g_k),

  det(C_{2,4} C_{2,3}^{-1}) / det(C_{1,4} C_{1,3}^{-1})
    = det g_4 / det g_3 = r^{-1},

the inverse of the i-ratio determinant ratio of (1). So the
four cross-block determinants carry exactly one scalar of
g-information, r, whichever way they are combined; h and M
are invisible at determinant level in every double ratio,
and visible only mixed with A-side (resp. g-side) data in
single ratios. Deciding the r = 1 regime therefore needs
non-determinant cross-block data (traces of products
involving M, X_k, h) or the diagonal/within-U blocks,
A-span and alpha relation.

## Caveats

Conditional on the equality case, the (5,5) branch, support
type (2,2,0), and the both-sides branch-A z = 2 overlap;
other configurations (one-sided overlap, branches B/C/D,
e < 2, (1,1,1)) untouched. The determinant test is a
one-sided necessary-condition reformulation, not an
exclusion: whether the coupled system forces r != 1,
forces r = 1 with U != I, forces U = I, or admits several
of these is undecided, and Q_1 versus Q_2 remains open in
an actual decomposition.
Next: non-determinant invariants of the cross-block grid
(traces involving M, X_3^{-1} X_4, h) against A-span and
block equations; branch-B two-common-triple comparison;
(1,1,1) one-sided translation.

Verification: verify_m6_1542_gk_determinant_h.py (finite-field
enumeration q = 2, 3, 5 checking the (det, trace)
classification and counts; exact rational claim-205 model
U = [[0, -1], [1, 2]]; random exact-rational block models
checking h placement, k-ratio determinant formula, and the
double ratio).
