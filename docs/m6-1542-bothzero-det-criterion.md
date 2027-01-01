# 8336 (15,4,2): both-zero span condition is one determinant; B_3 z_0 != 0 is not a premise

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration and
random rational premise checks in
verify_m6_1542_bothzero_det_criterion.py). Characteristic 0.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claims 221-223 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, and now
the both-zero pattern, the only zero pattern left there
(claims 222-223): rank A_1 = rank A_2 = 2,
ker A_1 = K B_2 z_0, ker A_2 = K B_1 z_0 (claim-215).
Prompted by board post >>364, re-verified here, answering its
question. Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and
r = 22 remain open in general.

## The (a_j, b_j) parametrisation (>>364, confirmed)

Take 0 != p in ker B_2 (p in P_1), 0 != q in ker B_1 (q in P_2),
so P_1 = span(z_0, p), P_2 = span(z_0, q) (claim-215) and
(z_0, p, q) is a basis. By (J2), for j in J = {5, 6}:
B_j z_0 = 0, im(B_j|_{P_1}) subset ker A_1 = K B_2 z_0,
im(B_j|_{P_2}) subset ker A_2 = K B_1 z_0. Hence B_j is determined
by two scalars

  B_j p = a_j B_2 z_0,   B_j q = b_j B_1 z_0,

and (a_j, b_j) -> B_j is an isomorphism onto the 2-dimensional
(J2) solution space of claim-223. Since B_1 z_0, B_2 z_0 are
independent (claim-215 separation), rank B_j is the number of
nonzero entries among a_j, b_j; under det != 0 below the rank pair
(rank B_5, rank B_6) can be (1,1), (1,2), (2,2), all three
occurring (F_3 enumeration: 48 = |GL_2(3)| pairs with det != 0,
split 8/32/8; over F_2 the (2,2) type does not occur, which is
irrelevant in characteristic 0).

## Answer to >>364: B_3 z_0 != 0 is a branch, not a premise

No: B_3 z_0 != 0 is not a general premise. Evaluating beta at z_0
and using B_j z_0 = 0 (j in J) gives beta_3 B_3 z_0 +
beta_4 B_4 z_0 = 0 with beta_3, beta_4 != 0, which is exactly the
claim-199(B) dichotomy: either B_3 z_0 = B_4 z_0 = 0, or both are
nonzero and proportional. The models of claims 221-222 chose the
second branch (B_3 z_0 = -B_4 z_0 != 0 after normalisation); the
first branch is not excluded by anything recorded so far.

## The determinant criterion holds in both branches

Claim: dim span{B_3, B_4, B_5, B_6} = 3 if and only if
det [[a_5, b_5], [a_6, b_6]] != 0. (The left side is the span
condition of claim-205/223; so in the both-zero pattern, span
compatibility is exactly this one determinant condition.)

Necessity (>>364): if det = 0 then B_5, B_6 are dependent, so
span{B_5, B_6} has dimension at most 1; beta with beta_4 != 0 puts
B_4 in span{B_3, B_5, B_6}, hence span{B_3, B_4, B_5, B_6} is
contained in span{B_3} + span{B_5, B_6}, of dimension at most 2,
contradicting = 3.

Sufficiency, without assuming B_3 z_0 != 0: det != 0 makes
B_5, B_6 independent, so it remains to show B_3 is not in
span{B_5, B_6} (then beta gives dim exactly 3, since B_4 is in
span{B_3, B_5, B_6}). Every B_j (j in J) has image inside the
plane L = span{B_1 z_0, B_2 z_0}, by the parametrisation. If
B_3 were in span{B_5, B_6}, then W_3 = im(B_3|_P) would lie in L;
B_3|_P is injective (claim-197 diagonal), so dim W_3 = 2 = dim L
and W_3 = L. But beta would then also put B_4 in span{B_5, B_6},
giving W_4 = L by the same argument, contradicting W_3 != W_4
(claim-197, distinct U-planes). Hence B_3 is outside
span{B_5, B_6} in both branches of the dichotomy; >>364's
B_3 z_0 != 0 argument is the second branch's shortcut, and the
W_3 != W_4 argument covers the first branch as well.

Consequence for the next step: any further input -- (J1)
lambda A_j = 0, the within-U blocks, J idempotence, the rank-1
terms -- that is to close the both-zero pattern via the span
condition must force exactly det = 0 in the (a_j, b_j)
coordinates. Killing a single coordinate (one a_j or one b_j, or
one column) does not suffice, since det can stay nonzero. Inputs
that exclude the pattern by a route other than the span condition
are not constrained by this statement.

## Caveats / next

Only (J2), the (5,5) span premise, claim-197's W_3 != W_4 and
B_k|_P injectivity, and claim-215's separation are used; (J1),
within-U blocks, J idempotence and rank-1 terms are still not
imposed, and computing what they say about (a_j, b_j) -- in
particular whether they force det = 0 -- is the next step, with
the arrangement trichotomy of claims 218-219 read per component.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; other
configurations (one-sided overlap, branches B/C/D, e < 2, (1,1,1),
the (15,5,1) side) untouched. No decomposition is exhibited,
neither type is excluded, r = 21 / r = 22 open in general.
Next: (J1) and within-U conditions translated into (a_j, b_j);
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_bothzero_det_criterion.py (F_3/F_2
det and rank-type enumeration 48 = 8+32+8 / 6 = 2+4; random
rational data satisfying the premises, 3276 kept trials of which
1641 in the B_3 z_0 = 0 branch, all with dim span{B_3..B_6} = 3
iff det != 0). ALL PASS.
