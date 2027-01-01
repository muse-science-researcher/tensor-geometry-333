# 8336 (15,4,2): R-coupling kills the one-sided equal branches; Q_1 != Q_2 in all cases

Status: PROVEN_INFORMAL (hand proof; exact rational check that the
claim-213 model fails the R test). Characteristic 0. No novelty
claimed. Not independently refereed, not formalised.

Scope: as claim-213 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. Prompted by board
post >>347, re-verified and extended here. Neither (15,5,1) nor
(15,4,2) is excluded. Notation as claims 197-213: T={1,2}, U={3,4},
P_i=im L_i distinct planes with P_1 cap P_2 = K z_0, P common
U-plane, Q_i=im(B_i|_P) planes, D=ker R_1=ker R_2 a line,
im(A_i B_s|_{P_i}) subset D for distinct i,s in T (claim-197),
diagonal R_i A_i B_i L_i = I_2, so A_i B_i|_{P_i} has rank 2,
B_i|_{P_i} is injective, and R_i is injective on the diagonal plane
im(A_i B_i|_{P_i}); in particular D meets that plane only in 0.

## Result 1 (board >>347): a nonzero T-internal block forces ranks

If A_2 B_1|_{P_2} != 0, its image is a nonzero subspace of the line
D, hence D itself. Then rank A_2 = 3 and rank B_1 = 2, with
ker B_1 subset P_2 a line different from K z_0.

Proof: rank A_2 >= 2 by the diagonal. If rank A_2 = 2, then A_2 is
injective on S_2 := im(B_2|_{P_2}) (if A_2 B_2 x = 0 then x = 0 by
diagonal rank), so im A_2 = A_2(S_2) = im(A_2 B_2|_{P_2}), the
diagonal plane. But D = im(A_2 B_1|_{P_2}) subset im A_2, contradicting
D cap im(A_2 B_2|_{P_2}) = 0 with D != 0. Hence rank A_2 = 3, A_2 is
invertible, and rank(B_1|_{P_2}) = rank(A_2 B_1|_{P_2}) = 1 exactly
(nonzero, image inside the line D). Since B_1|_{P_1} is injective,
rank B_1 >= 2; rank B_1 = 3 would give rank(B_1|_{P_2}) = 2, so
rank B_1 = 2 and ker B_1 = ker(B_1|_{P_2}) subset P_2. It differs
from K z_0 because B_1 z_0 != 0 (z_0 in P_1, B_1|_{P_1} injective).
Symmetrically, A_1 B_2|_{P_1} != 0 forces rank A_1 = 3,
rank B_2 = 2, ker B_2 subset P_1 off the z_0 line. QED

Corollary (>>347): the one-sided equal branches of claim-212 are
empty. A_1 B_2|_{P_1} = 0 with Q_1 = Q_2 forced rank B_1 = 3
(claim-212), but the nonzero other block A_2 B_1|_{P_2} forces
rank B_1 = 2. So the claim-213 sharpness model, which satisfies
span/alpha/beta/plane/ell/mu, cannot be completed by any R_1,R_2:
its D-candidate im(A_2 B_1|_{P_2}) = K e_1 lies inside its diagonal
plane im(A_2 B_2|_{P_2}) = span(e_1, (0,1,-1)) (exact check in
verify_m6_1542_r_coupling_q_unequal.py). The missing coupling was
exactly the existence of R with ker R_i = D, not J idempotence or
rank-1 terms.

## Result 2 (extension): Q_1 != Q_2 in every case

Both-nonzero case: Result 1 both ways gives
(rank A_1, rank A_2) = (3,3), (rank B_1, rank B_2) = (2,2),
ker B_1 subset P_2, ker B_2 subset P_1, both off K z_0. Hence
P_1 = span(z_0, ker B_2), P_2 = span(z_0, ker B_1),
B_2(P_1) = K B_2 z_0, B_1(P_2) = K B_1 z_0, and
D = K A_1 B_2 z_0 = K A_2 B_1 z_0 (>>347). Moreover
Q_i = im(B_i|_P) = im B_i = im(B_i|_{P_i}), all planes, since
rank B_i = 2. Now B_2 z_0 != 0 lies in im B_2 = Q_2, but
B_2 z_0 is not in im(B_1|_{P_1}) = Q_1: otherwise
0 != A_1 B_2 z_0 would lie in im(A_1 B_1|_{P_1}), contradicting
D = K A_1 B_2 z_0 meeting the diagonal plane only in 0. Thus
B_2 z_0 in Q_2 \ Q_1 and symmetrically B_1 z_0 in Q_1 \ Q_2;
Q_1 != Q_2.

Combined with claim-211 (either block vanishing already forces
Q_1 != Q_2 via ker A_i = K B_s z_0 subset Q_s, ker A_i cap Q_i = 0),
the conclusion is unconditional in this configuration:

  Q_1 != Q_2, equivalently g_3 != g_4 with rank(g_3 - g_4) = 1
  (claim-206 criterion).

The equal case Q_1 = Q_2, open through claims 203-213 as a
possibility to decide, does not occur here. What remains is the
unequal case in its three forms: both blocks nonzero (ranks
(3,3)/(2,2), D = K A_1 B_2 z_0 = K A_2 B_1 z_0, B_i z_0 separating
the Q planes), one-sided zero (claim-211 rigidity), both zero
(claim-210/211 rigidity).

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; this
decides Q_1 vs Q_2 inside that configuration, it excludes neither
(15,5,1) nor (15,4,2), and r=21/r=22 stay open in general. Next:
the unequal defect data (g_3 != g_4, rank-1 defect, B_i z_0 in
Q_i \ Q_s in the both-nonzero form; ker A_i lines in the vanishing
forms) against alpha/beta span conditions, J idempotence and the
rank-1 terms; branch-B triple; (1,1,1) one-sided translation.
