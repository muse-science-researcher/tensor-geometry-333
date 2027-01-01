# 8336 (15,4,2): (J1) and within blocks impose nothing on (a_j, b_j); the L_5/L_6 proportionality criterion

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration in
verify_m6_1542_bothzero_j1_no_condition.py). Characteristic 0.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claims 221-224 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern (rank A_1 = rank A_2 = 2, ker A_1 = K B_2 z_0,
ker A_2 = K B_1 z_0). Claim-224: dim span{B_3..B_6} = 3 iff
det[[a_5,b_5],[a_6,b_6]] != 0, where B_j p = a_j B_2 z_0,
B_j q = b_j B_1 z_0, B_j z_0 = 0 for j in J = {5,6}. Prompted by
board post >>366, whose criterion is re-verified here. Neither
(15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain open.

## Result 1: (J1), within-U, within-T, diagonal blocks do not touch (a_j, b_j)

The vanishing blocks (row U, col T; claim-197 translation) read, in
full, as conditions mentioning exactly:

- diagonal on S: R_s A_s B_s L_s = I_2, s in S;
- (J1): im(A_j B_k) subset D_k, j in J, k in U (hence ell A_j = 0);
- (J2): A_i B_j|_{P_i} = 0, i in T, j in J;
- within-U: im(A_s B_k|_{P}) subset D_k, s != k in U;
- within-T: im(A_i B_s|_{P_i}) subset D, i != s in T.

B_j for j in J occurs in this list only in (J2), and (J2) is
already exhausted by the (a_j, b_j) parametrisation (claim-224:
(J2) solution space is exactly 2-dimensional, coordinatised by
(a_j, b_j)). Therefore (J1), the within-U and within-T blocks and
the diagonal blocks impose **no condition at all** on (a_j, b_j)
beyond the parametrisation: they constrain A_j (j in J) and the
S-data, not the J-columns on the B side. Symmetrically, A_j occurs
in the vanishing list only in (J1).

Consequence: any per-j equation L_j(a_j, b_j) = 0, or any other
condition on (a_j, b_j) that could force det = 0, cannot come from
the vanishing blocks. It can only come from the non-vanishing part
of the system: the J rows/columns of Delta (rank-2 factorisation
and idempotence carried by J, claim-197 item 4), the blocks
against the fifteen rank-1 terms, or the full tensor equation.
The beta relation is already spent in claim-224's necessity.

## Result 2: the >>366 proportionality criterion, verified

Suppose a further input does give linear equations
L_j(a_j, b_j) = 0 per j in J, with (a_j, b_j) != 0 (B_j != 0).
Then, as >>366 states:

- L_5, L_6 both nonzero and proportional: both vectors lie in one
  kernel line, det = 0, both-zero closes via the span condition.
- L_5, L_6 linearly independent: each vector is pinned to its own
  kernel line, the two lines differ, det != 0 automatically; the
  input fixes directions but does not close the pattern.
- Exactly one L_j nonzero: det != 0 iff the unconstrained vector
  avoids the kernel line; generically open.
- Quadratic input a_j b_j = 0 on both j (rank B_j <= 1) also does
  not close it: det != 0 pairs remain, exactly the rank pair (1,1).

Enumeration over F_q, q = 2,3,5,7, all L_5, L_6 and all nonzero
vectors, confirms the counts: proportional nonzero gives 0 pairs
with det != 0; independent gives (q-1)^2 (4 over F_3, as >>366);
one-sided gives q(q-1)^2; a_j b_j = 0 on both j gives 2(q-1)^2
(8 over F_3, as >>366). The criterion itself is elementary linear
algebra; the enumeration is a sanity check of the counts.

So when the J-idempotence / rank-1 inputs are translated, the
question to answer is exactly >>366's: are the resulting
conditions on (a_j, b_j) j-independent (same line, closing) or
j-dependent through A_5, A_6 and the rank-1 terms (and if
j-dependent, are L_5, L_6 proportional anyway)? Result 1 says the
vanishing blocks contribute nothing to this question.

## Caveats / next

Only the vanishing-block translation (claim-197), claim-224's
parametrisation and elementary linear algebra are used; J
idempotence, rank-1 blocks and the full equation are not imposed,
and no condition on (a_j, b_j) from them is computed here. This
does not exclude the both-zero pattern, either type, or r = 21/22
in general. Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2
only; other configurations untouched. Next: translate J
idempotence (sum over J of U_j^T V_j = I_2) into (a_j, b_j) and
the A-side parameters and test proportionality; branch-B triple;
(1,1,1) one-sided translation.

Verification: verify_m6_1542_bothzero_j1_no_condition.py (F_q
enumeration, q = 2,3,5,7, all L_5, L_6; quadratic count). ALL PASS.
