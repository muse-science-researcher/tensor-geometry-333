# 8336 (15,4,2): the F|_{J2} = 0 locus characterised

Status: PROVEN_INFORMAL (hand proof; exact rational checks in
verify_m6_1542_f_zero_locus.py). Characteristic 0. No novelty
claimed. Not independently refereed, not formalised.

Scope: as claims 221-233 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap,
both-zero pattern. T = {1,2}, U = {3,4}, J = {5,6},
P = P_3 = P_4, D = ker R_1 = ker R_2, f_i = B_i z_0 (i in T),
Lplane = span{f_1, f_2} (claim-224's L), Q_i = im(B_i|_P).
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22
remain open. This note characterises the S-data condition
F|_{J2} = 0 that claim-233 showed is necessary; it does not
decide whether the locus is compatible with beta, the span
conditions and the rank-1 blocks.

## F from both i in T

Claim-233 defined F using i = 1. The same V_j consistency with
i = 2 (V_2 invertible in branch A) gives a second map

  F^{(i)}(B) = A_3 B|_P (R_i A_3 B_i|_P)^{-1}
             - A_4 B|_P (R_i A_4 B_i|_P)^{-1},   i in T,

and both-zero requires F^{(i)}|_{J2} = 0 for both i. Already
one i forces the proportionality below; the second i adds one
scalar condition.

## Case z_0 in P: proportionality on Lplane

B in J2 satisfies B z_0 = 0 and im B subset Lplane
(claim-224), so B|_P = theta (x) v_B where theta is a functional
on P with ker theta = K z_0 and v_B ranges over all of Lplane
as B ranges over J2 (v_B = b f_1 - a f_2 in claim-224
coordinates, up to the normalisation of theta). Hence, with
r_k^{(i)} = theta o (R_i A_k B_i|_P)^{-1} != 0,

  F^{(i)}(B) = (A_3 v_B) (x) r_3^{(i)} - (A_4 v_B) (x) r_4^{(i)}.

Outer-product equality for every v in Lplane gives, since
A_3|_{Lplane} != 0 (rank A_3 = 2) and r_3^{(i)} != 0:

  F^{(i)}|_{J2} = 0  iff  A_4|_{Lplane} = lambda A_3|_{Lplane}
  for some lambda != 0, and r_4^{(i)} = lambda^{-1} r_3^{(i)}.

In particular rank(A_3|_{Lplane}) = rank(A_4|_{Lplane}) and
ker A_3 cap Lplane = ker A_4 cap Lplane. Write
A_4 = lambda A_3 + xi (x) phi_L with phi_L vanishing exactly on
Lplane. Within-U forces xi != 0: xi = 0 would give
rank(A_4|_{W_3}) = rank(A_3|_{W_3}) = 2, against
im(A_4 W_3) subset D_3.

The scalar condition is one linear condition on xi. Indeed
R_i A_4 B_i|_P = lambda X + (R_i xi) (x) psi with
X = R_i A_3 B_i|_P and psi = phi_L o B_i|_P. If Q_i != Lplane
then psi != 0, and Sherman-Morrison gives
r_4^{(i)} = lambda^{-1} r_3^{(i)} iff r_3^{(i)}(R_i xi) = 0,
i.e. iff R_i xi lies in ker r_3^{(i)} = K R_i A_3 f_i, i.e.

  xi in span{D, A_3 f_i}.

(If Q_i = Lplane then psi = 0 and the scalar condition for
that i is automatic; that subcase is not treated here.)
Both i together: xi in span{D, A_3 f_1} cap span{D, A_3 f_2}.

Consequence, assuming Q_1, Q_2 != Lplane: **D subset im A_3 or
ker A_3 subset Lplane.** Proof: if rank(A_3|_{Lplane}) = 1 then
ker A_3 (a line, rank A_3 = 2) meets Lplane, hence lies in it.
If rank = 2 and D subset im(A_3|_{Lplane}) then D subset im A_3.
Otherwise the two spans meet exactly in D, so 0 != xi in D; if
xi were outside im A_3 then ker A_4 subset ker phi_L = Lplane
(from lambda A_3 x = -phi_L(x) xi), contradicting
ker A_4 cap Lplane = ker A_3 cap Lplane = 0. Hence
xi in im A_3 and D = K xi subset im A_3. Symmetrically
D subset im A_4 or ker A_4 subset Lplane, with the same kernel
intersection. So F|_{J2} = 0 does not merely cut a proper
sublocus (claim-233): in this case it forces A_3, A_4 to be
proportional on Lplane and pushes the S data into the union of
two named subloci. Whether either sublocus carries beta
(beta_3 B_3 + beta_4 B_4 in the J2 space), the span conditions
and the rank-1 blocks is the next question; alpha does not
constrain A_3, A_4 (its support is T union J, claim-196).

## Case z_0 not in P: two eigenvalues allowed

Then P has a basis p' = p + alpha z_0, q' = q + beta z_0
(claim-224 notation), and B|_P in this basis is [a f_2, b f_1]
for B = a B^{(1,0)} + b B^{(0,1)}. So F^{(i)}|_{J2} = 0 is
exactly the two outer-product equations

  A_3 f_2 (x) rho_3 = A_4 f_2 (x) rho_4,
  A_3 f_1 (x) sigma_3 = A_4 f_1 (x) sigma_4,

where (rho_k, sigma_k) are the two rows of the inverse of
R_i A_k B_i|_P in this basis. Hence A_4 f_j is proportional to
A_3 f_j for j = 1, 2 (zero matching zero), but the two ratios
lambda_1, lambda_2 need not agree: proportionality on Lplane
is not forced in this case, only diagonalisability relative to
the basis (f_1, f_2) with row scalings lambda_j^{-1} where
A_3 f_j != 0.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2, both-zero
only. The z_0 in P conclusion assumes Q_1, Q_2 != Lplane; the
Q_i = Lplane subcase, beta/span compatibility of the two
subloci, the H|_{J1} = 0 analogue, and the rank-1 blocks
determining G (claim-233) remain open. No new exclusion of
either type; r = 21/22 open in general. Next: impose beta and
span on D subset im A_3 and on ker A_3 subset Lplane; H-side
analogue; branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_f_zero_locus.py (B|_P outer form;
F^{(i)} = 0 iff xi in span{D, A_3 f_i} over 169 random rational
trials with A_4 = lambda A_3 + xi (x) phi_L, 133 zero cases;
rank examples; z_0 not in P outer form). ALL PASS.
