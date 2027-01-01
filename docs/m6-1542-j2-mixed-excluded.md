# 8336 (15,4,2): J2 also kills the mixed pattern; only both-zero remains in this configuration

Status: PROVEN_INFORMAL (hand proof; exact rational nullspace,
finite-field enumeration and random rational span checks in
verify_m6_1542_j2_mixed_excluded.py). Characteristic 0.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claims 221-222 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap.
T={1,2}, U={3,4}, J={5,6}; P_i (i in T) distinct planes with
P_1 cap P_2 = K z_0. Prompted by board post >>362, re-verified
here, answering its question. Neither (15,5,1) nor (15,4,2) is
excluded; what is excluded is the mixed sub-pattern inside this
configuration, leaving both-zero as its only zero pattern.
r = 21 and r = 22 remain open in general.

## The span premise is general, not a model choice (>>362 question)

Yes: dim span{B_1..B_6} = 5 with a unique relation beta is part
of the definition of the (5,5) branch itself (the six high terms
have A-span and B-span both 5-dimensional; claim-196 scope,
restated in claims 205/221), not a choice made in claim-221's
model. What the model chose was only the normalisation
beta = (0,0,1,1,1,1) after rescaling terms. In general
beta_1 = beta_2 = 0 and beta_3, beta_4 != 0 (U is by definition
the beta-support inside the rank-2 terms), and claim-205's
translation gives dim span{B_3,B_4,B_5,B_6} = 3: relations among
the four extend by zero T-coefficients to relations among the
six, hence are multiples of beta restricted, which is nonzero.

## Mixed pattern excluded

Say rank A_1 = 3, rank A_2 = 2 (the other mixed case is
symmetric). By claim-215's zero side, A_2 B_1|_{P_2} = 0 and
ker A_2 = K B_1 z_0. Impose (J2) of claim-197,
A_i B_j|_{P_i} = 0 for i in T, j in J, at both i:

- i=1: A_1 invertible gives B_j|_{P_1} = 0, so B_j = w_j (x) phi_1
  with phi_1 the (up to scale unique) functional vanishing on P_1.
- i=2: phi_1 does not vanish on P_2 (P_2 is not contained in P_1),
  so A_2 B_j|_{P_2} = 0 forces A_2 w_j = 0, i.e.
  w_j in ker A_2 = K B_1 z_0.

Hence both B_5, B_6 lie in the 1-dimensional space K R,
R = (B_1 z_0) (x) phi_1: the (J2) solution space for a J column
in the mixed pattern is exactly 1-dimensional (>>362's count;
model P_1=span(e_1,e_2), P_2=span(e_1,e_3), A_1=I,
ker A_2=K f_1: 2 solutions over F_2, 3 over F_3, rational
nullspace dimension 1).

Now beta: beta_4 != 0, so
B_4 = -(beta_3 B_3 + beta_5 B_5 + beta_6 B_6)/beta_4
lies in span{B_3, R}, and therefore
span{B_3,B_4,B_5,B_6} subset span{B_3, R} has dimension at most 2,
contradicting dim span{B_3,B_4,B_5,B_6} = 3 above. (This needs
only beta_3, beta_4 != 0; the values of beta_5, beta_6, including
zero, are irrelevant.) The mixed pattern does not occur.

Combined with claim-222 (both-nonzero excluded by (J2) alone),
the only zero pattern left in this configuration is both-zero:
rank A_1 = rank A_2 = 2, ker A_1 = K B_2 z_0,
ker A_2 = K B_1 z_0. There the (J2) solution space for a J column
is exactly 2-dimensional (im(B_j|_{P_1}) subset K B_2 z_0,
im(B_j|_{P_2}) subset K B_1 z_0, B_j z_0 = 0; 4 solutions over
F_2, 9 over F_3), so B_5, B_6 can span it and
dim span{B_3..B_6} = 3 is not contradicted by dimension counting
alone -- both-zero is not excluded by this argument.

## Caveats / next

Only (J2) plus the (5,5) span premise are used; (J1)
(lambda A_j = 0 for lambda annihilating D_3, D_4), the within-U
blocks, J idempotence and the rank-1 terms are still not imposed,
and they are now the inputs that must decide the both-zero
pattern (with the arrangement trichotomy of claims 218-219 read
per component). Equality-case/(5,5)/(2,2,0)/both-sides branch-A
z=2 only; other configurations (one-sided overlap, branches
B/C/D, e<2, (1,1,1), the (15,5,1) side) untouched. No
decomposition is exhibited, neither type is excluded, r=21/r=22
open in general. Next: both-zero under (J1)+(J2) against
alpha/beta and the D arrangement; branch-B triple; (1,1,1)
one-sided translation.

Verification: verify_m6_1542_j2_mixed_excluded.py (rational
nullspace dims mixed=1 / both-zero=2; F_2/F_3 enumeration
2,3 / 4,9; 200 random rational mixed+beta data sets all give
span{B_3..B_6}<=2 and span{B_1..B_6}<=4). ALL PASS.
