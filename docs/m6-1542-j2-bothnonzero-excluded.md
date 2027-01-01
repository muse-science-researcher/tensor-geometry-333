# 8336 (15,4,2): J2 kills the both-nonzero pattern; B_T z0 != 0 was already forced, and the repaired span datum still does not decide the ell tests

Status: PROVEN_INFORMAL (hand proof combining claims 197/214/215;
exact rational models in verify_m6_1542_j2_bothnonzero_excluded.py).
Characteristic 0. No novelty claimed. Not independently refereed,
not formalised.

Scope: as claim-221 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. T={1,2}, U={3,4},
J={5,6}; P common U-plane, P_i (i in T) distinct planes with
P_1 cap P_2 = K z_0, Q_i = im(B_i|_P), D = ker R_1 = ker R_2,
ell_k the left kernel of a rank-2 A_k. Neither (15,5,1) nor
(15,4,2) is excluded; the mixed and both-zero patterns are not
excluded either. What is excluded is one sub-pattern (both-nonzero)
inside this configuration, by a coupling equation claims 216-221
had not yet imposed.

## Result 1: B_T z_0 != 0 is forced, not open; claim-221's datum repaired

Claim-221 left open whether the block equations force B_T z_0 != 0,
its B datum having B_1 z_0 = B_2 z_0 = 0. They do, and already at
the diagonal level: R_i A_i B_i L_i = I_2 makes B_i|_{P_i}
injective, and 0 != z_0 in P_i, so B_i z_0 != 0 for i in T
(claim-214); claim-215 sharpens this to B_1 z_0 in Q_1\Q_2,
B_2 z_0 in Q_2\Q_1, ker B_1 subset P_2, ker B_2 subset P_1, both
kernel lines off K z_0. So claim-221's B datum, as written, is
incompatible with the diagonal blocks in its T-columns.

The incompatibility is repairable without losing anything: changing
only the third columns to B_1 z_0 = f_1, B_2 z_0 = f_3 (with
P = span(e_1,e_2), z_0 = e_3, P_1 = span(e_2,e_3),
P_2 = span(e_1,e_3), Q_1 = span(f_1,f_2), Q_2 = span(f_2,f_3);
B_3..B_6 unchanged) keeps B ranks (2,2,3,3,2,2), the full B-span
with unique relation beta = (0,0,1,1,1,1), B_i|_P injective for
i in S, Q_1,Q_2,W_3,W_4 pairwise distinct, B_J z_0 = 0,
B_3 z_0 = -B_4 z_0 != 0, and now also the claim-215 separation and
kernel positions, B_i|_{P_i} injective, and the exact T-internal
block pattern: in both-nonzero im(A_1 B_2|_{P_1}) =
im(A_2 B_1|_{P_2}) = D, in mixed im(A_1 B_2|_{P_1}) = D and
A_2 B_1|_{P_2} = 0 (ker A_2 = K f_1 = K B_1 z_0). With the
claim-220 A tables, all 4 both-nonzero and all 8 mixed ell patterns
still occur with both spans imposed. So spans + diagonal +
T-internal data still do not decide any ell test; the deciding
input is genuinely in the J / within-U / rank-1 coupling.

## Result 2: imposing J2 alone excludes both-nonzero, constrains mixed

The weakest coupling family is (J2) of claim-197,
A_i B_j|_{P_i} = 0 for i in T, j in J. It applies in the overlap
unchanged: U is supported exactly on U, so Delta_{j,i} = V_j U_i^T
= 0, while the principal-block formula gives
Delta_{j,i} = -R_j A_i B_j L_i with R_j an isomorphism and
im L_i = P_i. (This is claim-197's derivation; the supports
V_U = 0, U_T = 0 are the same in the branch-A overlap.)

- Both-nonzero pattern: rank A_1 = rank A_2 = 3 (claim-215), so
  (J2) gives B_j|_{P_1} = B_j|_{P_2} = 0 for each j in J. P_1, P_2
  are distinct planes, P_1 + P_2 = Z, hence B_j = 0, contradicting
  B_j != 0 (term j nonzero; claim-197's parenthetical). The
  both-nonzero pattern does not occur. Its two cross ell tests
  ell_3(D), ell_4(D) are therefore moot in this configuration --
  not decided as pairings, but the pattern carrying them is gone.
- Mixed pattern (say rank A_1 = 3, rank A_2 = 2): (J2) at i=1
  forces B_j|_{P_1} = 0 for both j in J, hence rank B_j <= 1 and
  B_j z_0 = 0; with beta normalised as in the models,
  rank(B_3 + B_4) = rank(B_5 + B_6) <= 1, since B_5, B_6 both
  vanish on the plane P_1 and factor through the 1-dimensional
  quotient. In particular claim-221's J datum (rank B_5 = rank
  B_6 = 2) cannot be completed in the mixed pattern either; a
  mixed model must be rebuilt with rank-(<=1,<=1) J columns.
  Mixed itself is not excluded: rank(B_3+B_4) <= 1 is compatible
  with B_3 z_0 = -B_4 z_0 != 0 and W_3 != W_4 a priori.
- Both-zero pattern: rank A_i = 2 with distinct kernels
  ker A_1 = K B_2 z_0, ker A_2 = K B_1 z_0, so (J2) only returns
  B_j z_0 = 0 (claim-197 dichotomy case (i)). Untouched by this
  argument.

So of the three zero patterns of claims 215-221, only mixed and
both-zero remain in this configuration, and mixed now carries the
extra necessary conditions rank B_J <= 1, rank(B_3+B_4) <= 1
(up to beta coefficients). This is a combination of already-public
inputs (197's dichotomy remark + 215's rank table), not recorded
in claims 216-221, which kept both-nonzero live under span
conditions alone.

## Caveats / next

Only (J2) is imposed in Result 2; (J1) (im(A_j B_k) subset D_k,
hence lambda A_j = 0 for lambda annihilating D_3, D_4), the
within-U blocks, J idempotence and the rank-1 terms are not.
Result 1's models use the specific alpha/beta coefficients
(1,1,0,0,1,1) / (0,0,1,1,1,1) of claims 220-221; other
coefficients are not claimed. No decomposition is exhibited,
neither type is excluded, r=21/r=22 open in general. Next: mixed
pattern rebuilt under rank B_J <= 1 and rank(B_3+B_4) <= 1 against
B-span/beta and W_3 != W_4, plus (J1)/lambda A_j = 0 against alpha
(lambda(alpha_1 A_1 + alpha_2 A_2) = 0); both-zero under (J1)+(J2);
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_j2_bothnonzero_excluded.py (exact rational: repaired
B datum, both spans, T-internal images, all 4 + 8 ell patterns,
J2 violation / rank bound in the span datum). ALL PASS.
