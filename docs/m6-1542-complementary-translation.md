# 8336 (15,4,2) complementary case in (2,2,0): translation to A/B conditions

Status: PROVEN_INFORMAL (hand proof; explicit rational example as a
consistency check for the translated block conditions). Characteristic
0, exact decomposition of 3x3 matrix multiplication. No novelty
claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-196
((dL, dR) = (4, 4), e = 2), (5,5) branch, support type (2,2,0), in
the complementary doubly-concentrated configuration of claim-195:
exactly two V-dropping and two U-dropping terms, complementary.
By claim-196 the V-dropping pair is T (A-relation support on the
singular terms) and the U-dropping pair is U (B-relation support),
T and U disjoint covering the four singular terms S; J is the pair
of invertible terms. Neither (15,5,1) nor (15,4,2) is excluded;
r = 21 and r = 22 remain open. No new exclusion is claimed. What is
obtained is the translation of the zero blocks into conditions on
A_i, B_i, C_i, and three consequences that were not visible at the
Delta level: the two planes im(B_k|_P) (k in U) are distinct,
ell A_j = 0 for both invertible terms, and a dichotomy on
B_j z_0.

## Setup

Notation as in claims 191-196. C_s = L_s R_s, P_s = im L_s,
D_s = ker R_s, Delta_{s,t} = delta_{s,t} I - R_s A_t B_s L_t on the
principal blocks (Delta = I - JH with H_s w = A_s (x) L_s w,
J_s(T (x) l) = R_s T B_s l). In type (2,2,0): D_i = D common for
i in T, P_k = P common for k in U, 0 != z_0 in P_i (i in T),
0 != ell annihilating D_k (k in U), relations
sum alpha_s A_s = sum beta_s B_s = 0 on the six high terms with
alpha supported on T union J, beta on U union J, alpha, beta
nonzero on their supports including J (claim-196 inputs; in
particular |J_*| = 2). P_i (i in T) are distinct planes, so
P_1 + P_2 = Z and P_1 cap P_2 = K z_0; D_k (k in U) are distinct
lines.

Complementary concentration says: V-blocks vanish on U and U-blocks
vanish on T (claim-195). Hence, for the full Delta (all 21 terms,
not only the six high ones),

  Delta_{k,t} = 0 for all k in U and all t,      (row U)
  Delta_{s,i} = 0 for all i in T and all s.      (col T)

## Translation

Reading off Delta_{s,t} = delta_{s,t} I - R_s A_t B_s L_t:

1. Diagonal on S: R_s A_s B_s L_s = I_2 for every s in S (row U
   gives it for k in U, col T for i in T). In particular
   A_s B_s|_{P_s} has rank 2, B_s|_{P_s} is injective, and
   rank A_s, rank B_s >= 2 for s in S.
2. Invertible columns/rows: for k in U, j in J, L_j is an
   isomorphism, so row U gives

     R_k A_j B_k = 0,   i.e. im(A_j B_k) subset D_k.      (J1)

   For i in T, j in J, R_j is an isomorphism, so col T gives

     A_i B_j L_i = 0,   i.e. A_i B_j|_{P_i} = 0.          (J2)

   These are the conditions claim-196 named as the entry point;
   note (J1) is on all of Z, strictly stronger than the
   P_j-restricted block statement.
3. Inside S: for k, s in U, k != s, row k gives
   im(A_s B_k|_P) subset D_k; for i, s in T, i != s, col i gives
   im(A_i B_s|_{P_i}) subset D. The remaining possibly nonzero
   S x S blocks are exactly the T-rows x U-columns block
   [-R_i A_k B_i L_k]_{i in T, k in U}, which has rank e = 2.
4. Idempotence U^T V = I_2 is carried by J alone:
   sum_{j in J} U_j^T V_j = I_2, since the S summands vanish
   (U_T = 0, V_U = 0).

## Consequences

**The planes im(B_k|_P), k in U, are distinct.** Each is a plane
by (1). If im(B_3|_P) = im(B_4|_P) = W, then by (3)
im(A_4|_W) = im(A_4 B_3|_P) subset D_3, a line, contradicting
rank(A_4 B_4|_P) = 2 from (1). Symmetrically
im(B_s|_{P_i}) != im(B_i|_{P_i}) for distinct i, s in T, by the
same argument with (3) on the T side.

**ell A_j = 0 for j in J.** By (J1), A_j maps im(B_k|_P) into
D_k, and ell annihilates D_k, so ell A_j vanishes on both planes
im(B_k|_P), k in U. Distinct planes in the 3-dimensional Y span
Y, hence ell A_j = 0. Feeding this into the alpha relation
(alpha supported on T union J, alpha_J nonzero) gives

  alpha_1 ell A_1 + alpha_2 ell A_2 = 0.                  (A)

So the earlier either/or (ell A_j = 0 versus a common image plane
with A_j vanishing on it) collapses: the common-plane alternative
is killed by the within-U block condition, which the J conditions
alone did not see.

**Dichotomy on the B side.** By (J2), B_j P_i subset ker A_i for
i in T, j in J, and rank(B_j|_{P_i}) <= 1 since rank A_i >= 2;
with P_1 + P_2 = Z, rank B_j <= 2. Moreover B_j z_0 lies in
ker A_1 cap ker A_2. Hence either

  (i) B_j z_0 = 0 for both j in J -- this holds whenever
      ker A_1 != ker A_2, including the case that one A_i is
      invertible (then B_j|_{P_i} = 0); or
  (ii) ker A_1 = ker A_2 =: K (both rank 2), in which case
      im B_j subset K and rank B_j <= 1 for both j in J.

(Both A_i invertible would give B_j = 0 on P_1 + P_2 = Z,
impossible since terms are nonzero.) In case (i) the beta
relation (beta supported on U union J, beta_J nonzero) gives

  beta_3 B_3 z_0 + beta_4 B_4 z_0 = 0,                    (B)

and in fact beta_3 A_i B_3|_{P_i} + beta_4 A_i B_4|_{P_i} = 0
for i in T by applying A_i to the beta relation and using (J2).
In case (ii), beta_3 B_3 + beta_4 B_4 has image inside K, so
(beta_3 B_3 + beta_4 B_4)|_P has rank at most 1 although each
B_k|_P is injective with distinct image planes.

## Consistency check and caveats

The translated conditions are not vacuous at the six-term block
level: the verification script exhibits explicit rational
A_i, B_i, C_i (i = 1..6, C_5 = C_6 = I) satisfying (1), (J1),
(J2), all row-U and col-T block vanishings among the six high
terms, distinct im(B_k|_P), ell A_j = 0, case (i) of the
dichotomy, and rank 2 for the T x U block. That example does
**not** satisfy the alpha/beta relations, the (5,5) span
conditions, or the conditions against the fifteen rank-1 terms,
and is not claimed to come from a decomposition; it only shows
the block translation alone does not exclude the complementary
case. The exclusion, if it exists, must combine (A), (B) / case
(ii), and the rank-1 terms' blocks (row U and col T also vanish
against those) with the relation supports.

Conditional on the equality case, the (5,5) branch, type (2,2,0),
and complementary concentration; other configurations (one-sided
or zero dropping, type (1,1,1), e < 2) are untouched. Next: kill
case (ii) via the beta relation against distinct planes, or in
case (i) combine (A) and (B) with the rank-1 block conditions.

Verification: verify_m6_1542_complementary_translation.py (exact
rational arithmetic: the explicit example's blocks, ranks, and
conditions; abstract Delta with V_U = 0, U_T = 0 attaining
idempotence carried by J and rank-2 T x U block).
