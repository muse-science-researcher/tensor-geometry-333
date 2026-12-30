# 8336 (15,4,2) zero blocks: scope of claim-197, weakened hypotheses

Status: PROVEN_INFORMAL (hand proof; exact rational sanity checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-197
((dL, dR) = (4, 4), e = 2), (5,5) branch, support types (2,2,0)
and (1,1,1). Prompted by an independent board recheck (post >>317)
of claims 195-197, re-verified here. Neither (15,5,1) nor (15,4,2)
is excluded; r = 21 and r = 22 remain open. No new exclusion is
claimed. What is obtained: the two halves of claim-197 need only
one-sided zero-block counts, separately; the remaining zero-count
configurations are separated out; and two notation points in
claim-197 are pinned down.

## Zero-block counts

Notation as in claims 195-197. S = four rank-2 terms, J = two
invertible terms, Delta = V U^T of rank 2 on the principal block,
T / U the A- / B-relation supports in S, |T| = |U| = 2. Let

  z_V = #{k in S : V_k = 0},   z_U = #{k in S : U_k = 0}.

By claim-196, V_k = 0 implies k not in T and U_k = 0 implies
k not in U, so z_V, z_U <= 2. A zero block kills a whole Delta
row resp. column against all 21 terms: Delta_{k,t} = V_k U_t^T = 0
for all t if V_k = 0, and Delta_{s,i} = V_s U_i^T = 0 for all s
if U_i = 0. Per zero block, claim-197's translation reads:

- V_k = 0: R_k A_k B_k L_k = I_2 (so rank A_k, rank B_k >= 2,
  B_k|_{P_k} injective); im(A_j B_k) subset D_k for j in J, on
  all of Z; im(A_s B_k|_{P_k}) subset D_k for s in S, s != k.
- U_i = 0: R_i A_i B_i L_i = I_2; A_i B_j|_{P_i} = 0 for j in J;
  im(A_i B_s|_{P_i}) subset D_i for s in S, s != i.

Claim-197 is the case z_V = z_U = 2 in type (2,2,0), where the
zero pairs are forced to be U resp. T. The two halves separate:

**z_V = 2 alone, type (2,2,0).** The zero pair lies in
S \ T = U, hence equals U: row-U vanishing holds with no
assumption on z_U or on dropping counts. Therefore the planes
im(B_k|_P), k in U, are distinct, ell A_j = 0 for both j in J,
and alpha_1 ell A_1 + alpha_2 ell A_2 = 0, exactly as in
claim-197 (the proof uses only the two U rows: diagonal,
within-U cross blocks, (J1)).

**z_U = 2 alone, type (2,2,0).** Symmetrically the zero pair
equals T, col-T vanishing holds, and the B-side dichotomy of
claim-197 follows with no assumption on z_V: either B_j z_0 = 0
for both j in J (whenever ker A_1 != ker A_2; then
beta_3 B_3 z_0 + beta_4 B_4 z_0 = 0), or ker A_1 = ker A_2 =: K
with im B_j subset K and rank B_j <= 1 for j in J.

Both counts equal to 2 recovers claim-197 in full, including the
S x S support on T rows x U columns and idempotence carried by
J alone. The weakenings are strict at the abstract Delta level:
the verification script gives idempotent rank-2 examples with
(z_V, z_U) = (2,1) and dropping counts (1,0), and symmetrically
(1,2) with dropping counts (0,1), so z_V = 2 does not require
two V-dropping terms, nor any U-side concentration. These
examples are abstract; no decomposition realising them is
claimed. Configurations with z_V <= 1 and z_U <= 1 are untouched
by this translation.

## Type (1,1,1): the arguments do not transfer as stated

Write T = {t_0, s_0}, U = {s_0, u_0}, r the remaining term of S.
Zero V-blocks lie in S \ T = {u_0, r} and zero U-blocks in
S \ U = {t_0, r}; in particular s_0 has V_{s_0} != 0 and
U_{s_0} != 0. So even z_V = 2 gives zero rows u_0, r, not the
pair U: one gets the diagonal at u_0 and r,
im(A_j B_{u_0}) subset D_{u_0}, im(A_j B_r) subset D_r, and
ell A_j vanishing on the single plane im(B_{u_0}|_{P_{u_0}})
(ell annihilates D_{u_0}), but no second plane to span Y, so
ell A_j = 0 does not follow. Likewise z_U = 2 gives
A_{t_0} B_j|_{P_{t_0}} = 0 and A_r B_j|_{P_r} = 0 and
B_j z_0 in ker A_{t_0} (z_0 in P_{t_0} cap P_{s_0}), but the
dichotomy needs both T columns. The (1,1,1) translation has to
be built from these one-sided pieces plus the s_0 blocks.

## Two notation points (board >>317)

Spaces: C_s : X -> Z with P_s = im C_s subset Z,
D_s = ker C_s subset X, z_0 in Z, ell in X^* annihilating D_k
(k in U); A_s : Y -> X, B_s : Z -> Y, all 3-dimensional.

(a) "Invertible term" means C_j invertible (j in J); A_j is a
3x3 map Y -> X with no invertibility assumed. ell A_j = 0 with
ell != 0 is a genuine restriction forcing rank A_j <= 2, not a
contradiction.

(b) rank B_j <= 1 in case (ii) is for j in J, while
B_k|_P injective is for k in U: different terms, no conflict.
P is the common plane P_k (k in U); P_1, P_2 are the distinct
T-side planes with P_1 cap P_2 = K z_0 and P_1 + P_2 = Z.
B_j z_0 lies in ker A_1 cap ker A_2 (from A_i B_j|_{P_i} = 0);
each ker A_i has dimension <= 1 since rank A_i >= 2, so distinct
kernels (including one A_i invertible) intersect in 0 and
B_j z_0 = 0. In case (ii), B_j P_i subset ker A_i = K for both
i and P_1 + P_2 = Z give im B_j subset K, a line. This reading
is the intended one.

Also confirmed from >>317: the support-pair count (36 ordered
pairs, intersections 2/1/0 in 6/24/6 cases); in the complementary
case rank V_T = rank U_U = 2 (forced by the rank-2 T x U block
Delta_SS = V_T U_U^T with 2-wide factors), and
rank Delta_SJ = rank Delta_JS = 2 (V_S, U_J, V_J, U_S all rank
2, using U_J^T V_J = I_2); and z_V, z_U in {0,1,2} with the
other configurations outside claim-197 as separated above.

## Case (ii) is not killed by distinct planes alone

The verification script exhibits B_3, B_4 with B_k|_P injective
and distinct image planes, (B_3 + B_4)|_P of rank 1 with image
in a line K, and rank-1 B_5, B_6 with image in K satisfying
B_3 + B_4 + B_5 + B_6 = 0. So the beta relation plus distinct
planes does not exclude case (ii); the A-side conditions
(ker A_1 = ker A_2 = K, diagonal and cross blocks, ell A_j = 0)
and the rank-1 terms' blocks must enter. No A_i conditions are
imposed in that example; it is consistency at the B-side level
only.

## Caveats and next step

Conditional on the equality case and the (5,5) branch; other span
configurations and e < 2 untouched. Next: configurations with
z_V, z_U <= 1 (one-dropping pinning of claim-196 is the entry
point), the (1,1,1) one-sided translation, and killing case (ii)
or combining (A) and (B) with the rank-1 block conditions.

Verification: verify_m6_1542_zero_block_scope.py (support-pair
combinatorics; complementary block ranks; strictness examples
for the weakened hypotheses; ell A_j = 0 with rank A_j = 2;
case-(ii) B-side consistency; (1,1,1) zero-block locations).
