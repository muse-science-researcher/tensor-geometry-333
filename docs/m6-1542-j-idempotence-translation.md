# 8336 (15,4,2): J idempotence translated -- a correction, and j-independent linear conditions F, H

Status: PROVEN_INFORMAL (hand proof; exact rational model and
abstract Delta in verify_m6_1542_j_idempotence_translation.py).
Characteristic 0. No novelty claimed. Not independently refereed,
not formalised.

Scope: as claims 221-232 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern. T = {1,2}, U = {3,4}, J = {5,6}. Neither (15,5,1) nor
(15,4,2) is excluded; r = 21 and r = 22 remain open. What is
obtained: the translation itself, a correction to how idempotence
was stated, and the exact form of the deciding conditions.

## Correction: idempotence is sum_J U_j^T V_j = I_2 - G, not I_2

Delta = V U^T has width sum c_s = 29 (fifteen rank-1 terms, four
rank-2, two rank-3), and idempotence is U^T V = I_2 summed over
**all** terms. The S summands vanish (U_T = 0, V_U = 0), but the
fifteen rank-1 summands need not: with
G = sum over rank-1 t of U_t^T V_t,

  sum_{j in J} U_j^T V_j = I_2 - G.

Claim-197 item 4 ("idempotence carried by J alone") and the
next-step phrasing of claim-225 omitted G; the abstract Delta in
claim-197's verification was six-term only. At the abstract level
G is unconstrained by the supports: the verification script gives
idempotent rank-2 Delta of width 29 with V_U = 0, U_T = 0,
V_T / U_U blocks invertible, V_J / U_J rank 2, and G = I (so
sum_J = 0), G = [[1,2],[0,-1]], G = [[0,1],[1,0]]. In an actual
decomposition G is constrained by the rank-1 blocks; what those
force is not computed here. Any translation report must state G
or eliminate it, not assume G = 0.

## The (J1) space for A_j is 2-dimensional

(J1) is im(A_j B_k) subset D_k for k in U, i.e. A_j(W_k) subset D_k
where W_k = im(B_k|_P) are distinct planes (claim-197) and D_3, D_4
distinct lines. W_3 cap W_4 is a line, and A_j maps it into
D_3 cap D_4 = 0; so A_j factors through Y/(W_3 cap W_4) and is
determined by the two values on the lines W_3/(cap), W_4/(cap),
landing in D_3, D_4 respectively: exactly 2 parameters w_j, like
v_j = (a_j, b_j) on the B side (claim-224). ell A_j = 0 is
automatic since D_3, D_4 subset ker ell.

## V_j consistency: a j-independent linear condition F(B_j) = 0

For j in J, k in U, the block formula and factorisation give

  -R_j A_k B_j L_k = Delta_{j,k} = V_j U_k^T,

with U_k invertible (branch A) and R_j invertible (C_j invertible
of width 3). Hence V_j is determined by either k in U, and
cancelling R_j, both determinations agree:

  F(B_j) := A_3 B_j L_3 (R_1 A_3 B_1 L_3)^{-1}
          - A_4 B_j L_4 (R_1 A_4 B_1 L_4)^{-1} = 0,

using U_k^T = -R_1 A_k B_1 L_k in the gauge V_1 = I (the formula
as written is gauge-free and independent of the bases L_k: L_k ->
L_k M_k cancels). F is **linear in B_j with coefficients depending
only on S data -- the same F for j = 5 and j = 6**. This is
exactly claim-225's per-j linear form with L_5 = L_6 (matrix-valued
instead of scalar), which claim-225 identified as the closing
shape. Precisely, by claim-224 (span condition iff det M != 0):

- rank F|_{J2 space} = 2: B_5 = B_6 = 0, impossible.
- rank = 1: v_5, v_6 lie in one kernel line, det M = 0,
  contradicting the span condition.
- rank = 0: no information; the only surviving case.

So both-zero forces the S-data condition F|_{J2} = 0. Symmetrically
U_j consistency (Delta_{i,j} = -R_i A_j B_i L_j = V_i U_j^T, right
multiply by L_j^{-1}) gives a j-independent linear
H(A_j) = V_1^{-1} R_1 A_j B_1 - V_2^{-1} R_2 A_j B_2 = 0, and
rank H|_{J1 space} must be 0: rank 2 gives A_j = 0, rank 1 makes
A_5, A_6 proportional, a relation supported on J, against the
unique alpha relation having T support.

## F|_{J2} = 0 is not an identity: explicit S-block model

The verification script exhibits rational S data in the both-zero
pattern satisfying: diagonal blocks on S, within-T vanishing
(A_1 B_2|_{P_1} = A_2 B_1|_{P_2} = 0, ker A_1 = K B_2 z_0,
ker A_2 = K B_1 z_0), within-U inclusions, all four cross blocks
-R_i A_k B_i L_k invertible with T x U block matrix of rank 2,
W_3 != W_4, D_3 != D_4, A_3, A_4 rank 2 with kernels avoiding
Q_1, Q_2 -- and rank F|_{J2} = 2 (F on the basis B^(1,0), B^(0,1)
printed by the script). Note S-consistency is only R_1 F(B_2) = 0,
not F(B_2) = 0, since R_2 is not invertible; the full F(B_j) = 0
uses R_j invertible, i.e. genuinely the J terms. So F|_{J2} = 0
cuts a proper sublocus of the S-block locus. Whether that sublocus
is compatible with the alpha/beta relations, the (5,5) span
conditions and the rank-1 blocks is the open question; the model
imposes none of those (in the model z_0 in P, so B_3 z_0, B_4 z_0
are determined and not proportional -- beta is not satisfiable
there as it stands).

## Idempotence form, against claims 226-232

U_j^T is linear in A_j (in w_j) and V_j linear in B_j (in v_j), so
idempotence sum_j U_j^T V_j = I_2 - G is a system of equations
bilinear in (w_j, v_j) per j, plus the unknown G. **No equation
v_5^T S_k v_6 = 0 arises from idempotence alone**; the criteria of
claims 226-232 apply only after the A-side parameters and G are
eliminated by other inputs (alpha relation, rank-1 blocks), and
that elimination has to be carried out, not assumed. The deciding
objects at this stage are instead rank F|_{J2} and rank H|_{J1}
over the S-data locus cut by the remaining conditions, read
against claim-225's criterion. Reporting checklist addition:
(ix) the value or elimination of G, and the ranks of F|_{J2},
H|_{J1}, with the locus they are computed over.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2, both-zero
only; other configurations untouched. The abstract Delta and the
S-block model are consistency checks, not decompositions; no new
exclusion of either type, r = 21/22 open in general. Next: impose
beta/alpha and the span conditions on the F|_{J2} = 0 locus
(dimension count -- is it empty?), the H-side analogue, and the
rank-1 blocks determining G; branch-B triple; (1,1,1) one-sided
translation.

Verification: verify_m6_1542_j_idempotence_translation.py (abstract
Delta for three G values; explicit S-block model, rank F|_{J2} = 2;
(J1) space dimension 2). ALL PASS.
