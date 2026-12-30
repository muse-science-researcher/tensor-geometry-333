# 8336 (15,4,2) equality case in the (5,5) branch: dropping pairs pin the relation supports

Status: PROVEN_INFORMAL (hand proof; finite combinatorics and explicit
abstract examples as sanity checks). Characteristic 0, exact
decomposition of 3x3 matrix multiplication. No novelty claimed. Not
independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-195
((dL, dR) = (4, 4), e = 2), further restricted to the (5,5) branch:
the six high terms (four rank-2, two invertible) have A-span and
B-span both 5-dimensional. Neither (15,5,1) nor (15,4,2) is excluded;
r = 21 and r = 22 remain open. No new exclusion is claimed. What is
obtained is a pinning of the dropping pairs of claim-195 to the
relation supports, which separates the complementary configuration
by support type.

## Setup and inputs from earlier claims

S = the four rank-2 terms, J = the two invertible terms,
Delta = V U^T of rank 2 as in claim-195. A term i in S is V-dropping
if rank V_{S\i} < 2, U-dropping if rank U_{S\i} < 2. At most two drop
on each side; exactly two V-dropping terms force the V-blocks of the
other two terms to be zero, and symmetrically for U (claim-195).

In the (5,5) branch let sum alpha_i A_i = sum beta_i B_i = 0 be the
unique relations on the six high terms, T = {i in S : alpha_i != 0},
U = {i in S : beta_i != 0}, support type
(t, w, h) = (|T\U|, |U\T|, |T cap U|). The remaining support types
are (2,2,0) and (1,1,1) (docs/m6-f2-55-two-support-types-f1-r22-boundary.md
section 1); in both, |T| = |U| = 2. Also R_A = R_B = 2 in both types:
for (2,2,0) by docs/m6-f2-55-u-bound.md, and for (1,1,1) since
2 <= R_A <= 1 + t = 2 and 2 <= R_B <= 1 + w = 2 (same doc). Hence
the vectors of docs/m6-f2-55.md section 2 exist: a nonzero
a = (alpha_i z_0)_i with 0 != z_0 in the intersection of the P_i
(i in T), and a nonzero row b = (beta_i l G_i)_i with l != 0
annihilating the D_i (i in U), satisfying Delta a = a and
b Delta = b for the 14-dimensional principal block on S union J.
Here P_i = im C_i, D_i = ker C_i, G_i : P_i -> X/D_i the inverse of
the induced isomorphism; components outside S are irrelevant below,
and for i in S with alpha_i = 0 resp. beta_i = 0 the component is
zero by definition.

## Zero blocks miss the supports

Lemma. For k in S: V_k = 0 implies k not in T, and U_k = 0 implies
k not in U.

Proof. From Delta a = a and Delta = V U^T on the principal block,
a = V (U^T a), so a_k = V_k w with w = U^T a. If V_k = 0 then
a_k = 0, i.e. alpha_k z_0 = 0, and z_0 != 0 gives alpha_k = 0.
From b Delta = b, b = (b V) U^T, so b_k = s U_k^T with s = b V.
If U_k = 0 then b_k = 0. If k were in U, then b_k = beta_k l G_k
with beta_k != 0, and l G_k != 0: l is a nonzero functional
vanishing on D_k, so it induces a nonzero functional on X/D_k, and
G_k is an isomorphism onto X/D_k. Hence beta_k = 0. QED.

## Pinning of two-dropping pairs

Corollary 1. If exactly two terms V-drop, with dropping pair P_V,
then T = P_V. If exactly two terms U-drop, with dropping pair P_U,
then U = P_U.

Proof. The two non-dropping terms have zero V-blocks (claim-195),
so by the Lemma they lie outside T; thus T is contained in P_V,
and |T| = 2 = |P_V|. The U side is symmetric. QED.

Corollary 2 (both sides two-dropping). The support type is then
determined by |P_V cap P_U|:

- P_V = P_U: T = U, type (0,0,2) -- impossible in the remaining
  (5,5) types. So in this branch the two dropping pairs cannot
  coincide.
- |P_V cap P_U| = 1: type (1,1,1), and the common dropping term is
  the common support term T cap U.
- P_V, P_U complementary: type (2,2,0), with T = P_V, U = P_U.

In particular the complementary doubly-concentrated configuration
of claim-195 (no common full 3-subset) can occur in the (5,5)
branch only in support type (2,2,0), with the V-dropping pair
equal to the A-relation support and the U-dropping pair equal to
the B-relation support; and the intersecting configuration only in
type (1,1,1). The rigid-case argument that needs a common full
3-subset therefore has to treat the complement only inside
(2,2,0), where T and U are already known to be complementary with
a common right kernel on T and a common image plane on U.

Corollary 3 (one side two-dropping). If exactly two terms V-drop
then T = P_V; hence in type (2,2,0) necessarily U is the complement
of P_V, and in type (1,1,1) U meets P_V in exactly one term.
Symmetrically for U.

## One-dropping side

If exactly one term p V-drops, the V-rows of the other three terms
lie in one line K lambda^T (claim-195), i.e. V_j = x_j lambda^T for
j != p, with x_j in P_j. For j != p, a_j = V_j w = x_j (lambda^T w).
If lambda^T w were 0, every a_j (j != p) would vanish, forcing
T contained in {p}, contradicting |T| = 2. Hence lambda^T w != 0,
and for every j in T \ {p} (nonempty, since |T| = 2) x_j is a
nonzero multiple of z_0: V_j = c_j z_0 lambda^T with c_j != 0, in
particular rank V_j = 1. Symmetrically, if exactly one term p
U-drops, U_j = y_j mu^T for j != p, the scalar s mu is nonzero
(else U contained in {p}), and for j in U \ {p} the row y_j^T is a
nonzero multiple of l G_j, in particular rank U_j = 1.

So on a one-dropping side, the support terms other than the
dropping term have rank-1 blocks with column direction pinned to
z_0 (resp. row direction pinned to l G_j). A zero-dropping side
gives no pinning from this argument.

## Caveats and next step

Conditional on the equality case (dL, dR) = (4, 4), e = 2, and on
the (5,5) branch with its remaining support types taken from the
earlier claims cited above; other span configurations of the six
high terms, and configurations with e < 2, are untouched. The
abstract Delta of claim-193 is not claimed to come from a
decomposition, and the pinning does not exclude either remaining
type. Next: in the (2,2,0) complementary case, V-blocks vanish on
U and U-blocks vanish on T; translating the zero block rows/columns
into conditions R_k A_j B_k = 0 (k in U, j in J) and
R_j A_i B_j L_i = 0 (i in T, j in J) and testing them against the
common-kernel/common-plane structure of (2,2,0) is the entry point
for killing the concentrated case there. In (1,1,1), the
intersecting dropping pairs are exactly the supports T, U.

Verification: verify_m6_1542_dropping_support_pinning.py (support
combinatorics over all 2-subsets; explicit abstract V, U over Q
realising every dropping-pair intersection type, so the three cases
of Corollary 2 are not vacuous at the abstract level).
