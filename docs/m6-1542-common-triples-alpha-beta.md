# 8336 (15,4,2): common full triples when z_V, z_U <= 1; alpha/beta equations are not trivial

Status: PROVEN_INFORMAL (hand proof; exact rational sanity checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-198
((dL, dR) = (4, 4), e = 2), (5,5) branch, support types (2,2,0)
and (1,1,1). Prompted by an independent board recheck (post >>319)
of claim-198, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded; r = 21 and r = 22 remain open. No new exclusion is
claimed. What is obtained: the configurations left over by
claim-198 (z_V, z_U <= 1) are exactly where common full triples
exist in pairs; and the alpha/beta equations of claim-197 are
pinned to their indices, with a both-zero/both-nonzero dichotomy.

Notation as in claims 195-198: S = four rank-2 terms, J = two
invertible terms (C_j invertible), Delta = V U^T of rank 2 on the
principal block, T / U the A- / B-relation supports in S,
|T| = |U| = 2, z_V = #{k in S : V_k = 0}, z_U likewise, both <= 2.
A term i in S is V-dropping if rank V_{S\i} < 2, U-dropping
symmetrically; D_V, D_U are the dropping sets, |D_V|, |D_U| <= 2
(claim-195). A 3-subset S\i is full on a side iff i is not
dropping on that side.

## The >>319 example, and z versus dropping

Board >>319(1) gives, in term order (T1, T2, U1, U2), the abstract
blocks V = (I, E11, 0, 0), U = (0, I, I, E11). Re-verified:
(z_V, z_U) = (2, 1), dropping counts (1, 0) (only T1 drops on the
V side; U has an I block surviving any single deletion), and
rank V U^T = 2 on S. No J blocks or idempotence are imposed; it is
an abstract-level example showing z_V = 2 is strictly weaker than
two V-dropping terms, consistent with claim-198's strictness
examples. In general z = 2 on a side is compatible with dropping
count 0, 1 or 2 on that side (blocks (I, I, 0, 0), (I, E11, 0, 0),
(E11, E22, 0, 0) respectively), while the converse direction is
forced:

**z <= 1 implies at most one dropping term on that side.** Two
dropping terms force the other two blocks to be zero (claim-195),
i.e. z = 2. Contrapositively z_V <= 1 gives |D_V| <= 1, and
z_U <= 1 gives |D_U| <= 1. (>>319(1), second half.)

## Common full triples in the leftover configurations

The number of 3-subsets full on both sides is 4 - |D_V union D_U|
(the excluded index must lie outside both dropping sets). Hence:

- **z_V <= 1 and z_U <= 1: at least two common full triples**
  (>>319(2)). This holds in both support types (2,2,0) and
  (1,1,1), since it uses only claim-195. These are exactly the
  configurations claim-198's translation does not touch, so the
  case split is complementary: where the zero-block translation
  is unavailable, two simultaneous full triples are available
  instead, and a one-dropping side additionally carries the
  rank-1 direction pinning of claim-196. The hardest subcase is
  zero-dropping on both sides, where no pinning is known.
- One side z = 2, the other z <= 1: at least one common full
  triple (4 - |D_V union D_U| >= 4 - 3), alongside the one-sided
  translation of claim-198 in type (2,2,0) resp. the one-sided
  pieces in type (1,1,1).
- No common full triple iff D_V, D_U are complementary
  two-dropping pairs, which in the (5,5) branch occurs only in
  type (2,2,0) with D_V = T, D_U = U (claims 195-196). In type
  (1,1,1) at least one common full triple always exists in the
  equality case.

What two common full triples buy beyond one is not yet used: they
differ by one term, so any rigid-case argument run on a triple
can be compared across the shared pair. That comparison, and the
zero-dropping subcase, are the next step on this side; no
exclusion is claimed here.

## The alpha/beta equations: indices and dichotomy

Board >>319 asks whether the alpha/beta equations of claim-197
are trivial once ell A_j = 0 and B_j z_0 = 0 hold for both j in J.
They are not: the indices in those equations are the support
terms, not J. With T = {1, 2}, U = {3, 4}, J = {5, 6} as in
claim-197, the alpha relation sum alpha_s A_s = 0 is supported on
T union J with all coefficients nonzero; applying ell and using
ell A_j = 0 for j in J leaves

  alpha_1 ell A_1 + alpha_2 ell A_2 = 0,        (A)

a relation between the two covectors ell A_i for i in T, about
which ell A_j = 0 (j in J) says nothing. Symmetrically the beta
relation supported on U union J, evaluated at z_0 with
B_j z_0 = 0 for j in J, leaves

  beta_3 B_3 z_0 + beta_4 B_4 z_0 = 0,          (B)

a relation between B_k z_0 for k in U. So (A) and (B) are the
strengthened content, not a restatement: the J-side vanishing is
what isolates the support-side relation. (The notation in
claims 197-198 should be read with 1, 2 in T and 3, 4 in U.)

Since alpha_1, alpha_2 are both nonzero, (A) gives a dichotomy:
either ell A_1 = ell A_2 = 0, or both are nonzero and
proportional. Likewise (B): either B_3 z_0 = B_4 z_0 = 0, or both
are nonzero and proportional. The both-zero branches are not
excluded at the abstract level: the verification script exhibits
rank-2 A_s (s in T union J) all annihilated by a fixed nonzero
ell and satisfying the alpha relation with all coefficients
nonzero, and rank-2 B_s (s in U union J) all killing a fixed
nonzero z_0 and satisfying the beta relation. Those examples
impose no diagonal/cross block conditions and no decomposition is
claimed; killing the both-zero branches, or exploiting the
proportionality in the other branches, needs the block conditions
of claim-197 (in particular B_k|_P injective for k in U, which
would force B_k z_0 != 0 if z_0 lay in P -- not known) and the
rank-1 terms.

## Caveats and next step

Conditional on the equality case and the (5,5) branch; other span
configurations and e < 2 untouched. Next: compare rigid-case
arguments across two common full triples in the z_V, z_U <= 1
configurations (zero-dropping subcase first), the (1,1,1)
one-sided translation, and the both-zero branches of (A)/(B)
against the block conditions.

Verification: verify_m6_1542_common_triples_alpha_beta.py
(>>319 example; z = 2 with dropping counts 0/1/2; common-triple
counting; both-zero branch consistency examples).
