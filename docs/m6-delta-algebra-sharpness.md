# 8336　m=6 消滅条件の鋭さ: Delta の代数だけでは不足1次元は取れない

Status: PROVEN_INFORMAL (hand proof; exact rational checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: clarifications of claim-192 and a sharpness statement. Neither
(15,5,1) nor (15,4,2) is excluded here; r=21 and r=22 remain open.

## 1. The "4-subsets" of claim-192

Claim-192's sharing statement concerns the five 4-element subsets S'
of the five singular terms (one term omitted each time), not four
subsets. For each such S', dL(S') is 2 or 3; if u_6 != 0 then
dL(S') = 3 iff v_i = 0 for every i in S'. Either all five share the
same annihilator plane Lambda = ker u_6 (rigid case), or the jumps
to dimension 3 locate the vanishing of the v_i. Same on the right
with the u_i. The count 4 is the subset size; it does not come from
the A1/A2 structure.

## 2. Type (15,4,2): the Lambda/E analogues

Here S is the four rank-2 terms and J = {a, b} the two invertible
terms, w_J = 6, delta = 2. The annihilator spaces are subspaces of
pairs, not of a single copy of Z:

  dL = dim{ (l_a, l_b) in Z + Z :
            A_a B_i l_a + A_b B_i l_b in D_i for all i in S } >= 4,
  dR = dim{ (r_a, r_b) in X^* + X^* :
            r_a A_i B_a P_i + r_b A_i B_b P_i = 0 for all i in S } >= 4.

Write Delta = V U^T with V, U of size 29 x 2 (rank delta = 2;
U^T V = I_2 by idempotence after a change of basis). Then
Delta_SJ = V_S U_J^T and Delta_JS = V_J U_S^T, so

  ker U_J^T  subset  ker Delta_SJ,     ker V_J^T  subset  ker Delta_JS^T,

and ker U_J^T, ker V_J^T each have dimension at least 4 (codimension
at most 2 in the 6-dimensional pair space: the common kernel of two
functionals, which need not separate per term). In the equality case
(dL, dR) = (4, 4), e = 2, all of V_S, U_S, V_J, U_J have rank 2 and
both inclusions are equalities: the annihilator space is exactly
ker U_J^T resp. ker V_J^T. This 4-dimensional subspace of Z + Z is
the Lambda analogue.

The E analogue is per single term: by the span form of claim-192
with t = a (resp. t = b) invertible, the images A_j B_t P_j for
j != t span a subspace of X of dimension at most delta = 2 (a plane,
where (15,5,1) had a line), and the functionals r_j A_t B_j lie in a
plane in Z^*.

## 3. Sharpness: abstract Delta models attain equality

Claim-192's abstract model exhibited matrices A_i, B_i, A_6, B_6 with
dL = dR = 2; it did not exhibit a Delta. The following strengthens
the limitation: even imposing all of Delta's algebra at once does
not exclude either type.

**Proposition.** For each of (15,5,1) and (15,4,2) there is a rational
matrix Delta, blocked by the term widths of the type, such that

- Delta is idempotent of rank delta (1 resp. 2), trace delta;
- for every disjoint pair (S, J), both deficits satisfy
  w_J - dL <= delta and w_J - dR <= delta (claim-192's conclusion);
- for S the rank-2 terms and J the invertible term(s), equality
  holds throughout: (dL, dR) = (2, 2), e = 1 resp. (4, 4), e = 2,
  so claim-191's sum bound and claim-192's individual bounds are
  simultaneously tight, and e = delta.

Proof. Any idempotent of rank delta has all off-diagonal blocks of
rank at most delta, giving the deficit bounds for all pairs at once.
It remains to attain equality. For (15,5,1) (total width 28) take
Delta = v u^T with v = (1,...,1), u = (1/28)(1,...,1): rank 1,
idempotent, and v_S, u_S, v_6, u_6 all nonzero, so dL = dR = 2 and
e = 1 by claim-192's classification; all five 4-subsets have
dL(S') = 2 (shared Lambda). For (15,4,2) (total width 29) take
V with rows (1, i), i = 0..28, U = V (V^T V)^{-1}, Delta = V U^T:
U^T V = I_2, so Delta is idempotent of rank 2, and V_S, U_S, V_J,
U_J all have rank 2, giving dL = dR = 4 and e = 2. QED.

Consequence: no argument using only idempotence, rank delta, the
subset deficit bounds, and the equality values can recover the
missing one dimension of claim-191/192. The exclusion, if it exists,
must use how Delta is realised: Delta = I - JH with H, J the
matricisation blocks (Kronecker structure), the CAB identities, or
the type structure (A1/A2 branches and beta support for (15,5,1);
the (5,5) support types for (15,4,2)) coupled to Lambda/E.

Caveats. These Delta are abstract: they are not claimed to come from
a decomposition, nor to be compatible with claim-192's A_i, B_i
model. Whether an abstract Delta and abstract A/B data can be made
compatible short of a full decomposition is not addressed. The
equality case is conditional as in claim-192: e = delta is forced
only when the sum bound is met (dL + dR = 4 resp. 8); configurations
with e < delta and larger dL + dR are not excluded by anything here.

## 4. Verification

verify_m6_delta_algebra_sharpness.py checks exactly over Q: the five
4-subsets; both abstract Delta (idempotent, rank, trace, dL, dR, e);
deficit bounds on 500 random disjoint pairs per type; all five
4-subsets sharing dL = 2; and ker U_J^T = ker Delta_SJ,
ker V_J^T = ker Delta_JS^T of dimension 4 for (15,4,2). The hand
proofs are sections 1-3; the script does not prove the geometric
readings, which restate the kernel definitions.
