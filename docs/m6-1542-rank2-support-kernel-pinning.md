# 8336 (15,4,2): rank-2 blocks lie in the supports; kernel pinning of rank-1 blocks

Status: PROVEN_INFORMAL (hand proof; exact finite-field sanity check).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-200
((dL, dR) = (4, 4), e = 2), (5,5) branch, support types (2,2,0)
and (1,1,1). Prompted by an independent board recheck (post >>323)
of claim-200, re-verified here, with one further pinning step added.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain
open. No new exclusion is claimed. What is obtained: the rank-2
blocks of claim-200's D-empty branches are confined to the supports
T resp. U, and every rank-1 block outside a support has the same
direction, so the four D-empty branches take rigid forms relative
to T/U.

Notation as in claims 195-200: S = four rank-2 terms, T / U the
A- / B-relation supports in S, |T| = |U| = 2. The vectors a, b of
claim-196 satisfy Delta a = a, b Delta = b, with a_i != 0 iff
i in T and b_i != 0 iff i in U (i in S). Write w = U^T a (nonzero,
since a = V w != 0) and s = b V (nonzero row, since b = s U^T != 0),
so a_i = V_i w and b_i = s U_i^T for i in S. "Direction" of a
rank-1 block is its row space, a line in K^2 (claim-200).

## (1) Rank-2 blocks lie in the supports (board >>323)

If i not in T then a_i = V_i w = 0. If rank V_i = 2 then V_i is
invertible, forcing w = 0 and hence a = V w = 0, contradiction.
So **every rank-2 V-block lies in T**; symmetrically, b_i = s U_i^T
= 0 for i not in U and rank U_i = 2 would force s = 0, so **every
rank-2 U-block lies in U**. The reading a_i = 0 exactly off T with
a_i = V_i (U^T a) blockwise is as in claim-196.

Consequences for claim-200's D-empty branches A-D, per side
(V side stated; U side symmetric with T replaced by U):

- Branch A (at least two rank-2 blocks): since |T| = 2, this is
  exactly "both T-blocks have rank 2".
- Branch B (exactly one rank-2 block): that block is in T, and the
  other T-block is rank 1 (nonzero by claim-196, not rank 2).
- Branches C/D (no rank-2 block): both T-blocks have rank exactly 1.
- In type (2,2,0) the V-side and U-side rank-2 blocks lie in the
  disjoint sets T and U; in type (1,1,1) they can meet only at the
  shared term s_0 = T cap U.

## (2) Kernel pinning: rank-1 blocks outside a support share one direction

Let L_V = w^perp, the line of row vectors annihilating w. For
i not in T with rank V_i = 1: V_i w = 0 says every row of V_i lies
in L_V, and rank 1 gives direction exactly L_V. For i in T with
rank V_i = 1: V_i w = a_i != 0, so the direction is not L_V.
Symmetrically with L_U = s^perp: rank-1 U-blocks outside U have
direction exactly L_U (s U_i^T = 0 puts every row of U_i in the
annihilator of s), and rank-1 U-blocks inside U have direction
different from L_U.

So on each side the direction of a rank-1 block already tells
whether the term is in the support: direction L_V (resp. L_U)
occurs only outside T (resp. U), and every outside rank-1 block
has that one direction. Combined with (1), the D-empty branches
sharpen (V side; U symmetric):

- **A**: both T-blocks rank 2; the two outside blocks are zero or
  rank 1 of direction L_V.
- **B**: one T-block rank 2, the other rank 1 of direction != L_V;
  and at least one outside block is rank 1 (direction L_V) --
  otherwise the remaining blocks span only the one direction of
  the other T-block and D would be nonempty, contradicting
  branch B's two-direction condition.
- **C**: both T-blocks rank 1 with directions distinct from each
  other and from L_V; at least one outside block rank 1
  (direction L_V), the other zero or rank 1 of direction L_V.
  (Three directions are needed; outside contributes at most L_V,
  so the two T-directions must supply the other two, distinct.)
- **D**: all four blocks rank 1; both outside blocks direction
  L_V, both T-blocks one common direction d != L_V (counts (2,2)
  with the outside pair already contributing L_V twice).

In particular the zero-dropping-both-sides subcase of claim-199
now has, on each side, one of these four rigid forms relative to
its support, and the two-common-triple comparison can start from
the support blocks: in branches A/B a rank-2 support block is
present, in C/D the support directions are pinned as above.

## Finite-field check (sanity, not the proof)

Over GF(2), the rank-2 8x2 matrices (four stacked 2x2 blocks)
number 64770 = 255*254; |D| = 0/1/2 for 55998/8448/324 of them,
and the D-empty branches A/B/C/D number 31536/19440/3564/1458,
summing to 55998 -- the classification of claim-200 is exhaustive
at matrix level, not only subspace level. With the support
constraint (V nonzero on T, U nonzero on U), pairs with no common
full triple number 2916 = 54^2 in type (2,2,0) and 0 in type
(1,1,1), where 54 counts the rank-1 pairs on a support with
distinct directions and zero blocks outside (9 rank-1 blocks, 6
with a different direction). With T and L_V fixed, the pinned
configurations of (2) number 2286 over GF(2), with D-empty
branches A/B/C/D = 576/1080/270/162, so each sharpened branch is
non-vacuous at the abstract GF(2) level; the branch forms above
were checked on all of them. Over GF(2) there are only three
directions, so this checks the combinatorics, not the
characteristic-0 argument, which is the hand proof.

## Caveats

Conditional on the equality case and the (5,5) branch; other span
configurations and e < 2 untouched. The pinning is about the
abstract blocks V_k, U_k together with a, b; it does not by itself
use the diagonal/cross block conditions, the alpha/beta relations
beyond the supports, or the rank-1 terms, and no decomposition is
exhibited or excluded. Whether each sharpened branch is compatible
with the block conditions and the (5,5) span conditions is not
decided here. Next: run the two-common-triple comparison branch by
branch starting from the support blocks (A/B first, where a rank-2
support block is present), and the (1,1,1) one-sided translation.

Verification: verify_m6_1542_rank2_support_kernel_pinning.py
(GF(2) enumeration: 64770 matrices, |D| distribution, branch
counts, support-constrained common-zero pairs 2916/0, pinned
configurations and sharpened branch forms).
