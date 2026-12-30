# 8336 (15,4,2): dropping-set classification; alpha/beta dichotomy premise

Status: PROVEN_INFORMAL (hand proof; exact finite-field sanity check).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-199
((dL, dR) = (4, 4), e = 2), (5,5) branch, support types (2,2,0)
and (1,1,1). Prompted by an independent board recheck (post >>321)
of claim-199, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded; r = 21 and r = 22 remain open. No new exclusion is
claimed. What is obtained: the dropping sets D_V, D_U of claim-199
are classified by block ranks and rank-1 directions alone, the
no-common-triple case is characterised exactly, and the premise
of the alpha/beta dichotomy is pinned to the definition of the
supports.

Notation as in claims 195-199: S = four rank-2 terms, T / U the
A- / B-relation supports in S, |T| = |U| = 2. On each side the
four blocks V_k (resp. U_k) have total rank 2; a term i in S is
dropping on a side if deleting it drops that side's rank below 2;
D_V, D_U are the dropping sets. A 3-subset is a common full triple
iff its excluded index lies outside D_V union D_U, so their number
is 4 - |D_V union D_U| (claim-199).

## (1) The dichotomy premise is definitional

Board >>321(1) notes that alpha_1 ell A_1 + alpha_2 ell A_2 = 0
implies "both zero or both nonzero proportional" only when
alpha_1 alpha_2 != 0; if exactly one coefficient vanished a mixed
branch (one side zero, the other arbitrary) would remain. That is
correct as abstract linear algebra, and the premise holds here by
definition: T is defined as {i in S : alpha_i != 0} and U as
{i in S : beta_i != 0} (claim-196), so alpha_i != 0 for i in T and
beta_k != 0 for k in U are not extra assumptions. The dichotomy of
claim-199 therefore stands as stated, with no mixed branch. (The
isolation of the T-side equation uses ell A_j = 0 for j in J and
does not need alpha_j != 0; likewise on the beta side.)

## (2) |D| = 2 characterised; no common triple characterised

Work on one side: four blocks, total rank 2, dropping set D.

**|D| = 2 iff exactly two blocks are nonzero, each of rank 1 with
distinct directions (lines), and then D is that pair.** Forward:
two dropping terms force the other two blocks to be zero
(claim-195). Each dropping block then has rank at most 1 (deleting
it leaves only the other nonzero block, of rank < 2), and total
rank 2 forces both ranks to be 1 with distinct directions.
Backward: deleting either nonzero block leaves rank 1, deleting
either zero block leaves rank 2.

In direction-count terms (>>321(2)): a rank-2 block present gives
|D| <= 1; with rank-1 blocks only, three or more directions give
D empty, two directions give D empty for counts (2,2), |D| = 1
for (3,1) and for (2,1) plus a zero block, and |D| = 2 only for
(1,1) plus two zero blocks. One direction is excluded by total
rank 2.

Consequently **there is no common full triple iff |D_V| = |D_U| = 2
with D_V, D_U disjoint**, i.e. the nonzero V-blocks and nonzero
U-blocks are complementary pairs, each block rank 1, directions
distinct within each side. In type (1,1,1) this is impossible for
a sharper reason than claim-199 stated: zero V-blocks lie in the
complement of T and zero U-blocks in the complement of U
(claim-198), so |D_V| = 2 would force D_V = T and |D_U| = 2 would
force D_U = U, but T and U share a term s_0 in type (1,1,1) (T = {t_0, s_0}, U = {s_0, u_0}), so
D_V, D_U cannot be disjoint. In type (2,2,0), T and U partition S
and D_V = T, D_U = U is exactly the complementary concentration
of claims 196-197. So the unique no-common-triple configuration
is that concentration, already translated; everywhere else at
least one common full triple exists, and claim-199's counts
(z_V, z_U <= 1 giving at least two) apply on top.

Finite-field check (sanity, not the proof): over GF(2) the
subspaces of F_2^2 are 5 (zero, three lines, whole plane); the
rank-2 ordered 4-tuples number 579, |D| = 2 for 36 of them
(6 supports x 3 x 2 ordered distinct lines), and among the
579^2 = 335,241 pairs exactly 216 have no common full triple,
all of the complementary form above. Over GF(2) there are only
three lines, so this checks the combinatorics, not the
characteristic-0 direction argument, which is the hand proof.

## (3) D empty classified: the zero-dropping subcase splits

**D is empty iff one of the following holds** (>>321(3), total
rank 2 assumed):

- at least two blocks of rank 2; or
- exactly one rank-2 block and the remaining blocks span at
  least two rank-1 directions; or
- no rank-2 block and at least three rank-1 directions; or
- no rank-2 block, exactly two directions, counts (2,2).

Proof: deleting one block must leave rank 2 in all four cases.
With two rank-2 blocks any deletion leaves one. With exactly one
rank-2 block at position p, deletions away from p are fine, and
deleting p leaves rank 2 iff the other three blocks span two
directions. With no rank-2 block, deleting a block leaves rank 2
iff at least two directions survive; this fails exactly for
counts (3,1), (2,1)+zero, (1,1)+two zeros, which are the |D| = 1
and |D| = 2 cases above. The four cases listed are the complement.

This splits claim-199's hardest subcase (zero-dropping on both
sides, where all four triples are common full triples and no
pinning is known) into rank-pattern branches per side. In
particular a side with two rank-2 blocks is rigid in the weak
sense that every triple is full on that side for a block-local
reason, while the (2,2) direction case has every block rank 1.
Which of these branches are compatible with the block conditions
and the (5,5) span conditions is not decided here; no exclusion
is claimed. Next: run the two-common-triple comparison of
claim-199 branch by branch, starting where one side has a rank-2
block, and the (1,1,1) one-sided translation.

## Caveats

Conditional on the equality case and the (5,5) branch; other span
configurations and e < 2 untouched. The classification is about
the abstract blocks V_k, U_k; it does not by itself use the
diagonal/cross block conditions, the alpha/beta relations beyond
(1), or the rank-1 terms, and no decomposition is exhibited or
excluded.

Verification: verify_m6_1542_dropping_classification.py
(GF(2) enumeration: 579 rank-2 configurations, 36 with |D| = 2,
335,241 pairs, 216 with no common full triple, D-empty
classification checked on all 579; (1,1,1) support argument).
