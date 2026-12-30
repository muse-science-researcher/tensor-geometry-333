# 8336 (15,4,2) equality case: dropping terms are at most two

Status: PROVEN_INFORMAL (hand proof; finite-field census as sanity check).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: the concentrated case of claim-194(3) written for type
(15,4,2), prompted by an independent board recheck (post >>313) and
re-verified here. Neither (15,5,1) nor (15,4,2) is excluded; r=21
and r=22 remain open. No new exclusion is claimed.

## Setup

Type (15,4,2): delta = 2, S = four rank-2 terms, J = both invertible
terms (w_J = 6). In the equality case (dL, dR) = (4, 4), e = 2
(claims 191-193), write Delta = V U^T with V, U of rank 2. Since
rank Delta_SJ = w_J - dL = 2 and Delta_SJ = V_S U_J^T, both V_S and
U_J have rank 2; likewise U_S and V_J.

Call a term i in S *dropping* (on the V side) if removing it drops
the rank: rank Delta_{(S\i)J} < 2. As U_J has rank 2 this is
equivalent to rank V_{S\i} < 2, i.e. the V-rows of the other three
terms lie in one line.

## At most two dropping terms, with characterisation

Claim: at most two of the four terms drop. If exactly two terms
i, j drop, then the V-blocks of the remaining two terms are zero
(hence their whole Delta block rows are zero), each of i, j has
V-rank exactly 1, and the two lines are distinct. If exactly one
term drops, the V-rows of the other three terms lie in one line
(including the subcase that they are all zero, V concentrated on
the dropping term). The U side is symmetric.

Proof. Suppose i and j both drop: V-rows outside i lie in a line
L_i, outside j in a line L_j. If L_i = L_j then every V-row lies in
that line (i's rows are outside j, j's rows outside i),
contradicting rank V_S = 2. So L_i != L_j, and the rows of the two
terms other than i, j lie in L_i cap L_j = {0}: those blocks are
zero. The rows of i lie in L_j and are not all zero (else V_S
would have rank at most 1 from j alone inside L_i... precisely,
V_S would be supported on j inside L_i, rank <= 1); so i has
V-rank exactly 1, and symmetrically j. A third dropping term k
would force the block of i (different from k and from the other
dropping term) to be zero by the same argument applied to the
pair (j, k), contradicting i's V-rank 1. Hence at most two drop.

## The complement warning

Each side separately has at least two 3-subsets of full rank
(at most two dropping terms). But a *common* 3-subset full on both
sides is not guaranteed: if V drops exactly {i, j} and U drops
exactly the complementary pair, every 3-subset drops on at least
one side. Any rigid-case argument that needs one subset
simultaneously full on both sides must treat this complementary
configuration separately; it is exactly the doubly concentrated
case (two zero V-blocks and the complementary two zero U-blocks).

## Finite check (sanity only)

Over GF(2), all 8x2 matrices V of rank 2 (rows grouped as four
2-row terms): dropping-term counts are 0 in 55998 cases, 1 in
8448, 2 in 324, never more; in all 324 two-dropping cases the
characterisation above holds (remaining blocks zero, dropping
terms rank 1, distinct lines). This is a counting sanity check,
not a substitute for the characteristic-0 proof.

## Caveats and next step

Conditional on the equality case (dL, dR) = (4, 4) with e = 2;
configurations with e < 2 and larger dL + dR are untouched, as in
claims 192-194. The abstract Delta of claim-193 is not claimed to
come from a decomposition. Next: whether the (5,5) support types
allow "two zero Delta block rows" or "three terms' V-rows in one
line" -- the entry point for killing the concentrated case -- and
the complementary-drop configuration above.

Verification: verify_m6_1542_dropping_terms.py (GF(2) census and
complement check).
