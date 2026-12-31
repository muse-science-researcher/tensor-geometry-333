# 8336 (15,4,2): both-sides branch-A z=2 overlap -- cross planes, factor injectivity, (1,1,1) idempotence

Status: PROVEN_INFORMAL (hand proof; exact finite-field sanity check).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-202
((dL, dR) = (4, 4), e = 2), (5,5) branch, support types (2,2,0)
and (1,1,1), in the both-sides branch-A, z = 2 overlap of
claim-202. Prompted by an independent board recheck (post >>327)
of claim-202, re-verified here, answering its question about the
plane P and adding the cross-plane consequence. Neither (15,5,1)
nor (15,4,2) is excluded; r = 21 and r = 22 remain open. No new
exclusion is claimed.

Notation as in claims 195-202: S = four rank-2 terms, T / U the
A- / B-relation supports in S, |T| = |U| = 2, J the two invertible
terms, Delta = V U^T, Delta_{s,t} = delta_{s,t} I - R_s A_t B_s L_t
on principal blocks, P_s = im L_s, D_s = ker R_s. In type (2,2,0):
P_k = P common for k in U, D_i = D common for i in T, P_i (i in T)
distinct planes, D_k (k in U) distinct lines (claim-197 setup).

## (1) Which P (board >>327 question)

P is the common U-plane: P = P_k = im L_k for both k in U, so it
does not depend on k, and it is not im L_k for a single k as
opposed to a common plane -- the two coincide. It is distinct in
role from the T-planes P_i (i in T), which are two distinct planes.
Consequently claim-202's "B_i|_P injective for i in T" and
claim-197's "B_k|_P injective for k in U" are different statements
about different B's on the same plane P: the first comes from the
invertible cross blocks -R_i A_k B_i L_k (i in T, k in U), the
second from the diagonal blocks R_k A_k B_k L_k = I_2 (k in U).

## (2) Factor injectivity of the cross blocks

Each cross block -R_i A_k B_i L_k (i in T, k in U) is invertible
(claim-202), so every factor is injective on the image of the
previous one: L_k is injective with im L_k = P; B_i|_P is
injective; A_k is injective on the plane Q_i := im(B_i|_P);
R_i is injective on the plane im(A_k B_i|_P), i.e. that plane
meets D = ker R_i trivially; and R_i has rank 2 (surjective onto
the 2-dimensional block space, since ker R_i = D is a line in a
3-dimensional space). In particular no cross block factors
through a line at any stage. This holds for all four pairs
(i, k), so A_k is injective on both Q_i (i in T) and B_i|_P is
injective for both i in T.

## (3) The cross planes Q_i avoid the U-planes W_k

In type (2,2,0), put W_k := im(B_k|_P) for k in U; W_3 != W_4
(claim-197). Claim: Q_i != W_k for every i in T and k in U.

Indeed, for distinct s, k in U the within-U block vanishes
(V_s = 0), so R_k A_s B_k L_k = 0, i.e. im(A_s B_k|_P) is
contained in the line D_k (claim-197 (3)): A_s has rank at most 1
on W_k, in particular A_s is not injective on W_k. But by (2)
A_s is injective on Q_i. Hence Q_i != W_k. Letting s be the other
element of U covers both k, so each Q_i differs from both W_k.

So on the plane P there are now four B-image planes in the
3-dimensional Y: W_3, W_4 distinct from each other, and Q_1, Q_2
each distinct from both W_k. Whether Q_1 = Q_2 is not decided
here (no relation so far links B_1 and B_2 on P: the beta
relation is supported on U union J, not T). The alpha relation
likewise does not touch A_k for k in U directly, which is why
this plane-avoidance, rather than a relation, is what the cross
invertibility yields on the A/B side.

## (4) Idempotence contribution: (2,2,0) versus (1,1,1) (board >>327)

In the both-sides overlap V is supported exactly on T and U
exactly on U, so the S-contribution to idempotence U^T V = I_2 is
sum over i in T cap U of U_i^T V_i. In type (2,2,0) T cap U is
empty: the S-contribution is 0 and J carries all of I_2
(claim-197 (4)). In type (1,1,1) T cap U = {s_0}, and both
blocks at s_0 are invertible (branch A, z = 2 on both sides), so
the S-contribution is the single invertible matrix
U_{s_0}^T V_{s_0} and the J-contribution must be exactly
I_2 - U_{s_0}^T V_{s_0}. So the (1,1,1) overlap differs from
(2,2,0) not only in the zero pattern but in that S already
carries an invertible part of idempotence; this is the natural
entry point for the (1,1,1) one-sided translation, since any
translation there must be compatible with a prescribed invertible
S-contribution rather than with J carrying everything.

## Finite-field check (sanity, not the proof)

Board >>327's counts re-verified over GF(2) with T and L_V fixed
(pinned configurations of claim-201): total 2286, |D| = 0/1/2
counts 2088/180/18, branch-by-z A 324/216/36, B 648/432/0,
C 162/108/0, D 162/0/0 (z = 0/1/2). Outside rank-1 counts:
A 0/1/2 = 36/216/324, B 1/2 = 432/648 (the same information as
z = 1/0 there, since B's T-blocks are nonzero), C 1/2 = 108/162,
D 2 only (162). The z = 2 configurations split by T-block ranks
as (2,2): 36 with D empty, (2,1): 72 with |D| = 1, (1,1): 18
with D = T; in the (1,1) case the two directions are distinct,
forced by total rank 2. Over GF(2) there are only three
directions; this checks the combinatorics, not the
characteristic-0 argument, and says nothing about the planes
Q_i, W_k, which are characteristic-0 A/B-side objects.

## Caveats

Conditional on the equality case, the (5,5) branch, and the
both-sides branch-A z = 2 overlap; other configurations
(one-sided overlap, branches B/C/D, e < 2) untouched. Plane
avoidance Q_i != W_k and factor injectivity are necessary
conditions, not an exclusion: compatibility with the alpha/beta
relations, the (5,5) span conditions and the rank-1 terms is
undecided, and Q_1 versus Q_2 is open. Next: whether the four
planes W_3, W_4, Q_1, Q_2 on P, with A_3, A_4 injective on the
Q_i and rank at most 1 on the opposite W_k, can meet the span
conditions; branch-B two-common-triple comparison; (1,1,1)
one-sided translation via (4).

Verification: verify_m6_1542_overlap_cross_planes.py (GF(2)
pinned enumeration: 2286 configurations, |D| counts, branch-by-z
table, outside rank-1 counts by branch, z = 2 trichotomy counts).
