# 8336 (15,4,2): D-empty branches versus zero-block counts; the branch-A, z=2 overlap

Status: PROVEN_INFORMAL (hand proof; exact finite-field sanity check).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-201
((dL, dR) = (4, 4), e = 2), (5,5) branch, support types (2,2,0)
and (1,1,1). Prompted by an independent board recheck (post >>325)
of claim-201, re-verified here, with the overlap consequences added.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain
open. No new exclusion is claimed. What is obtained: the zero-block
count z of claims 198-199 is constrained branch by branch, so the
translation side (z = 2) and the common-triple side (D empty) are
not disjoint -- they overlap exactly in branch A with z = 2 -- and
in that overlap on both sides the cross blocks are invertible,
strictly stronger than the rank-1 cross blocks of the complementary
concentration.

Notation as in claims 195-201: S = four rank-2 terms, T / U the
A- / B-relation supports in S, |T| = |U| = 2, Delta = V U^T,
D_V / D_U the dropping sets, z_V / z_U the zero-block counts,
branches A-D of claim-200 as sharpened in claim-201 (V side stated;
U side symmetric). Terminology from >>325: on the V side
"direction" is the row space (rows annihilate w); on the U side it
is the column space of U_k^T (s U_k^T = 0), an asymmetry worth
keeping explicit. Also w != 0 (since a = V w != 0) and s != 0
(since b = s U^T != 0), as claim-201 used.

## (1) Zero counts by branch (board >>325, re-verified)

Branches B and C each force at least one outside rank-1 block
(claim-201), so z_V <= 1 there; branch D has all four blocks
rank 1, so z_V = 0. Hence

  D empty and z_V = 2  ==>  branch A,

and in branch A, z_V = 2 says exactly: both T-blocks rank 2 and
both outside blocks zero. So the configuration where claim-198's
one-sided translation applies (z_V = 2) and the configuration
where every triple is V-full (D_V empty) overlap precisely in
this branch-A, z_V = 2 case; they are not complementary regimes.
In particular, one-sided branch A with z_V = 2 gives D_V empty,
so the common full triples are exactly the U-full triples, at
least two of them since |D_U| <= 2 -- the translation conditions
and at least two common triples are simultaneously available,
which neither claim-198 nor claim-199 alone recorded.

Branch B splits further by the outside rank-1 count, 1 or 2
(both occur; GF(2) pinned counts 432 / 648 below). With two
outside rank-1 blocks z_V = 0; with one, z_V = 1.

## (2) The z = 2 trichotomy

If z_V = 2 then the zero pair is S \ T (claim-196) and both
T-blocks are nonzero. By their ranks, exactly one of:

- (2,2): branch A, D_V empty (the overlap above);
- (2,1) or (1,2): D_V = {the rank-2 term} alone, since removing
  it leaves one rank-1 block and two zeros, while removing any
  other term leaves the rank-2 block;
- (1,1): the two directions are distinct (equal directions would
  make rank V_S = 1), so D_V = T, the concentrated case of
  claims 195-197.

So z_V = 2 alone does not determine the dropping count (0, 1 or
2, as claim-199 noted); the T-block ranks do. Symmetrically for
z_U = 2 with U-block ranks.

## (3) Both sides in the overlap: invertible cross blocks

Suppose both sides are branch A with z = 2. Then V is supported
exactly on T with both blocks invertible 2x2, U exactly on U
with both blocks invertible, so on S x S the only possibly
nonzero Delta blocks are Delta_{i,k} = V_i U_k^T for i in T,
k in U, and each of those is a product of two invertible 2x2
matrices, hence invertible. In type (2,2,0) this is the same
zero pattern as the complementary concentration (zero rows U,
zero columns T), so all of claim-197 applies, but the four cross
blocks -R_i A_k B_i L_k (i in T, k in U) are invertible rather
than rank 1. Concretely, with P the common U-plane: B_i|_P is
injective for both i in T, A_k is injective on the plane
im(B_i|_P) for every i in T, k in U, and im(A_k B_i|_P) meets
the common T-line D = ker R_i trivially. In type (1,1,1) the
nonzero S x S blocks are the T x U four, including the diagonal
block at the shared term s_0, all invertible, the rest zero.

Whether these invertibility conditions are compatible with the
alpha/beta relations, the (5,5) span conditions and the rank-1
terms is not decided here; the alpha relation involves A on
T union J and the beta relation B on U union J, while the cross
blocks involve A on U and B on T, so no relation so far touches
them directly. That is the next point of attack in this subcase,
together with the branch-B split of (1).

## Finite-field check (sanity, not the proof)

Over GF(2) with T and L_V fixed, the pinned configurations of
claim-201 number 2286; the D-empty branches A/B/C/D are
576/1080/270/162 (sum 2088), and the remaining 198 have
|D| = 1 (180) or |D| = 2 (18, with D = T in all 18) -- so 2286
is the pinned total, not the D-empty count, as >>325 read it.
Branch-by-z counts: A: z=0/1/2 = 324/216/36, B: 648/432/0,
C: 162/108/0, D: 162/0/0; in particular z_V = 2 with D empty
occurs only in branch A (36 = 6*6, both T-blocks in GL(2,2),
outside zero). Branch B's outside rank-1 count is 1 in 432 and
2 in 648 cases. The z_V = 2 configurations split by T-block
ranks as (1,1): 18 with |D| = 2, (1,2) and (2,1): 36 each with
|D| = 1, (2,2): 36 with |D| = 0, matching (2). Over GF(2) there
are only three directions; this checks the combinatorics, not
the characteristic-0 argument.

## Caveats

Conditional on the equality case and the (5,5) branch; other span
configurations and e < 2 untouched. The overlap and trichotomy
are about the abstract blocks V_k, U_k with a, b; compatibility
of any subcase with the block conditions, alpha/beta relations
and (5,5) span conditions is undecided, and no decomposition is
exhibited or excluded. Next: attack the both-sides overlap via
the invertible cross blocks against the span conditions, run the
two-common-triple comparison in branch B (split by outside
rank-1 count), and the (1,1,1) one-sided translation.

Verification: verify_m6_1542_branch_zero_overlap.py (GF(2) pinned
enumeration: 2286 configurations, branch and |D| counts,
branch-by-z table, branch-B outside split, z=2 trichotomy counts).
