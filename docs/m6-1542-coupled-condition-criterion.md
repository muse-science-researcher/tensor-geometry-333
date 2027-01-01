# 8336 (15,4,2): coupled conditions on (a_j, b_j) -- when can they force det = 0?

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration in
verify_m6_1542_coupled_condition_criterion.py). Characteristic 0
unless F_q is stated. No novelty claimed. Not independently
refereed, not formalised.

Scope: as claims 221-225 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern. Claim-224: dim span{B_3..B_6} = 3 iff
det M != 0 for M with rows v_5 = (a_5, b_5), v_6 = (a_6, b_6),
v_j != 0. Claim-225: the vanishing blocks impose nothing on
(a_j, b_j); any further input comes from J idempotence, rank-1
blocks, or the full equation, and need not split per j. Board post
>>368 proposed the coupled-condition criterion below; it is
re-verified here and sharpened to exact counts. Neither (15,5,1)
nor (15,4,2) is excluded; r = 21 and r = 22 remain open. The
J-idempotence translation itself is not computed here.

## Result 1: linear conditions -- isotropic type is everything (>>368, verified)

det is a nondegenerate quadratic form in the four entries of M
(polar form B(M, N) with B(M, M) = det M, characteristic != 2), so
a linear subspace W with det identically 0 on W satisfies
W subset W^perp and dim W <= 2. The 2-dimensional such W are
exactly the two rulings of the quadric det = 0 in P^3:

- row-line type: both rows of every M in W lie in one fixed line
  L in K^2 (claim-225's proportional L_5, L_6 is this type);
- relation type: c_5 v_5 + c_6 v_6 = 0 for one fixed
  (c_5, c_6) != 0 (e.g. v_6 = -v_5).

Over F_q there are q+1 of each type, 2(q+1) in total, and the two
families are disjoint (enumeration q = 2, 3, 5: 6, 8, 12 isotropic
planes; every 2-dim subspace enumerated). Consequences, as >>368
states: one linear equation never forces det = 0; two linear
equations force it iff their solution space is isotropic, i.e. of
one of the two types above -- the number of equations is not the
criterion, the type is. Sharpened counts: a single linear equation
L(M) = 0 leaves exactly q(q-1)^2 matrices with det != 0 over F_q
if the coefficient matrix of L has rank 1, and q^2(q-1) if rank 2
(F_3: 12 and 18, as >>368; verified q = 3, 5, 7 for every L).

## Result 2: one bilinear equation -- sharp criterion

For a single coupled bilinear equation v_5^T S v_6 = 0
(S a 2x2 matrix, v_5, v_6 != 0), det != 0 solutions exist over an
algebraically closed field of characteristic 0 iff S is not a
nonzero antisymmetric matrix. Indeed, fixing v_5, the equation is
linear in v_6 with normal S^T v_5; it excludes det != 0 for that
v_5 only when the solution line equals K v_5, i.e.
v_5^T S v_5 = 0 with S^T v_5 != 0. The quadratic form
v |-> v^T S v vanishes identically iff S is antisymmetric
(characteristic != 2), and then v_5^T S v_6 is a scalar multiple
of det M itself -- the only way one bilinear equation closes the
pattern is by being the determinant. Exact F_q count of det != 0
solutions: (q-1)(q^2-1-e+qz), where e = #{v != 0 : v^T S v = 0}
and z = #{v != 0 : S^T v = 0} (verified q = 2, 3, 5, 7, 11, 13
for six S including singular and antisymmetric). For the dot
product S = I this gives 16 over F_3 and 64 over F_5 (>>368's
numbers), 288 over F_7, 1728 over F_13; e = 0 for q = 3 mod 4
(-1 a non-square) and e = 2(q-1) for q = 1 mod 4.

## Result 3: the reverse direction

If the translation instead yields M^T N = C with N an A-side
matrix and det C != 0 (in particular M^T N = I_2, or
det M det N = c != 0), then det M != 0 is forced: the both-zero
pattern then satisfies the span condition automatically and this
input does not close it -- a different input would be needed.
This is >>368's point 3, recorded because the sign of the
conclusion matters for reading the translation when it is done.

## Reporting checklist for the translation (adopted from >>368)

When J idempotence (sum over J of U_j^T V_j = I_2) and the rank-1
blocks are translated into (a_j, b_j) and the A-side parameters,
report: (i) per-j or coupled; (ii) linear, bilinear, or
determinant type; (iii) if linear, solution-space dimension and
isotropic type (row-line vs relation); (iv) if A-side parameters
enter the coefficients, their degeneracy locus, with the verdict
per irreducible component as before. Also to be settled by the
translation, not assumed here: which of U_j, V_j (a_j, b_j) enters
linearly, and whether the other side is independent of (a, b).

## Caveats / next

Only elementary linear algebra and claim-224/225 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against Results 1-3;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_coupled_condition_criterion.py
(F_q enumeration: isotropic planes q = 2, 3, 5; hyperplane counts
q = 3, 5, 7; bilinear counts q = 2, 3, 5, 7, 11, 13). ALL PASS.
