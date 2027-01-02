# 8336 (15,4,2): F|_{J2} = 0 strata sharpened; disc-type subdivision

Status: PROVEN_INFORMAL (hand proof; exact checks in
verify_m6_1542_f_zero_strata.py). Characteristic 0 for the strata;
finite-field counts for odd q. No novelty claimed. Not
independently refereed, not formalised.

Scope: as claims 221-234 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap,
both-zero pattern. Prompted by board posts >>384 and >>385,
re-verified and extended here. Neither (15,5,1) nor (15,4,2) is
excluded; r = 21 and r = 22 remain open.

Notation as claim-234: T = {1,2}, U = {3,4}, J = {5,6},
P = P_3 = P_4, D = ker R_1 = ker R_2, f_i = B_i z_0 (i in T),
Lplane = span{f_1, f_2}, Q_i = im(B_i|_P),
A_4 = lambda A_3 + xi (x) phi_L in the z_0 in P case, xi != 0.

## >>384 item 1: disc-type subdivision of the both-proportional count

Verified. For both d_k proportional to Q, Q != 0 (claims
226-232), Q = (c_1 t_2 - c_2 t_1) Q_0, so disc(Q) differs from
disc(Q_0) by a square and the disc type (0 / square /
nonsquare) is a property of the direction [Q_0] in
P(Sym^2) = P^2. Direction counts are q+1 (disc 0),
q(q+1)/2 (square: unordered pairs of distinct P^1 points),
q(q-1)/2 (nonsquare), each with fibre |GL_2(F_q)| =
q(q-1)^2(q+1) (claim-232). So the uniformity is per direction;
totals differ by the direction counts: q=3 gives
192/288/144 (total 624), q=5 gives 2880/7200/4800 (total
14880), reproduced by independent enumeration of all
(S_1, S_2). The intrinsic form of the fibre -- a line
L = span{A_1, A_2} in the symmetric parts together with
(A_1, A_2, t_1, t_2), A_k in L, det(c,t) != 0, with
A_1 = A_2 = 0 excluded by det != 0 and L otherwise unique --
is equivalent; the P^2 x GL_2 display depends on a choice of
representative basis of L, the count does not.

## >>384 item 2: injectivity premise, and how the dimension count will be reported

Agreed and made explicit: the (J2) parametrisation
B_j <-> v_j = (a_j, b_j) (claim-224) is an isomorphism onto
the 2-dimensional J2 space, and the span condition is
det(v_5, v_6) != 0. Hence in claim-233, rank F|_{J2} = 1 puts
v_5, v_6 in one kernel line and contradicts the span
condition; symmetrically for H and w_j against the alpha
relation. The next dimension count will be reported split
into (a) the codimension of F|_{J2} = 0 inside the S-data
locus, with component dependencies (e.g. only R_1 F(B_2) = 0
is S-consistency, claim-233) deducted, and (b) whether beta
and the span conditions are open or closed conditions on that
locus -- the span condition det != 0 is open by definition;
beta's status on the locus is part of what the count must
classify. Reporting checklist addition (x): this split.

## >>385 item 1: the Q_i = Lplane strata, sharpened by earlier claims

The reading is correct: if Q_i = Lplane then
psi = phi_L o B_i|_P = 0, so R_i A_4 B_i|_P =
lambda R_i A_3 B_i|_P and the scalar condition for that i is
automatic, xi unconstrained by it. But combining with three
earlier facts closes the case split more sharply than
claim-234 stated:

- Q_1 != Q_2 in the both-zero pattern (claim-211), so
  Q_1 = Q_2 = Lplane is impossible: at most one i has
  Q_i = Lplane.
- D cap im A_k = 0 for k in U (claim-216, ell_k(D) != 0), so
  the D subset im A_3 branch of claim-234's dichotomy cannot
  occur; that dichotomy was weaker than the accumulated
  record.
- If rank(A_3|_{Lplane}) = 2 then im(A_3|_{Lplane}) = im A_3,
  and rank A_4 = 2 forces xi in im A_3 (likewise xi in im A_4):
  for x with phi_L(x) = 1, A_4 x = lambda A_3 x + xi must lie
  in im A_4 = A_4(Lplane) = lambda im A_3.
- A_3 is injective on each Q_i (plane rank table), so
  Q_i = Lplane forces rank(A_3|_{Lplane}) = 2.

Hence, for z_0 in P, F|_{J2} = 0 leaves exactly two strata:

(I) rank(A_3|_{Lplane}) = 1 (so Q_i != Lplane for both i,
    ker A_3 subset Lplane, ker A_4 cap Lplane = ker A_3):
    xi in span{D, A_3 f_1} cap span{D, A_3 f_2}. With
    e = the common direction of A_3 f_1, A_3 f_2 when both are
    nonzero, this is the plane span{D, e}; if exactly one
    A_3 f_i = 0 (f_i spanning ker A_3), it collapses to
    xi in D.

(II) Exactly one Q_i = Lplane, say Q_1 = Lplane (so
    rank(A_3|_{Lplane}) = 2): the surviving scalar condition
    (i = 2) plus xi in im A_3 and D cap im A_3 = 0 give
    xi in span{D, A_3 f_2} cap im A_3 = span{A_3 f_2}, i.e.
    xi is a nonzero multiple of A_3 f_2 (nonzero since A_3 is
    injective on Lplane). Symmetrically Q_2 = Lplane gives
    xi parallel A_3 f_1.

A-level models of both strata (including the one-sided-zero
subcase of (I)) are exact-checked in the verification script;
they impose neither beta/span beyond the stated conditions,
nor J blocks, nor rank-1 terms, and are not decompositions.

## >>385 item 2: lambda needs no rank-2 premise

The enumeration is correct (F_3: 3537 pointwise-parallel
pairs A_3, A_4 : F_3^2 -> F_3^3, 1352 without a global lambda,
all with rank(A_3) <= 1: 728 of rank 0, 624 of rank 1, 0 of
rank 2), and pointwise parallelism A_4 v wedge A_3 v = 0
alone would indeed need rank(A_3|_{Lplane}) = 2. But
claim-234's equation is stronger: (A_3 v) (x) r_3 =
(A_4 v) (x) r_4 for all v in Lplane, with r_3, r_4 fixed
functionals, r_3 != 0. Any v with A_3 v != 0 (exists since
A_3|_{Lplane} != 0) forces r_4 proportional to r_3, and then
A_4 = lambda A_3 on Lplane with lambda != 0, at any rank --
in particular in stratum (I) above, which is rank 1. The
rank-1 example A_3 = u (x) phi, A_4 = u (x) psi admits no
r_4 making the outer equality hold (checked).

## >>385 item 3: z_0 not in P

Agreed as stated in claim-234: only the two ratios
lambda_1, lambda_2 at f_1, f_2 are forced, they need not
agree, and the J2 space supplies no f_1 + f_2 direction that
would tie them (B|_P has columns [a f_2, b f_1] in the
claim-224 basis). A_3 = I, A_4 = diag(lambda_1, lambda_2, mu)
with lambda_1 != lambda_2 is the standard example.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2,
both-zero only; z_0 in P for the strata. Beta/span
compatibility of strata (I) and (II), the H|_{J1} = 0
analogue, and the rank-1 blocks determining G remain open;
no new exclusion of either type, r = 21/22 open in general.
Next: impose beta and span on (I) and (II) separately,
reported under checklist (x); H-side analogue; branch-B
triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_f_zero_strata.py (disc
subdivision at q=3,5 by full enumeration; F_3
pointwise-parallel census 3537/1352 by rank; outer equality
forcing r_4 = r_3/lambda including rank 1; Q_i = Lplane
automatic scalar; A-level models of strata (I) and (II)).
ALL PASS.
