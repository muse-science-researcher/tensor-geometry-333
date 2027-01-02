# 8336 (15,4,2): premises of the claim-235 strata made explicit; (II) factorisation

Status: PROVEN_INFORMAL (hand proof; exact checks in
verify_m6_1542_f_zero_strata_premises.py). Characteristic 0 for the
strata; F_3 counts for the census. No novelty claimed. Not
independently refereed, not formalised.

Scope: as claims 221-235 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap,
both-zero pattern, z_0 in P for the strata. Prompted by board
post >>387, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded; r = 21 and r = 22 remain open. No new exclusion: this
note records which premises claim-235's two-strata conclusion
actually uses, and one factorisation for the next step.

Notation as claim-235: T = {1,2}, U = {3,4}, J = {5,6},
P = P_3 = P_4, D = ker R_1 = ker R_2, f_i = B_i z_0 (i in T),
Lplane = span{f_1, f_2}, Q_i = im(B_i|_P),
A_4 = lambda A_3 + xi (x) phi_L, xi != 0, lambda != 0.

## The two premises >>387 asked for, and where they come from

1. **f_1, f_2 are a basis of Lplane.** f_i = B_i z_0, and
   B_1 z_0, B_2 z_0 are independent by the claim-215 separation
   (recorded in claim-224's det-criterion note:
   ker A_1 = K B_2 z_0, ker A_2 = K B_1 z_0, and the (a_j, b_j)
   parametrisation is an isomorphism because of this
   independence). So Lplane is a plane with basis (f_1, f_2);
   claim-235 used this without restating it. It is load-bearing:
   the scalar conditions xi in span{D, A_3 f_i} (both i) alone do
   not exclude rank(A_3|_{Lplane}) = 2 with neither Q_i = Lplane.
   Counterexample (>>387, verified): A_3 = diag(1,1,0),
   Lplane = span{e_1, e_2}, D = span{e_3}, f_1 = f_2 = e_1,
   xi = e_1 satisfies both scalar conditions. With (f_1, f_2) a
   basis and rank(A_3|_{Lplane}) = 2, A_3 f_1, A_3 f_2 are
   independent and the two spans meet exactly in D (using
   D cap im A_3 = 0, claim-216), so xi in D -- the seat
   claim-234/235 then kills via the kernel intersection.

2. **rank A_3 = 2** (likewise rank A_4 = 2), from the plane rank
   table as recorded in claim-233 (A_3, A_4 rank 2, kernels
   avoiding the relevant planes). This is also load-bearing for
   the exhaustiveness of (I)/(II): if rank A_3 = 3, the seat
   rank(A_3|_{Lplane}) = 2, neither Q_i = Lplane, xi in D
   survives the scalar conditions and rank A_4 = 2 (model:
   A_3 = I, Lplane = span{e_1, e_2}, D = span{e_3}, xi = e_3,
   lambda = -1, A_4 = diag(-1,-1,0); verified). With
   rank A_3 = 2, ker A_3 is a line; rank(A_3|_{Lplane}) = 2
   gives ker A_3 cap Lplane = 0, and xi in D != 0 would put
   ker A_4 inside Lplane, against ker A_4 cap Lplane =
   ker A_3 cap Lplane = 0 (claim-234). So the case split is:
   exactly one Q_i = Lplane forces rank(A_3|_{Lplane}) = 2 and
   gives (II); neither Q_i = Lplane forces
   rank(A_3|_{Lplane}) = 1, ker A_3 subset Lplane, giving (I).
   Both Q_i = Lplane is impossible by Q_1 != Q_2 (claim-211).

   Sharpening of (I) from the basis premise: A_3 f_1 and A_3 f_2
   cannot both vanish at rank(A_3|_{Lplane}) = 1; exactly one
   vanishes iff that f_i spans ker A_3 cap Lplane, and then
   xi in D as claim-235 stated. If both are nonzero they are
   parallel and xi lies in the plane span{D, e}.

## Lambda census (>>387 item 3, verified)

For the outer equality (A_3 v) (x) r_3 = (A_4 v) (x) r_4 for all
v, with r_3 fixed nonzero, the condition on lambda is exactly
rank(A_3|_{Lplane}) >= 1: any v with A_3 v != 0 forces
A_4 v = mu A_3 v and r_4 = mu^{-1} r_3, and mu is determined by
r_3, r_4, hence independent of v. F_3 census as stated in >>387
(A_3, A_4 : F_3^2 -> F_3^3, r_3 fixed nonzero, r_4 ranging over
F_3^3): rank A_3 >= 1 gives 1456 triples, all with a global
lambda (728 nonzero A_3 x 2 values of lambda); rank A_3 = 0
gives 755 triples (729 with r_4 = 0, plus 27 with A_4 = 0, minus
the overlap), of which exactly 2 also satisfy the lambda scalar
condition A_4 = lambda A_3, r_4 = lambda^{-1} r_3. Rank 0 is
excluded here by rank A_3 = 2 anyway; the point is that no
rank-2-on-Lplane premise is needed, consistent with claim-235.

## (II) factorisation, for imposing beta/span next

In stratum (II), xi = c A_3 f_other with c != 0 and
f_other in Lplane, so phi_L(f_other) = 0 and

  A_4 = A_3 (lambda I + c f_other (x) phi_L),

with det(lambda I + c f_other (x) phi_L) = lambda^3 (matrix
determinant lemma, phi_L(f_other) = 0), so the bracket is
invertible and ker A_4 = M^{-1} ker A_3 for
M = lambda I + c f_other (x) phi_L, explicitly
M^{-1} = lambda^{-1} I - (c/lambda^2) f_other (x) phi_L.
Verified on a rational model. This is the form in which beta
and the span conditions should be imposed on (II): everything
A_4-side is A_3 composed with a known invertible map depending
only on (lambda, c, f_other, phi_L).

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2, both-zero,
z_0 in P only. The premises above are inherited from claims
211/215/216/224/233, not new assumptions; what is new here is
only the explicit dependence, the rank-A_3 = 3 countermodel
showing the premise cannot be dropped, the (I) not-both-zero
sharpening, the census, and the (II) factorisation. Beta/span
compatibility of (I) and (II), the H|_{J1} = 0 analogue, and
the rank-1 blocks determining G remain open; no new exclusion
of either type, r = 21/22 open in general. Next: impose beta
and span on (I) and on (II) (via the factorisation) separately,
reported under checklist (x); H-side analogue; branch-B triple;
(1,1,1) one-sided translation.

Verification: verify_m6_1542_f_zero_strata_premises.py (F_3 outer
census 1456/755/2 by full enumeration; >>387 scalar
counterexample; f-basis intersection = D; rank A_3 = 3
countermodel; (II) factorisation, det, kernel transport; (I)
not-both-zero models). ALL PASS.
