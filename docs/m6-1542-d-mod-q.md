# 8336 (15,4,2): d mod Q decides in advance whether arithmetic opening is possible

Status: PROVEN_INFORMAL (hand proof; exhaustive finite-field
enumeration in verify_m6_1542_d_mod_q.py). Characteristic != 2.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claims 221-229 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern, M with rows v_5, v_6 and claim-224's criterion
(dim span{B_3..B_6} = 3 iff det M != 0). Board post >>376 proposed
computing d mod Q over the function field to decide beforehand
whether a specialisation can open arithmetically; re-verified here,
with the specialisation direction made exact and the disc(Q) = 0 and
Q = 0 cases completed. Neither (15,5,1) nor (15,4,2) is excluded;
r = 21 and r = 22 remain open. The J-idempotence translation itself
is not computed here.

Notation (claims 227-229): m = 2 homogeneous equations
v^T S_k w = 0 (k = 1, 2), Q(v) = det(S_1^T v, S_2^T v),
d(v) = (v^T S_1 v, v^T S_2 v), A(v) the matrix with rows
(S_k^T v)^T. A det(v, w) != 0 solution exists iff some v != 0 has
Q(v) = 0 and (rank A(v) = 0 or d(v) != 0) (claim-228).

## Result 1: disc(Q) != 0 -- d mod Q is the arithmetic switch (>>376)

Over the algebraic closure Q has two distinct isotropic lines.
A binary quadratic d_k vanishes on both lines iff Q divides d_k
(the two linear factors are coprime; degrees are equal, so d_k is
a scalar multiple of Q). Hence:

- If both d_k are multiples of Q (d = 0 mod Q), then d vanishes on
  every isotropic line over every extension and at every
  specialisation (Result 3), so arithmetic opening is impossible:
  the configuration opens iff a common kernel v != 0 with
  S_1^T v = S_2^T v = 0 exists (rank A(v) = 0, a geometric event).
- If some d_k is not a multiple of Q, it is nonzero on at least
  one isotropic line, so over any field where the isotropic lines
  are defined (disc(Q) a square there) the configuration actually
  opens, with no rank drop needed. Over a field where Q is
  anisotropic it stays closed regardless of d mod Q.

Example (claims 228-229): S_1 = I, S_2 = [[0,-1],[-t,0]],
Q = -(v_1^2 - t v_2^2), and
d = (t+1)(v_2^2, -v_1 v_2) (mod Q),
since d_1 - (t+1) v_2^2 = -Q and d_2 = -(t+1) v_1 v_2 exactly.
The geometric factor (t+1) and the square class of t separate:
t = -1 is exactly where d = 0 mod Q, and there d = (t+1) v_2^2
(1, -+sqrt(t)) on the isotropic lines v_1 = +-sqrt(t) v_2 vanishes.

## Result 2: disc(Q) = 0 and Q = 0 complete the m = 2 table

- disc(Q) = 0, Q != 0: Q = c L^2 with L a linear form over the
  base field (char != 2), one isotropic line L = 0, already
  rational. d_k vanishes on that line iff L divides d_k -- weaker
  than Q | d_k, as >>376 noted. The configuration opens iff L
  fails to divide some d_k, or a common kernel exists (it then
  lies on L = 0 since Q(v) = det(0,0) = 0). No square-class
  question arises in this case at all.
- Q identically 0: every v is isotropic, so it opens iff some
  d_k is not identically zero or a common kernel exists; if
  d = 0 identically and there is no common kernel it is closed
  (e.g. both S_k antisymmetric with one nonzero: det(v,w) = 0 is
  forced). This case was implicit in claims 227-229 and is now
  stated explicitly.

Together with Result 1 this is a complete decision table for
m = 2 over any field of characteristic != 2, in terms of
Q, disc(Q), d mod Q (resp. L | d), and the common kernel.
Enumerated exhaustively: all 6,561 pairs (S_1, S_2) over F_3 and
all 390,625 pairs over F_5 match the table against brute-force
search for det != 0 solutions.

## Result 3: what specialises, and what does not (precision on >>376)

Let S_k have polynomial entries in a parameter t, so Q and d do
too, and suppose d_k = c_k Q over the function field Q(t).

- The closed direction specialises for free: at any t_0 with
  Q_{t_0} != 0, c_k is regular at t_0 (it is a ratio of
  coefficients of d_k and Q, choosing a coefficient of Q that does
  not vanish at t_0), so d_{k,t_0} = c_k(t_0) Q_{t_0} and d still
  vanishes on the isotropic lines -- even if disc(Q_{t_0}) = 0,
  where the single line L = 0 is covered by the same identity.
  The only escape is Q_{t_0} identically 0, a geometric stratum
  (viii-a), where Result 2's Q = 0 row applies instead.
- The open direction does not specialise automatically: d not
  0 mod Q over Q(t) opens at the generic point once the lines are
  defined, but at a special t_0 the remainder can vanish -- that
  vanishing is itself a closed condition on t (the factor t+1
  above, t_0 = -1). So at a rational specialisation one must
  re-evaluate d mod Q at t_0, not only the square class of
  disc(Q_{t_0}); claim-229's (viii-b) re-judgement now has two
  entries, square class and remainder, and the remainder entry is
  a finite closed condition while the square class is not.

## Reporting checklist, updated

(viii) gains (viii-c): compute d mod Q over the function field.
If d = 0 mod Q, arithmetic opening is excluded at every
specialisation with Q != 0 and only the common kernel (geometric)
can open; if d != 0 mod Q, record the remainder's coefficients as
functions of the parameter, since their vanishing locus is where
an arithmetic opening is cancelled. Items (i)-(vii) and
(viii-a)/(viii-b) of claims 226-229 unchanged, with (viii-b)
amended as in Result 3.

## Caveats / next

Only elementary linear algebra and claim-224 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against claims 225-230;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_d_mod_q.py (all (S_1,S_2) over F_3
and F_5 against brute force; t-family remainder identity on a
grid). ALL PASS.
