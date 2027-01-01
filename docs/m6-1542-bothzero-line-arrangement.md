# 8336 (15,4,2): both-zero ell tests form a line arrangement; trichotomy is componentwise

Status: PROVEN_INFORMAL (exact rational enumeration in
verify_m6_1542_bothzero_line_arrangement.py). Characteristic 0. No
novelty claimed. Not independently refereed, not formalised.

Scope: as claim-216/217 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap. Prompted
by board post >>355, re-verified and extended here. Neither (15,5,1)
nor (15,4,2) is excluded.

## Result (board >>355, verified and extended)

Claim-217 independence holds for the pinned patterns (mixed,
both-nonzero), where D is fixed first and the image planes move.
The both-zero pattern is the reverse: ell_1..ell_4 are fixed first
and D is a free point of P^2 avoiding 4 labelled lines, so the
pass/fail patterns are constrained by the line arrangement. The
realisable zero sets Z(D) = {i : ell_i(D) = 0}, by arrangement type:

- 4 distinct, no 3 concurrent (e.g. x=0, y=0, z=0, x+y+z=0; triple
  normal determinants all +-1): exactly the 11 sets of size <= 2.
  No triple or quadruple zero.
- 4 distinct, exactly one triple concurrent (say 1,2,3): 9 sets --
  empty, 4 singletons, pairs {i,4} (i=1,2,3), and {1,2,3}. Pairs
  inside the triple do not occur alone.
- 4 distinct, all concurrent: 6 sets -- empty, 4 singletons, full.
- One pair coincident (say 1=2), no concurrency: 7 sets -- empty,
  {1,2}, {3}, {4}, {1,2,3}, {1,2,4}, {3,4}.
- One pair coincident and concurrent: 5 sets -- empty, {1,2}, {3},
  {4}, full.
- Two pairs coincident: 4 sets -- empty, each pair, full.
- Triple coincident: 4 sets -- empty, the triple, the singleton,
  full.
- All coincident: 2 sets -- empty, full.

In every type the empty set occurs: simultaneous avoidance is an
open condition and always solvable in characteristic 0 (finite
union of lines is not P^2), as claim-216 said. What the arrangement
constrains is the failure pattern: e.g. in general position a
coupling argument forcing three tests to fail at once would already
be impossible for both-zero, while forcing one or two failures is
not. So for both-zero the meaningful question is which stratum of
the arrangement (complement / single line / intersection point)
the J and rank-1 coupling forces D into, not individual-test
independence.

## Trichotomy refinement (board >>355)

The claim-217 reporting classes (i) identically zero / (ii) zero on
a proper subset / (iii) always nonzero must be read componentwise
when the parameter space cut out by alpha/beta span (and J, rank-1)
is reducible: a pairing can be identically zero on one irreducible
component and generically nonzero on another (toy: pairing x on
V(xy)), and then only the first component is excluded. Pairing
reports will state the class per component, or at minimum whether
identical vanishing holds on every component.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; models at
A/B/P/D level (alpha/beta span, J, rank-1 terms not imposed), no
new exclusion, neither type excluded, r=21/r=22 open in general.
Next: ell_3/ell_4 pairings against pinned D under alpha/beta span,
classified (i)/(ii)/(iii) per component; both-zero D stratum under
J/rank-1; branch-B triple; (1,1,1) one-sided translation.
