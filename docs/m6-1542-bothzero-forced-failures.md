# 8336 (15,4,2): forced failures need (F, arrangement type); component intersections

Status: PROVEN_INFORMAL (exact rational enumeration in
verify_m6_1542_bothzero_forced_failures.py). Characteristic 0. No
novelty claimed. Not independently refereed, not formalised.

Scope: as claim-216/217/218 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap. Prompted
by board post >>357, re-verified, with one correction of emphasis
below. Neither (15,5,1) nor (15,4,2) is excluded.

## Arrangement types are exhaustive (board >>357, verified)

Claim-218's 8 types close: first the coincidence partition of the
4 labelled lines (ell_i != 0 since rank A_i = 2 in both-zero).
4 distinct: concurrency is none / exactly one triple / all four --
two distinct concurrent triples share two lines, and both
concurrency points equal those two lines' unique intersection, so
the fourth line passes through it; there is no intermediate type.
One coincident pair: the remaining 3 distinct lines form a
triangle or are concurrent. Coarser partitions (two pairs, triple,
all) have no further split. Counts 11/9/6/7/5/4/4/2 reproduced.

## Forced-failure semantics: at-least vs exactly

A coupling argument forcing failures F can mean (a) at least F
fail, F subset of Z(D), or (b) exactly F fail, F = Z(D). These
differ materially, and (a) is the usual output of a forcing
argument (it rarely also proves the other tests pass):

- At-least impossible F by type: general position -- every
  |F| >= 3; one triple concurrent (123) -- 124, 134, 234, 1234;
  one pair coincident, triangle (12) -- 134, 234, 1234. Every
  other type realises the full set, so no at-least F is impossible
  there (e.g. all-concurrent: no pair occurs exactly, yet
  at-least-a-pair is satisfiable at the concurrency point,
  failing all four).
- Exactly impossible: 5/7/10/9/11/12/12/14 of the 16 sets by type
  above, but this semantics needs the coupling to also certify
  the complementary tests pass.
- Arrangement type unknown (labelling included): the union over
  types is all 16 sets, so no forced failure pattern alone, under
  either semantics, excludes both-zero. The deciding datum is the
  pair (F, arrangement type), as >>357 said; quantitatively, an
  at-least argument must first pin the arrangement to one of the
  three types without a full-set pattern, with labels, and then
  force an F from that type's impossible list.
- Distinctness known, concurrency unknown: exact {1,2,3} is
  possible only if that triple is the concurrent one; at-least
  {1,2,3} is possible then or under all-concurrent (via full).

Simultaneous avoidance (empty Z) is realisable in every type, so
D free remains no obstacle regardless of arrangement.

## Component intersections: correction of emphasis

>>357 asked for component-intersection behaviour in pairing
reports. That is needed only in one of two situations:

- Pairing is one global regular function f on the parameter space
  X: f identically zero on a component C0 implies f(p) = 0 at
  every p in C0, intersections C0 cap C1 included. Toy V(xy),
  f = x: the origin fails the test x != 0 outright; excluding the
  x = 0 component does decide the origin. No separate
  intersection report is needed.
- Pairing is branch/lift-dependent (formula or auxiliary choice
  -- frame, kernel vector, D candidate -- made per component and
  degenerating at the intersection): the same base point can
  carry lifts with different verdicts (toy: f0 = x on one branch,
  f1 = 1 on the other; origin verdicts 0 vs 1), and intersections
  must be reported separately.

So pairing reports will state, per component, the trichotomy
class and whether the pairing is a global function on X or only
defined per branch/lift; in the latter case, intersection
behaviour is reported as its own item.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; models
at A/B/P/D level (alpha/beta span, J, rank-1 terms not imposed),
no new exclusion, neither type excluded, r=21/r=22 open in
general. Next: ell_3/ell_4 pairings against pinned D under
alpha/beta span, per component, stating global-vs-branch status;
both-zero arrangement type and D stratum under J/rank-1;
branch-B triple; (1,1,1) one-sided translation.
