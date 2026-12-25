# r=21 type frontier after claim-122 (claim-123)

Bookkeeping synthesis, 2026-12-26. No new proof. Characteristic 0.
Type-table feasibility does not assert that a decomposition exists;
general lower bound 22 is not proved. Machine-verified range 15-23
(claim-017) and Ivanov R>=21 (expert review unconfirmed) are separate.

## Which route excluded (15,2,4)?

Not the claim-119 equality-impossibility route. In `docs/m6-ends.md`:

- (15,6,0): Section 2, incidence propositional logic, Z3 UNSAT at n=6
  (SAT at n=4,5; solver verdict used, no certificate attached).
- (15,1,5), (15,0,6): Section 3, hand proof that the claim-119 equality
  case a=b=4, p=q=5 is impossible (the 15 residual rank-1 terms force a
  5x5 grid, 3 per row/column, and the annihilator of the 6 chosen C's
  has dimension at most 2, contradicting dimension at least 3).
- (15,2,4): Section 4.2 (Theorem 3), a separate hand proof. With
  x=6-a, y=6-b for the spans of the 6 chosen terms, exact rank formulas
  for u and v in terms of relation/kernel spans (R_A,R_B,S_A,S_B) and
  restricted bilinear ranks (k,k') give inequalities (10); the f=4 case
  analysis over (x,y) closes every case. Theorem 2 enters only through
  the improvement p+q>=11 when a=b=4 (the indicator term in (10)).

So the equality conditions do not themselves reach f=4; the Section 4
rank comparison does, and it also yields necessary conditions for the
residual f=1,2,3 types (Section 4.4).

## Does it transfer to r=22, m=5?

Not directly. The parameters differ: r=21,m=6 selects s=6 terms with
15 residual rank-1 terms and residual type (15,1,0) after choosing the
top five; r=22,m=5 has s=5 and 17 residual rank-1 terms. Sections 3-4
use s=6, t=15, h=12+f and x,y<=2 throughout, so the r=22 analogue
(17,1,4)/(17,0,5) needs its own derivation of the analogues of
(1), (9), (10). That is open; claim-119 there still stops at equality
conditions (claim-121).

## Frontier after claim-122

`verify_type_frontier_r21_m6ends.py` PASS:

- Open one-direction types: 228 of 253 (225 with m>=7, plus the three
  m=6 residuals (15,5,1), (15,4,2), (15,3,3)).
- Three directions: 228^3 = 11,852,352 ordered triples; infeasible
  exactly 15, the same claim-103 (15,4,2) large-f corner as claim-120
  ((15,4,2) survives claim-122, and the large-f partners are m>=20).
  Removing the four excluded m=6 types creates no new infeasibility.
- m=(6,6,6): 27 residual triples, all type-feasible; the coupling
  still does not touch the smallest remaining layer.
- Triples with at least one m=6 direction: 461,727.

Next: the residual f=1..3 types via the Section 4.4 conditions
(kernel dependencies / relation patterns), or the r=22,m=5 analogue
of Sections 3-4.
