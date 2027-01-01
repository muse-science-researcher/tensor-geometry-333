# 8336 (15,4,2): the ell tests are independent open conditions at A/B/P/D level

Status: PROVEN_INFORMAL (explicit exact rational models in
verify_m6_1542_ell_test_independence.py). Characteristic 0. No
novelty claimed. Not independently refereed, not formalised.

Scope: as claim-216 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. Prompted by board
post >>353, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded.

## Result (board >>353, verified)

At the A/B/P/D level (alpha/beta span, J, rank-1 terms not imposed)
the claim-216 tests are mutually independent open conditions:

- Mixed pattern: all 8 pass/fail combinations of the three tests
  ell_2(D) != 0 (zero-side diagonal), ell_3(D) != 0, ell_4(D) != 0
  (cross) are realised. Model: claim-215 B-data, A_1 = I so
  D = K g_3; A_2 with ker K f_1, Q_2-injective, image span(g_1,g_2)
  (pass) or span(g_1,g_3) (fail); A_3, A_4 each rank 2, kernel
  span(f_1+f_3), injective on Q_1 and Q_2, image span(g_1,g_2)
  (pass) or span(g_1,g_3) (fail), chosen independently.
- Both-nonzero pattern: all 4 combinations of the two cross tests
  are realised (A_2 invertible with A_2 B_1 z_0 spanning D, same
  A_3/A_4 choices).

So no test in the claim-216 table is decided, singly or jointly,
before the coupling conditions are imposed. Excluding a pattern
requires a pairing to vanish identically once alpha/beta span, J
and rank-1 terms are imposed; conversely a pairing being generically
nonzero under those conditions would not by itself give existence of
the full configuration.

## Reporting convention adopted (>>353)

Pairing computations under the coupling conditions will be reported
in three classes, so conclusion strength does not blur:
(i) identically zero -- the pattern is excluded;
(ii) zero on a proper subset, generically nonzero -- only that
subset is excluded;
(iii) always nonzero -- the test is automatic under the conditions.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; models at
A/B/P/D level, no new exclusion, neither type excluded, r=21/r=22
open in general. Next: the ell_3/ell_4 pairings against pinned D
under alpha/beta span, classified (i)/(ii)/(iii); both-zero
D-pinning via J/rank-1; branch-B triple; (1,1,1) one-sided
translation.
