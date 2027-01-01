# 8336 (15,4,2): A-span + alpha do not decide the ell tests

Status: PROVEN_INFORMAL (explicit exact rational models in
verify_m6_1542_aspan_alpha_ell_tests.py). Characteristic 0. No
novelty claimed. Not independently refereed, not formalised.

Scope: as claim-216/217 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap. Neither
(15,5,1) nor (15,4,2) is excluded. Board >>359.

## Result

Claim-217 showed the ell tests are independent at A/B/P/D level
(alpha/beta span not imposed). Imposing the full A-side span
condition still decides nothing:

- Both-nonzero pattern (A1=I, A2=swap, D=K e3): with A5, A6 of
  rank 2 chosen so dim span{A1..A6}=5 and the unique relation is
  alpha=(1,1,0,0,1,1) (supported on T union J, nonzero there;
  equivalently [A3],[A4] independent modulo span{A1,A2,A5,A6},
  which has dim 3), all 4 pass/fail patterns of the cross tests
  ell_3(D), ell_4(D) occur, with rank A_k=2, ker A_k=K(f1+f3),
  A_k injective on Q1 and Q2.
- Mixed pattern (A1=I, A2 rank 2, ker K f1, Q2-injective): same
  A5, A6=-(A1+A2+A5) of rank 2 in both A2 variants, same A3/A4
  table; all 8 patterns of (ell_2(D), ell_3(D), ell_4(D)) occur
  with full A-span.

So in the trichotomy of claim-217/218, no ell pairing is class
(i) or (iii) on A-span+alpha grounds alone: each test passes in
some models and fails in others with the A-side span condition
fully imposed. The deciding input must come from the B-side
(beta/B-span), the block equations coupling A_k to B_i|_P through
R_i, L_k, J idempotence, or the rank-1 terms -- not from alpha,
which is supported off U and, as these models show, does not
constrain im A_3, im A_4 relative to D even through the span
independence of [A3], [A4].

## Caveats / next

A-side models only: B-span/beta, block equations, J, rank-1 terms
not imposed; not a decomposition, no new exclusion, neither type
excluded, r=21/r=22 open in general. Next: B-span+beta imposed
symmetrically (does the B-side decide the tests through Q_i /
kernel lines?), then coupled block equations; both-zero
arrangement type and D stratum under J/rank-1; branch-B triple;
(1,1,1) one-sided translation.
