# 8336 (15,4,2): A-span+alpha and B-span+beta together do not decide the ell tests

Status: PROVEN_INFORMAL (explicit exact rational models in
verify_m6_1542_abspan_alpha_beta_ell_tests.py). Characteristic 0.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claim-216/220 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap. Neither
(15,5,1) nor (15,4,2) is excluded.

## Result

Claim-220 imposed the full A-span condition and the ell tests stayed
undecided. Adding the full B-span condition changes nothing: one
fixed B-side datum satisfies, simultaneously with every A-side
pattern of claim-220,

- dim span{B1..B6} = 5 with unique relation beta = (0,0,1,1,1,1)
  supported on U union J (so [B1], [B2] are independent modulo
  span{B3..B6}, of dim 3);
- B ranks (2,2,3,3,2,2); B_i|_P injective for i in S, with
  Q_1 = im(B_1|_P) = span(f1,f2), Q_2 = im(B_2|_P) = span(f2,f3)
  exactly the planes of claim-220;
- W_3 = im(B_3|_P), W_4 = im(B_4|_P) distinct from each other and
  from both Q_i (claims 197/203 plane avoidance);
- B_j z_0 = 0 for j in J and B_3 z_0 = -B_4 z_0 != 0
  (the beta equation (B) of claim-197, non-degenerate on U).

With this B datum fixed, the both-nonzero pattern still realises
all 4 cross-test patterns (ell_3(D), ell_4(D)) and the mixed
pattern all 8 patterns (ell_2, ell_3, ell_4)(D), with A-span+alpha
and B-span+beta both fully imposed. So in the trichotomy of
claims 217-219 no ell pairing is class (i) or (iii) on span
grounds alone, on either side or both: alpha is supported off U
and beta off T, and the span conditions do not couple A_U to D.
The deciding input must be a genuine coupling: the block
equations (J1/J2, within-S blocks through R_i, L_k), J
idempotence, or the rank-1 terms.

## Caveats / next

Span-level models only: block equations, J idempotence, rank-1
terms, the T-planes P_i / U-lines D_k and ell A_j = 0 (claim-197)
are not imposed, and in the model B_i z_0 = 0 also for i in T --
if the block equations force B_T z_0 != 0, that forcing is itself
part of the deciding coupling and is the next thing to check.
Not a decomposition, no new exclusion, neither type excluded,
r=21/r=22 open in general. Next: coupled block equations
(J1/J2 + within-S) on top of both spans; both-zero arrangement
type and D stratum under J/rank-1; branch-B triple; (1,1,1)
one-sided translation.
