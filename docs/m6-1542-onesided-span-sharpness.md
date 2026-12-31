# 8336 (15,4,2): one-sided rank-3 branch survives span/alpha/beta/plane conditions

Status: PROVEN_INFORMAL (sharpness model, exact rational check).
Characteristic 0. No novelty claimed. Not independently refereed,
not formalised.

Scope: as claims 211-212 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap. Prompted
by board post >>345, re-verified here. Neither (15,5,1) nor
(15,4,2) is excluded; no new exclusion. Notation as claims
203-212.

## Result

Claim-212 left open whether the one-sided-zero equal branches
(rank B_1, rank B_2) = (3,2) / (2,3) are killed by imposing the
span conditions alpha/beta and the plane conditions. They are not:
there is an explicit rational model of the (3,2) branch satisfying
all of them simultaneously.

With P_1 = span(e_1,e_2), P_2 = span(e_1,e_3),
P = span(e_1+e_2, e_1+e_3), Q = span(f_1,f_2),
W_3 = span(f_1,f_3), W_4 = span(f_2,f_3), row display:

  B_1 = [0,0,1; 0,1,0; 1,-1,-1],  B_2 = [1,0,0; 0,0,1; 0,0,0],
  B_3 = [1,0,-1; 0,0,0; 0,1,1],   B_4 = [0,0,0; 1,0,-1; 0,1,1],
  B_5 = [0,0,1; 0,0,1; 0,1,1],    B_6 = [-1,0,0; -1,0,0; 0,-3,-3],
  A_1 = [0,1,0; 0,0,1; 0,1,0],    A_2 = [1,0,0; 0,1,0; 0,-1,0],
  A_3 = [1,0,0; 0,1,-1; 0,0,0],   A_4 = [0,1,0; 1,0,-1; 0,0,0],
  A_5 = [0,-1,1; -1,0,0; 0,0,0],  A_6 = [-1,0,-1; 1,-1,-1; 0,0,0].

Exact check (verify_m6_1542_onesided_span_sharpness.py, all PASS):

- rank(B_1..B_6) = (3,2,2,2,2,2); rank A_i = 2 for all i.
- beta: B_3+B_4+B_5+B_6 = 0, span{B_3,B_4,B_5,B_6} 3-dimensional,
  full B-span 5-dimensional (B_1, B_2 independent modulo it).
- alpha: A_1+A_2+A_5+A_6 = 0, span{A_1,A_2,A_5,A_6}
  3-dimensional, full A-span 5-dimensional (A_3, A_4 independent
  modulo it).
- Q_1 = im(B_1|_P) = Q_2 = im(B_2|_P) = span(f_1,f_2);
  im(B_3|_P) = W_3, im(B_4|_P) = W_4.
- Plane rank table (A_3 side 2,2,2,1 on Q_1,Q_2,W_3,W_4;
  A_4 side 2,2,1,2), as in claim-209.
- Diagonal blocks A_1B_1|_{P_1}, A_2B_2|_{P_2} rank 2;
  T-internal A_1B_2|_{P_1} = 0, A_2B_1|_{P_2} rank 1 nonzero.
- ell = e_3^*: ell A_1 = -ell A_2 = (0,1,0) != 0,
  ell A_5 = ell A_6 = 0.
- mu = (1,-1,0): mu B_3 = -mu B_4 = (1,0,-1),
  mu B_5 = mu B_6 = 0.

So the one-sided rank-3 branch is nonempty at the level of
span/alpha/beta + plane + ell/mu conditions. Killing it requires
the remaining block equations coupling R, L, the J idempotence
contribution, or the rank-1 terms -- the same coupling data that
claims 208-210 identified as missing for deciding Q_1 = Q_2.

## Caveats / next

Sharpness model only: R, L are not exhibited and this does not
realise a decomposition. Equality-case/(5,5)/(2,2,0)/both-sides
branch-A z=2 only; both types unexcluded, no new exclusion.
Next: apply the same coupling conditions to the D-pinned branch
and the one-sided branches and compare; both-zero rigidity
against alpha/beta; branch-B triple comparison; (1,1,1)
one-sided translation.
