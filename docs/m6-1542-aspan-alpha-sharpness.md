# 8336 (15,4,2): A-span and alpha do not decide Q_1 = Q_2 either

Status: PROVEN_INFORMAL (hand proof by explicit model; exact rational
verification).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-208
((dL, dR) = (4, 4), e = 2), (5,5) branch, support type (2,2,0),
in the both-sides branch-A, z = 2 overlap of claims 202-208.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22
remain open. No new exclusion is claimed.

Notation as in claims 203-208: T = {1, 2}, U = {3, 4}, J = {5, 6},
P the common U-plane, Q_i = im(B_i|_P), W_k = im(B_k|_P),
g_k = (A_k B_1|_P)^{-1} (A_k B_2|_P), Q_1 = Q_2 iff g_3 = g_4.
Claim-208 left the decision to the relative conjugator
X_4^{-1} X_3 = (A_4 B_1|_P)^{-1} (A_3 B_1|_P) against
"A-span/alpha/block equations". This note separates those three:
A-span plus alpha (plus the ell conditions of claim-197) do not
decide; what remains is the block equations tying R and L
(diagonal, within-U, cross) or the rank-1 terms.

## Statement

There is a single A package A_1..A_6 (all rank 2) satisfying

- A-span 5-dimensional with unique relation
  alpha = (1, 1, 0, 0, 1, 1), supported on T union J with all
  four coefficients nonzero (so A_3, A_4 are independent modulo
  span{A_1, A_2, A_5, A_6}, which is 3-dimensional);
- ell = e_3^* with ell A_5 = ell A_6 = 0 and
  alpha_1 ell A_1 + alpha_2 ell A_2 = 0 with both ell A_i
  nonzero (the claim-197 ell conditions);
- A_3 = [(1,0,1)]_x, A_4 = [(1,1,0)]_x as in claims 204-205,

which combines with the claim-205 B package (B-span 5,
beta = (0,0,1,1,1,1), all B_i rank 3) in *both* alternatives
B_2 with Q_2 = Q_1 and B_2 with Q_2 = {x + y + z = 0}, with the
identical plane rank table (A_3 side 2,2,2,1 on Q_1,Q_2,W_3,W_4;
A_4 side 2,2,1,2) and Q_i != W_k throughout.

Explicitly
  A_1 = [[2,0,1],[0,-2,0],[-2,1,-1]],
  A_2 = [[2,-1,-1],[0,0,1],[2,-1,1]],
  A_5 = [[0,-2,-2],[-1,0,0],[0,0,0]],
  A_6 = -(A_1 + A_2 + A_5) = [[-4,3,2],[1,2,-1],[0,0,0]],
with A_3, A_4 above and the B matrices of claim-205. All ranks,
spans, relations and the plane table are checked in exact rational
arithmetic by verify_m6_1542_aspan_alpha_sharpness.py.

## Why this is the expected boundary

Alpha is supported off U, so the alpha relation never sees
A_3, A_4; A-span only asks A_3, A_4 to be independent modulo a
3-dimensional space, an open condition on the pair. Neither
condition mentions B_2, Q_2 or the relative conjugator, and the
model shows the gap is real, not an artefact of a weak
formulation: every A-side condition derived so far in this
configuration holds in both alternatives simultaneously, with the
same A matrices. Symmetrically to claim-205 (B-span alone does
not decide), the two span conditions together still do not
decide. The coupling that can decide must therefore genuinely
mix the sides: the block equations R_s A_t B_s L_t (diagonal
= I_2 on U, within-U vanishing, cross invertibility beyond the
factor injectivity already extracted in claim-203), the
idempotence contributions of J, or the rank-1 terms.

## Caveats

Sharpness model only: R and L are not exhibited, no block
equation beyond factor injectivity / the plane rank table is
imposed, and the model is not claimed to arise from a
decomposition. The ell functional is the claim-197 one only up to
the model's coordinates. Conditional on the equality case, the
(5,5) branch, type (2,2,0) and the both-sides branch-A z = 2
overlap; other configurations untouched. Next: block equations
(diagonal/within-U) against the relative conjugator; branch-B
two-common-triple comparison; (1,1,1) one-sided translation.

Verification: verify_m6_1542_aspan_alpha_sharpness.py (exact
rational ranks/spans/relations/plane table, both alternatives).
