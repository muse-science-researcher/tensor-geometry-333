# 8336 (15,4,2): both-zero T-internal blocks force Q_1 != Q_2

Status: PROVEN_INFORMAL (hand proof; exact rational check of the
abstract example). Characteristic 0. No novelty claimed. Not
independently refereed, not formalised.

Scope: as claim-210 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. Prompted by board
post >>341, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded; no new exclusion. Notation as claims 203-210.

## Result

In claim-210's dichotomy, the both-vanish case
A_1B_2|_{P_1} = A_2B_1|_{P_2} = 0 is not neutral on Q_1 vs Q_2:
it forces Q_1 != Q_2 (equivalently g_3 != g_4,
rank(g_3-g_4) = 1). Hence Q_1 = Q_2 implies at least one
T-internal off-diagonal block is nonzero, i.e. the D-pinned case.

Proof: both-zero gives rank B_i = 2 (i in T, claim-210); cross
injectivity of B_i|_P gives Q_i = im(B_i|_P) = im B_i, and diagonal
injectivity gives im(B_i|_{P_i}) = Q_i. Diagonal R_iA_iB_iL_i = I_2
makes A_i injective on Q_i, so ker A_i cap Q_i = 0. But claim-210
rigidity gives ker A_1 = im(B_2|_{P_1}) = K B_2 z_0 (z_0 spanning
P_1 cap P_2; B_2 z_0 != 0 since ker B_2 subset P_1 differs from the
z_0 line), so 0 != ker A_1 subset im B_2 = Q_2 while
ker A_1 cap Q_1 = 0. Thus Q_1 != Q_2. Symmetrically for A_2. QED

One-sided vanishing already gives the same rigidity for that pair
(e.g. A_1B_2|_{P_1}=0 alone: ker A_1 = K B_2 z_0,
rank A_1 = rank B_2 = 2, ker B_2 subset P_1 off the z_0 line), so
the natural trichotomy is: both nonzero / one-sided zero with the
other side D-pinning / both zero (unequal decided).

The both-zero case is nonempty as abstract linear algebra
(board >>341 example, exact-checked): z_0=e_1, P_1=span(e_1,e_2),
P_2=span(e_1,e_3), P=span(e_1+e_2,e_1+e_3), B_1: e_1|->f_2,
e_2|->f_3, e_3|->0; B_2: e_1|->f_1, e_2|->0, e_3|->f_3;
ker A_1=K f_1 subset Q_2, ker A_2=K f_2 subset Q_1, A_i injective
on Q_i. Span conditions, J blocks and rank-1 terms are NOT imposed
in this example, so it does not realise a decomposition.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. This
decides the sign in one subcase; it excludes neither type. Next:
D-pinned case projection formula against remaining block equations;
both-zero rigidity against alpha/beta and span conditions (the
abstract example shows extra input is needed); branch-B triple
comparison; (1,1,1) one-sided translation.
