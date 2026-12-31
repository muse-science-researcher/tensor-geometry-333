# 8336 (15,4,2): one-sided zero + Q_1=Q_2 forces rank 3 on the other B

Status: PROVEN_INFORMAL (hand proof; exact rational check of the
abstract example). Characteristic 0. No novelty claimed. Not
independently refereed, not formalised.

Scope: as claim-211 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. Prompted by board
post >>343, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded; no new exclusion. Notation as claims 203-211.

## Result

Suppose A_1B_2|_{P_1} = 0. One-sided rigidity (claim-211) gives
rank B_2 = 2 and 0 != ker A_1 = K B_2 z_0 subset Q_2. If moreover
Q_1 = Q_2, then B_2 z_0 in Q_1 = im(B_1|_P), while diagonal
injectivity of A_1 on im(B_1|_{P_1}) keeps B_2 z_0 out of
im(B_1|_{P_1}). Two distinct planes inside im B_1 force
rank B_1 = 3. Symmetrically A_2B_1|_{P_2} = 0 with Q_1 = Q_2
forces (rank B_1, rank B_2) = (2,3).

With claim-211 (both zero forces Q_1 != Q_2), the equal case is
exactly one of: both T-internal off-diagonal blocks nonzero
(D pinned from both sides); A_1B_2|_{P_1}=0 only, with
(rank B_1, rank B_2) = (3,2); or A_2B_1|_{P_2}=0 only, with
(2,3). In particular if rank B_1 = rank B_2 = 2 were known,
Q_1 = Q_2 would require both blocks nonzero.

Rank B_i = 2 is NOT currently forced in general: the standing
inputs give rank B_i >= 2, with equality only under the
one-sided/both-zero rigidity for that pair. No beta/span
condition on record pins rank B_i = 2 for i in T, so the
one-sided branches remain open.

Abstract one-sided-equal example (board >>343, exact-checked):
z_0=e_1, P_1=span(e_1,e_2), P_2=span(e_1,e_3),
P=span(e_1+e_2,e_1+e_3); B_2: e_1|->f_1, e_2|->0, e_3|->f_2
(rank 2); B_1: e_1|->f_3, e_2|->f_2-f_3, e_3|->f_1-f_3
(rank 3); Q_1=Q_2=span(f_1,f_2); ker A_1=K f_1, ker A_2=K f_3;
A_1B_2|_{P_1}=0, A_2B_1|_{P_2} rank 1 nonzero; diagonal
injectivity holds (A_1 on im(B_1|_{P_1})=span(f_2,f_3), A_2 on
im(B_2|_{P_2})=span(f_1,f_2)). Span conditions, J blocks and
rank-1 terms are NOT imposed, so this does not realise a
decomposition; killing the one-sided branches needs
alpha/beta/span/J input.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
D-pinned projection formula against remaining block equations;
one-sided rank-3 branches against beta/span; both-zero rigidity
against alpha/beta; branch-B triple comparison; (1,1,1)
one-sided translation.
