# 8336 (15,4,2): unified defect data -- rank B = (2,2) in all zero patterns

Status: PROVEN_INFORMAL (hand proof; exact rational model for all four
zero patterns in verify_m6_1542_unified_defect.py). Characteristic 0.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claim-214 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. Prompted by board
post >>349, re-verified here. Neither (15,5,1) nor (15,4,2) is
excluded. Notation as claim-214: T={1,2}, P_1 cap P_2 = K z_0,
Q_i = im(B_i|_P), D = ker R_1 = ker R_2, im(A_i B_s|_{P_i}) subset D
(i != s in T), B_i|_{P_i} injective, R_i injective on the diagonal
plane im(A_i B_i|_{P_i}), rank A_i >= 2.

## Result (board >>349, verified)

In every zero pattern of the two T-internal blocks:

- rank B_1 = rank B_2 = 2, ker B_1 subset P_2 and ker B_2 subset P_1,
  both lines different from K z_0;
- P_2 = span(z_0, ker B_1), P_1 = span(z_0, ker B_2),
  B_1(P_2) = K B_1 z_0, B_2(P_1) = K B_2 z_0;
- Q_i = im B_i = im(B_i|_{P_i});
- rank A_i = 3 if A_i B_s|_{P_i} != 0 and rank A_i = 2 if it vanishes
  (s the other T index), so (rank A_1, rank A_2) in
  {(2,2),(2,3),(3,2),(3,3)} is exactly the zero pattern;
- B_2 z_0 in Q_2 \ Q_1 and B_1 z_0 in Q_1 \ Q_2; hence
  Q_1 cap Q_2 is a line different from both K B_1 z_0 and K B_2 z_0.

Proof: the nonzero side is claim-214 Result 1 (A_2 B_1|_{P_2} != 0
forces rank A_2 = 3, rank B_1 = 2, ker B_1 subset P_2 off K z_0, and
symmetrically). Zero side: A_1 B_2|_{P_1} = 0 puts im(B_2|_{P_1})
inside ker A_1; it contains B_2 z_0 != 0 and rank A_1 >= 2 makes
ker A_1 at most a line, so ker A_1 = K B_2 z_0, rank A_1 = 2, and
rank(B_2|_{P_1}) = 1. Rank B_2 = 3 would give rank(B_2|_{P_1}) = 2,
so rank B_2 = 2 and ker B_2 = ker(B_2|_{P_1}) subset P_1, off
K z_0 since B_2 z_0 != 0; symmetrically for the other side. Each
index i in T thus gets rank B_i = 2 from whichever side applies
(its own block nonzero, or the other block vanishing), and in the
both-nonzero and both-zero patterns both arguments apply. The rest
follows: P_i = span(z_0, ker B_s) since both lines lie in the plane
P_i and differ; B_s(P_i) = K B_s z_0 since ker B_s subset P_i;
Q_i = im B_i because B_i|_{P_i} is an injective plane map into the
rank-2 image (and B_i|_P is injective by the invertible cross
blocks, claim-202). Separation: if A_1 B_2|_{P_1} = 0 then
ker A_1 = K B_2 z_0 while A_1 is injective on Q_1, so B_2 z_0 not
in Q_1; if nonzero then D = K A_1 B_2 z_0 and B_2 z_0 in Q_1 would
put the nonzero A_1 B_2 z_0 in the diagonal plane, against
D cap diagonal = 0 (claim-214). Either way B_2 z_0 in Q_2 \ Q_1,
and symmetrically. Q_1 != Q_2 (claim-214) makes the intersection a
line, and the separation keeps it off both K B_i z_0. QED

Attribution (>>349's question): yes -- claim-211 alone is the
both-zero case; the one-sided equal branches die by the >>347
R-coupling (nonzero side forces rank B = 2 against the rank 3 the
equal case needed); both-nonzero separation is claim-214. Three
mechanisms, one fixed form. In particular "does rank B_i = 2
follow?" -- open in general through claim-212 -- is unconditionally
yes inside this configuration.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; the fixed
form is a necessary condition, not an exclusion: neither type is
excluded and r=21/r=22 stay open in general. The exact model in the
verify script realises all four patterns at the A/B/P/D level only
(no alpha/beta span, J, or rank-1 terms), so it shows the fixed form
is consistent, not that a decomposition exists. Next: the fixed form
(rank B = (2,2), kernel positions, B_i z_0 separation, rank A
four types; in the both-zero type D is not pinned by T-internal
images and remains a line avoiding the diagonal/cross planes)
against alpha/beta span conditions, J idempotence and the rank-1
terms; branch-B triple; (1,1,1) one-sided translation.
