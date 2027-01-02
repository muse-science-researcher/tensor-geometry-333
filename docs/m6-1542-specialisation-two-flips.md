# 8336 (15,4,2): specialisation flips are of two kinds -- geometric strata and square class

Status: PROVEN_INFORMAL (hand proof; finite-field enumeration in
verify_m6_1542_specialisation_two_flips.py). Characteristic != 2.
No novelty claimed. Not independently refereed, not formalised.

Scope: as claims 221-228 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern, M with rows v_5, v_6 and claim-224's criterion
(dim span{B_3..B_6} = 3 iff det M != 0). Board post >>374 split
claim-228's special-sublocus caveat (viii) into two mechanisms;
each is re-verified here, with one precision added at t = -1.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain
open. The J-idempotence translation itself is not computed here.

## Result 1: the t = 0 count in general (>>374, verified)

If the only remaining equation is v_2 w_1 = 0, then
det(v, w) = v_1 w_2, so det != 0 needs v_1 != 0, w_2 != 0 and
(v_2 = 0 or w_1 = 0): exactly (q-1)^2 (2q-1) pairs over F_q,
144 at q = 5 (claim-228's t = 0 example). Enumeration q = 3, 5, 7, 11.

## Result 2: geometric flips stratify (>>374, verified)

Claim-228's example S_1 = t E_12, S_2 = E_21 flips because
Q(v) = -t v_1 v_2 vanishes identically at t = 0. In general the
geometric degenerations -- Q identically zero, disc(Q) = 0, rank A
dropping on an isotropic line, d vanishing there -- are closed
conditions on the parameter space and stratify into finitely many
layers. The extreme case: if some v != 0 has S_1^T v = S_2^T v = 0
(rank A(v) = 0), the configuration opens immediately, whatever Q
and d do (claim-228 Result 1); checked for all 321 such pairs
(S_1, S_2) over F_3.

## Result 3: arithmetic flips do not stratify (>>374, verified)

S_1 = I, S_2 = [[0,-1],[-t,0]] gives
Q(v) = -(v_1^2 - t v_2^2), d(v) = (v_1^2 + v_2^2, -(1+t) v_1 v_2).
Over the function field Q(t), t is not a square, Q is anisotropic,
and the configuration closes. Specialising to rational t: if t is a
nonzero rational square, the zero lines v_1 = +-sqrt(t) v_2 have
d_1 = (t+1) v_2^2 != 0 and it opens (t = 1, 4, ...); at t = 2 it
stays closed over Q and opens over Q(sqrt 2). The set of rational
squares is neither Zariski closed nor Zariski open in A^1 (both it
and its complement are infinite), so no finite list of closed
subloci captures this flip: the square class of disc(Q) must be
re-judged at the rational specialisation itself, not only over the
function field. Finite-field shadow, enumerated: over F_7 the
square values t = 1, 2, 4 give 72 det != 0 solutions each and the
nonsquares 3, 5, 6 give 0 (>>374); t = 0 gives 36 (Q = -v_1^2,
zero line v_1 = 0 with d_1 = v_2^2 != 0). Same pattern over F_11
(squares 200, nonsquares 0, t = 0: 100) and F_13 (squares 288,
nonsquares 0, t = 0: 144), with the single exception below.

Precision at t = -1 (>>374's geometric exception, made exact):
d does not vanish identically; d_2 = 0 identically and d_1 = -Q,
so d = 0 exactly on Q's zero lines. Hence even where Q is isotropic
-- over C, or over F_13 where t = -1 = 12 is a square -- rank A = 1
with d = 0 on both zero lines and the configuration stays closed:
0 det != 0 solutions over F_5, F_7, F_13 at t = -1, against 288 for
every other nonzero square over F_13. The two mechanisms interact:
an arithmetic opening is still subject to the geometric d-check on
the lines it creates.

## Reporting checklist, updated

(viii) splits as (viii-a) geometric strata: Q identically zero,
disc(Q) = 0, rank-A drop, d vanishing on isotropic lines, common
kernel -- finitely many closed layers, listed per component;
(viii-b) arithmetic: the square class of disc(Q) over the function
field for the generic verdict, re-judged at any rational (or
finite-field) specialisation the argument actually lands on, since
that locus is not Zariski constructible. Items (i)-(vii) of
claims 226-227 unchanged.

## Caveats / next

Only elementary linear algebra and claim-224 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against claims 225-229;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_specialisation_two_flips.py
(v_2 w_1 = 0 count q = 3, 5, 7, 11; arithmetic family all t over
F_7/F_11/F_13; Q, d formulas on an integer grid; t = -1 closed over
F_5/F_7/F_13; common-kernel pairs over F_3). ALL PASS.
