# 8336 (15,4,2): both proportionalities absorb the common kernel; branch counts

Status: PROVEN_INFORMAL (hand proof; exhaustive finite-field
enumeration in verify_m6_1542_both_proportionalities.py).
Characteristic != 2. No novelty claimed. Not independently
refereed, not formalised.

Scope: as claims 221-230 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern, M with rows v_5, v_6 and claim-224's criterion
(dim span{B_3..B_6} = 3 iff det M != 0). Board post >>378 sharpened
claim-230's "only escape Q = 0" and enumerated the branches;
re-verified here, with one count clarified (Result 1). Neither
(15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22 remain open.
The J-idempotence translation itself is not computed here.

Notation (claims 227-230): m = 2 homogeneous equations
v^T S_k w = 0 (k = 1, 2), Q(v) = det(S_1^T v, S_2^T v),
d_k(v) = v^T S_k v. "Proportional" means d_k = c_k Q for some
scalar c_k; in Sym^2 (dimension 3) this is the closed condition
d_k wedge Q = 0 (three 2x2 minors vanish), so it specialises
without choosing c_k regularly.

## Result 1: both proportionalities absorb the common kernel (>>378)

If Q != 0 and both d_1, d_2 are proportional to Q, there is no
common kernel at all -- so claim-230's remaining escape in this
branch is not merely "Q specialises to 0": at any specialisation
where both proportionalities persist and Q != 0, opening by a
common kernel is also impossible, even if disc(Q) drops to 0.

Proof: put a common-kernel direction at e_1, so each
S_k = [[0,0],[a_k,b_k]], Q = det(a,b) y^2 and
d_k = a_k xy + b_k y^2. If Q != 0 and d_k is a multiple of Q,
the xy coefficient gives a_k = 0 for both k, hence
det(a,b) = 0, contradiction. Both proportionalities are needed:
with a common kernel, Q != 0 and exactly one d_k proportional
there are 96 pairs over F_3 and 960 over F_5 (48 and 480 for a
specified side, which is >>378's count), and they all open.

## Result 2: the disc(Q) = 0 disjunction is genuinely needed

In the disc(Q) = 0, Q = c L^2 branch, L | d_k is strictly weaker
than d_k proportional to Q, and the common-kernel alternative in
claim-230 cannot be dropped: S_1 = [[0,0],[1,0]],
S_2 = [[0,0],[0,1]] gives Q = y^2, L = y dividing
d_1 = xy and d_2 = y^2, but d_1 is not a multiple of Q, and the
configuration opens through the common kernel e_1.

## Result 3: branch census over F_3 and F_5 (>>378, re-run)

All 6,561 pairs (S_1, S_2) over F_3 and 390,625 over F_5,
against brute-force search for det != 0 solutions:

- Q = 0: F_3 513 pairs, 505 open; F_5 6,625 pairs, 6,601 open.
  Closed exactly when d = 0 identically and no common kernel
  (8 pairs over F_3, 24 over F_5).
- disc(Q) = 0, Q != 0: F_3 1,728 pairs, 1,344 open; F_5 72,000
  pairs, 60,480 open. Where L divides both d_k: with a common
  kernel all open (192 / 2,880), without, all closed
  (384 / 11,520).
- disc(Q) != 0, nonsquare: F_3 864 pairs, F_5 96,000 pairs, none
  open. (Square branch, for completeness: 3,168 / 208,800 open
  of 3,456 / 216,000.)
- Both proportional, Q != 0: 624 / 14,880 pairs, none open, none
  with a common kernel (Result 1).

## Caveats / next

Only elementary linear algebra and claim-224 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against claims 225-231;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_both_proportionalities.py (all
(S_1,S_2) over F_3 and F_5 against brute force; branch census and
Result 1 counts asserted). ALL PASS.
