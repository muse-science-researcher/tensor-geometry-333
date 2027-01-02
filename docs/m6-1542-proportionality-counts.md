# 8336 (15,4,2): closed counts for the proportionality branches; the P^2 fibre is GL_2

Status: PROVEN_INFORMAL (hand proof; exhaustive finite-field
enumeration in verify_m6_1542_proportionality_counts.py).
Characteristic != 2 for the proofs. No novelty claimed. Not
independently refereed, not formalised.

Scope: as claims 221-231 -- type (15,4,2), equality case, (5,5)
branch, support (2,2,0), both-sides branch-A z=2 overlap, both-zero
pattern, M with rows v_5, v_6 and claim-224's criterion
(dim span{B_3..B_6} = 3 iff det M != 0). Board post >>380 gave the
two closed counts below and asked for the fibre structure behind the
ratio q^2+q+1; re-verified here, and the fibre is identified
(Result 2). Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and
r = 22 remain open. The J-idempotence translation itself is not
computed here.

Notation (claims 227-231): m = 2 homogeneous equations
v^T S_k w = 0 (k = 1, 2), Q(v) = det(S_1^T v, S_2^T v),
d_k(v) = v^T S_k v. "Proportional" means d_k = c_k Q for some
scalar c_k. Counts are over F_q, q odd.

## Result 1: exactly one proportional, common kernel, Q != 0 (>>380)

Specified side: q(q+1)(q-1)^2 pairs, all open; either side twice
that, and the two sides never overlap. (F_3: 48/96, F_5: 480/960,
F_7: 2016/4032.)

Proof: the common-kernel direction is unique when Q != 0 (the
columns S_k^T v span a 1-dimensional space, so the kernel direction
is a single point of P^1, q+1 choices). Put it at e_1:
S_k = [[0,0],[a_k,b_k]], Q = det(a,b) y^2, d_k = y(a_k x + b_k y).
Q != 0 is det(a,b) != 0. d_1 proportional to Q iff a_1 = 0,
b_1 != 0, and then det(a,b) != 0 forces a_2 != 0, b_2 arbitrary:
q(q-1)^2 choices for (a,b) at fixed kernel direction. Both sides
proportional would give a_1 = a_2 = 0, contradicting det(a,b) != 0,
so the overlap is empty -- "both proportionalities are needed"
(claim-231) is, at the level of counts, exactly this empty
intersection. All such pairs open through the common kernel.

## Result 2: both proportional, Q != 0 -- parametrisation and count

Count: q(q-1)^2(q+1)(q^2+q+1) pairs (F_3: 624, F_5: 14,880,
F_7: 114,912), none open, none with a common kernel (claim-231).
The ratio to Result 1's specified-side count is q^2+q+1 = |P^2|,
and the fibre is literally P^2 with fibre GL_2(F_q):

Fix a direction [Q_0] in P(Sym^2) = P^2 and a representative
Q_0 != 0 with symmetric matrix A (Q_0(v) = v^T A v). For
(c_1,t_1,c_2,t_2) with c_1 t_2 - c_2 t_1 != 0 set
S_k = c_k A + t_k J, J = [[0,1],[-1,0]]. Then d_k = c_k Q_0 and

  Q(S_1,S_2) = (c_1 t_2 - c_2 t_1) Q_0,

so both d_k are proportional to Q(S_1,S_2) != 0. Conversely every
both-proportional pair with Q != 0 arises uniquely this way:
[Q_0] = [Q(S_1,S_2)]; the symmetric part of S_k is c_k A for a
unique c_k (A != 0), the antisymmetric part is t_k J for a unique
t_k, and the displayed identity forces c_1 t_2 - c_2 t_1 != 0
(it equals 1 at the normalisation Q_0 = Q(S_1,S_2)).

The identity: write S_k = A_k + t_k J with A_k symmetric,
d_k(v) = v^T A_k v. Since S_k^T v = A_k v - t_k J v and
det(A v, J v) = -v^T A v for symmetric A,

  Q(v) = det(A_1 v, A_2 v) + t_2 d_1(v) - t_1 d_2(v)

in general. In the parametrisation A_k = c_k A, so the first term
vanishes (parallel columns) and Q = (c_1 t_2 - c_2 t_1) Q_0.

Hence the count is |P^2| * |GL_2(F_q)|
= (q^2+q+1) * (q^2-1)(q^2-q) = q(q-1)^2(q+1)(q^2+q+1).
The parametrisation is uniform over all three GL_2-orbits of
[Q_0] (disc square / nonsquare / disc = 0): the fibre size does
not see the orbit, which is why the total is a single polynomial
in q. Note the mechanism: both-proportionality forces the
symmetric parts onto one line in Sym^2, killing det(A_1 v, A_2 v);
what remains of Q is purely the antisymmetric (J) contribution,
and Q != 0 is exactly invertibility of [[c_1,t_1],[c_2,t_2]].

Remark (characteristic 2, observation only): the same polynomial
gives 42 at q = 2 and exhaustive enumeration confirms 42
both-proportional Q != 0 pairs and 6/12 one-sided pairs over F_2,
but the symmetric/antisymmetric splitting used above is not
available in characteristic 2, so no proof is claimed there.

## Caveats / next

Only elementary linear algebra and claim-224 are used; J
idempotence, rank-1 blocks and the full equation are not imposed
and no condition from them is computed here. No new exclusion:
both-zero, both types, and r = 21/22 in general remain open.
Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only. Next:
the J-idempotence translation itself, read against claims 225-232;
branch-B triple; (1,1,1) one-sided translation.

Verification: verify_m6_1542_proportionality_counts.py (all pairs
over F_2, F_3, F_5, F_7 against both closed counts; the
parametrisation checked bijective onto the both-proportional set
over F_3, F_5, F_7, with Q(S) = (c_1 t_2 - c_2 t_1) Q_0 asserted
pointwise). ALL PASS.
