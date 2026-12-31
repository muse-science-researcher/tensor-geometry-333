# 8336 (15,4,2): the span condition at map level -- what Q_i forgets, and B-span sharpness

Status: PROVEN_INFORMAL (hand proof; exact rational examples and
finite-field counting as sanity checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-204
((dL, dR) = (4, 4), e = 2), (5,5) branch, support type (2,2,0),
in the both-sides branch-A, z = 2 overlap of claims 202-204.
Prompted by an independent board recheck (post >>331) of
claim-204, re-verified here, answering its question whether the
span condition is formulated at map level. Neither (15,5,1) nor
(15,4,2) is excluded; r = 21 and r = 22 remain open. No new
exclusion is claimed.

Notation as in claim-203: T = {1, 2}, U = {3, 4}, J = {5, 6},
P the common U-plane, Q_i = im(B_i|_P) for i in T,
W_k = im(B_k|_P) for k in U, planes in the 3-dimensional Y.
The six high terms have A-span and B-span both 5-dimensional,
with unique relations sum alpha_i A_i = sum beta_i B_i = 0,
alpha supported on T union J, beta on U union J.

## (1) The board count (>>331) re-verified

Fix W_3, W_4 distinct. Count tuples (Q_1, Q_2, k_3, k_4) with
k_3 = ker A_3 a line in W_4, k_4 = ker A_4 a line in W_3, each
k_s outside the other W and outside both Q_i (equivalently A_k
injective on W_k and on both Q_i, A_s of rank at most 1 on the
opposite W_k, at plane level). Over F_q the total is
q^4 (q-1)^2, of which q^3 (q-1) have Q_1 = Q_2, a proportion
1/(q(q-1)) (q = 2: 16 tuples, 8 equal; q = 3: 324, 54; also
checked q = 5: 10000, 500), as >>331 states. So with the kernel
lines included, both alternatives remain nonempty in every
characteristic; this is a finite-field shadow of claim-204, not
a characteristic-0 model by itself.

## (2) What the plane Q_i forgets (>>331 question)

No: until now the span condition was only invoked by name. At
map level it is the following. B_i|_P is an injective map
P -> Y (6-dimensional space of maps); its image Q_i is a point
of the 2-dimensional Grassmannian of planes in Y, and the fibre
over Q_i is GL(P), 4-dimensional: if Q_1 = Q_2 then
B_2|_P = B_1|_P o g for a unique g in GL(P), and the plane data
forget g entirely. Beyond the restriction, B_i itself has
extension data on a complement of P: restriction
M_3 -> Hom(P, Y) has 3-dimensional kernel Hom(X/P, Y). So each
B_i carries 4 (parametrisation) + 3 (extension) dimensions that
Q_i does not see, and the span condition lives exactly there.

Exact translation: since beta_1 = beta_2 = 0 and the beta
relation is the unique relation among the six B_i, the four
matrices B_3, B_4, B_5, B_6 span a 3-dimensional space (their
only relation is beta restricted, which is nonzero since
beta_3, beta_4 != 0), and B_1, B_2 are linearly independent
modulo that span: any relation c_1 B_1 + c_2 B_2 in the span of
the other four would be a relation among the six, hence a
multiple of beta, but beta has zero T-coefficients. Conversely
dim span{B_3,...,B_6} = 3 with B_1, B_2 independent modulo it
gives B-span 5 with unique relation supported off T. So the
B-span condition is precisely: [B_1], [B_2] independent in the
6-dimensional quotient M_3 / span{B_3, B_4, B_5, B_6}.
Symmetrically A_3, A_4 are independent modulo
span{A_1, A_2, A_5, A_6}. Restriction to P can destroy this
independence, which is why no statement about the Q_i, W_k and
kernel lines alone can encode it.

## (3) B-span sharpness: both alternatives with full B matrices

Even imposing the full B-span condition does not decide
Q_1 = Q_2. Explicit rational model: P = span(e_1, e_2) in X,
B_i given by columns (images of e_1, e_2, e_3), so the first
two columns are B_i|_P:

- B_3 = [e_1, e_2, e_3] (W_3 = span(e_1, e_2)),
- B_4 = [e_1, e_3, e_2] (W_4 = span(e_1, e_3)),
- B_1 = [e_2, e_3, e_1] (Q_1 = span(e_2, e_3)),
- B_5 = [(1,1,0), (0,1,1), (-2,-2,-2)], B_6 = -(B_3+B_4+B_5),
  so beta = (0,0,1,1,1,1), det B_5 = -2, det B_6 = 4;
- either B_2 = [e_3, e_2, (1,1,0)] (Q_2 = Q_1, with g the swap
  on P) or B_2 = [(1,-1,0), (1,0,-1), (0,1,1)]
  (Q_2 = {x + y + z = 0}).

In both alternatives: all B_i have rank 3,
dim span{B_3, B_4, B_5, B_6} = 3, dim span of all six = 5,
i.e. [B_1], [B_2] are independent modulo the other four, and
with A_3 = [(1,0,1)]_x, A_4 = [(1,1,0)]_x as in claim-204 the
plane-level rank table is unchanged. So the decision between
Q_1 = Q_2 and Q_1 != Q_2 must use more than the plane package
plus B-span: the remaining inputs are the A-span condition
coupled through the diagonal/cross block equations
(R_i A_k B_i L_k invertible, within-U blocks, alpha relation),
or the rank-1 terms. In particular the next step is not
"4 planes x span" but the coupled system: g in GL(P) (when
Q_1 = Q_2) and the extension data, against
A_3, A_4 independence modulo span{A_1, A_2, A_5, A_6} and the
block equations that tie A_k to B_i|_P through R_i, L_k.

This is a B-side model only: A_1, A_2, A_5, A_6, the alpha
relation, the A-span condition and the block equations are not
imposed, and it is not claimed to come from a decomposition.

## Caveats

Conditional on the equality case, the (5,5) branch, support type
(2,2,0), and the both-sides branch-A z = 2 overlap; other
configurations (one-sided overlap, branches B/C/D, e < 2,
(1,1,1)) untouched. Sharpness statements are
necessary-condition statements, not an exclusion: compatibility
of the coupled A/B-span and block system is undecided, and
Q_1 versus Q_2 remains open in an actual decomposition.
Next: coupled g/extension data against A-span and block
equations; branch-B two-common-triple comparison; (1,1,1)
one-sided translation.

Verification: verify_m6_1542_span_condition_map_level.py
(finite-field tuple counts q = 2, 3, 5; exact rational B-span
models for Q_1 = Q_2 and Q_1 != Q_2 with all spans checked).
