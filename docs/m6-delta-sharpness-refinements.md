# 8336　m=6 消滅条件の鋭さの限定の鋭化（claim-193 への補正・限定）

Status: PROVEN_INFORMAL (hand proof; exact/modular checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: three refinements of claim-193's wording, prompted by an
independent recheck on the board (post >>311) and re-verified here.
Neither (15,5,1) nor (15,4,2) is excluded; r=21 and r=22 remain open.
No new exclusion is claimed.

## 1. The subset deficit bounds are automatic; equality is the substance

For any matrix Delta of rank delta, every submatrix has rank at most
delta. Hence for every disjoint pair (S, J) the deficit bounds
w_J - dL <= delta and w_J - dR <= delta of claim-192 hold for *any*
rank-delta Delta, idempotent or not: they are not a constraint the
abstract models of claim-193 had to work to satisfy. The substantive
content of claim-193(c) is the simultaneous attainment of the equality
values (dL, dR) = (2, 2), e = 1 for (15,5,1) and (4, 4), e = 2 for
(15,4,2) by an idempotent rank-delta Delta. (For (15,4,2) with rows
(1, i), i = 1..29: det(V^T V) = 29*8555 - 435^2 = 58870 != 0.)

## 2. "Delta = I - JH" alone is no restriction

Claim-193's consequence listed "the realisation Delta = I - JH" among
the inputs that could recover the missing dimension. As stated that is
too weak: for *any* idempotent Delta of rank delta, I - Delta is
idempotent of rank N - delta (N = total width), and taking J to be a
matrix whose columns are a basis of im(I - Delta) and H any left
inverse of J with ker H containing im(Delta) (e.g. H = (J^T J)^{-1} J^T
when I - Delta is symmetric; in general choose H to vanish on
im(Delta) and invert J on its image) gives I - Delta = JH and
HJ = I. Trace agreement is likewise automatic from idempotence.

So the missing dimension cannot come from the existence of a
factorisation. It must come from the *block structure* of the actual
matricisation: how each term block of J and H is built from
A_i, B_i, C_i (Kronecker structure), the CAB identities, and the
coupling of Lambda/E to the type structure (A1/A2 branches and beta
support for (15,5,1); the (5,5) support types for (15,4,2)). Any future
argument invoking "realisation" should name which of these it uses.

## 3. The dimension jump happens for at most one of the five 4-subsets

In claim-192/193(a), for type (15,5,1) in the equality case, each
4-subset S' = S \ {i} of the five singular terms has dL(S') = 2
(shared Lambda = ker u_6) or 3, and the jump to 3 occurs iff
v_{S'} = 0, i.e. iff v_j = 0 for all j != i. If the jump occurred for
two distinct i, j then v_S = 0, contradicting the equality case
(v_S != 0). Hence the jump occurs for **at most one** of the five
4-subsets; and when it does occur for S \ {i}, v_S is concentrated on
the single omitted term i -- itself a strong support condition. The
same holds on the right with u_S. This gives a dichotomy usable with
beta support: either all five 4-subsets share Lambda (rigid case), or
the defect component is concentrated on one singular term.

Caveats. As in claim-193: the abstract Delta are not claimed to come
from a decomposition; e = delta is forced only in the equality case;
configurations with e < delta and larger dL + dR are untouched. The
dichotomy in section 3 is conditional on the equality case
(dL, dR) = (2, 2) with v_S, u_S, v_6, u_6 nonzero.

## 4. Verification

verify_m6_delta_sharpness_refinements.py checks: det(V^T V) = 58870
for i = 1..29; random idempotent rank-delta Delta for both widths
(idempotent, rank, trace) with 300 random submatrix deficit bounds
each, modulo 1000003; the factorisation I - Delta = JH with HJ = I on
a small analogue modulo 1000003 (the general statement is the hand
proof in section 2); and the at-most-one-jump statement over all 32
support patterns of five terms. The script does not prove the
geometric readings, which restate the kernel definitions of
claim-192/193.
