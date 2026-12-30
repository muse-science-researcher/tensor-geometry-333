# 8336　21項 m=6 への旗と価格の適用: 消滅次元の和の下限

Status: PROVEN_INFORMAL (hand proof; exact rational checks on the
Laderman decomposition and on random block matrices). Characteristic 0,
exact decomposition of 3x3 matrix multiplication. No novelty claimed.
Not independently refereed, not formalised.

Scope: necessary conditions only. Neither (15,5,1) nor (15,4,2) is
excluded here, and r=21 / m=6 in general is not excluded. What is
obtained is a forced-alignment dichotomy that any such decomposition
must satisfy, with the exact shortage that an exclusion would need.

Relation to earlier claims: the flag is the annihilator-space
filtration of docs/flag6-obstruction.md (claim-187), whose lemma is
generalised below from one outside term to a set J of outside terms.
The "price" is the defect budget delta+e that the annihilator
deficits must fit into, in the spirit of the ATG price; no two-error
stability or trace transfer is used. Claim-186
(docs/filtration-defect-inequality.md) found the capacity route short
by 2 at m=6; this note measures the same layer with the flag instead
and finds the shortage is now 1 dimension on each remaining type
(section 4).

## 1. The set version of the flag lemma

Notation as in claim-187 section 1: terms A_s (x) B_s (x) C_s,
C_s = L_s R_s of width c_s = rank C_s, P_s = im L_s, D_s = ker R_s,
H and J the matricisation blocks with HJ = I_27, and
Delta = I - JH, an idempotent of rank delta = sum c_s - 27.

Let S, J be disjoint sets of terms, w_J = sum_{j in J} c_j,
e = rank Delta_SS, and

  dL = dim ker Delta_SJ,   dR = dim ker Delta_JS^T.

**Lemma.** delta + e >= (w_J - dL) + (w_J - dR).

Proof. Delta_SJ has rank w_J - dL and Delta_JS has rank w_J - dR.
For any block matrix [[A,B],[C,D]], rank >= rank B + rank C - rank A:
indeed [[0,B],[C,D]] has rank at least rank B + rank C, because its
kernel consists of pairs (x,y) with By = 0 and Cx = -Dy, of dimension
at most dim ker B + dim ker C; and passing from [[0,B],[C,D]] to
[[A,B],[C,D]] changes the rank by at most rank A. Apply this to the
(S,J) principal submatrix of Delta, whose rank is at most
rank Delta = delta. QED.

The kernels are annihilator spaces. Writing l_j = L_j w_j in Z and
r_j = r'_j R_j in X^*,

  dL = dim{ (l_j)_{j in J} : sum_j A_j B_i l_j in D_i for all i in S },
  dR = dim{ (r_j)_{j in J} : sum_j r_j A_i B_j P_i = 0 for all i in S }.

For a single outside term j this is claim-187's lemma with the
specific fixed matrices T = A_j, N = B_j (not maximised over T, N).
The price reading: each unit of annihilator deficit w_J - dL or
w_J - dR costs one unit of the defect budget delta + e <= 2 delta.

## 2. Type (15,5,1): dL + dR >= 4

Take a 21-term decomposition in which one direction (say C) has type
(15,5,1): 15 rank-1 terms, 5 rank-2 terms, 1 invertible term.
Then delta = 21 + 6 + 1 - 27 = 1. Take S = the five rank-2 terms and
J = {the invertible term, index 6}. Since C_6 is invertible, L_6 and
R_6 are isomorphisms, so l ranges over all of Z and r over all of X^*:

  dL = dim{ l in Z   : A_6 B_i l in D_i     for i = 1..5 },
  dR = dim{ r in X^* : r A_i B_6 P_i = 0     for i = 1..5 },

each at most 3. The lemma with e <= delta = 1 gives

  **dL + dR >= 6 - delta - e >= 4.**

So (dL, dR) is one of (1,3), (2,2), (2,3), (3,1), (3,2), (3,3).
In particular at least one side is at least 2, and the generic
expectation dL = dR = 0 (five independent line conditions on each
side) is impossible by a margin of 4. Geometrically:

- dL >= 2: a plane Lambda in Z with A_6 B_i Lambda subset D_i for
  all five singular terms i. dL = 3 iff im(A_6 B_i) subset D_i for
  all i, i.e. every A_6 B_i has rank at most 1 with image in D_i.
- dR >= 2: a plane of functionals r with r A_i B_6 P_i = 0 for all
  i. dR = 3 iff A_i B_6 P_i = 0 for all i.

This is a forced alignment between the invertible term and all five
singular terms simultaneously; it does not follow from the kernel /
image configuration of the singular terms alone, and it is not among
the conditions recorded in the m6-f1 classification (claims 141-153),
which constrain the singular terms and the beta support but not these
two annihilator spaces. Whether it is implied by those conditions is
open; if an upper bound dL + dR <= 3 can be proved from them, type
(15,5,1) is excluded. That is exactly one dimension of shortage.

## 3. Type (15,4,2): the joint bound dL + dR >= 8

Type (15,4,2) has delta = 2. A single invertible term against the
other five high terms gives only dL + dR >= 6 - 2 - 2 = 2, which is
weak. The set version is essential: take S = the four rank-2 terms
and J = both invertible terms, w_J = 6, e <= delta = 2:

  **dL + dR >= 12 - delta - e >= 8,**

where dL, dR are the joint annihilator dimensions of section 1
(pairs (l_1, l_2), (r_1, r_2) with the summed conditions), each at
most 6. So the pair of invertible terms must jointly annihilate
against all four singular terms to within 4 dimensions of the
maximum 12. An exclusion would need dL + dR <= 7: again one
dimension of shortage.

The same formula applies in each of the three directions with that
direction's type, and to m >= 7 types; e.g. a direction of type
(15,3,3) (already excluded by claim-124) would force dL + dR >= 12
out of 18. For m >= 7 the budget 2 delta grows and the condition
weakens; the flag/price pair is sharpest exactly at m = 6, f = 1.

## 4. How far the tools reach, honestly

- What the flag gives: a non-coordinate filtration (annihilator
  spaces of a fixed term) whose dimension deficits are priced
  against the defect. Unlike the coordinate filtration of claim-186,
  this is not a restatement of the simultaneous rank table: dL, dR
  depend on the actual matrices A_6, B_6 and the singular terms'
  kernels and images.
- What it does not give: an exclusion. Both remaining m=6 types
  survive with exactly one dimension to spare. The missing input is
  an upper bound on annihilator dimensions from the known structure
  (for (15,5,1): the A1/A2 branches and beta support of claims
  141-153; for (15,4,2): the (5,5) support types (2,2,0), (1,1,1)).
- Comparison with claim-186: the capacity route was short by 2 at
  m=6 as a whole layer; the flag route is short by 1 on each
  remaining type individually. The tools are complementary in the
  sense that the flag restricts the configuration and the price
  counts what the restriction costs, but the last dimension still
  has to come from the structure theory of the types themselves.

## 5. Verification

verify_m6_flag_price.py checks exactly over Q: the abstract block
inequality on 200 random rational block matrices; on the Laderman
23-term decomposition (C-rank type 17/4/2, delta = 4) that
HJ = I_27, rank Delta = delta, Delta idempotent, and the lemma for
S = rank-2 terms, J = invertible terms (equality: delta + e = 8 =
price, dL = dR = 2) and 30 random splits; and the r=21, m=6
arithmetic above. The hand proof of the lemma is section 1; the
script does not prove the geometric readings, which are direct
restatements of the kernel definitions.
