# 8336　全部分集合への同時適用: 消滅次元の個別下限と等号配置の分類

Status: PROVEN_INFORMAL (hand proof; exact rational checks).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: necessary conditions only. Neither (15,5,1) nor (15,4,2) is
excluded here. This note applies the annihilator/price lemma of
claim-191 (docs/m6-flag-price-annihilator.md) simultaneously to all
disjoint subset pairs, in the spirit of the coset-decomposition
argument used on the signed-sum covering problem (classify the
minimal configurations, then use sharing between adjacent sections
to force rigidity). It sharpens claim-191 from a bound on the sum
dL+dR to bounds on each side separately, classifies the equality
configurations, and states exactly what remains missing.

## 1. Each deficit separately costs at most delta

Notation as in claim-191: Delta = I - JH, rank delta = sum c_s - 27,
S, J disjoint term sets, w_J = sum_{j in J} c_j,
dL = dim ker Delta_SJ, dR = dim ker Delta_JS^T.

**Lemma.** w_J - dL <= delta and w_J - dR <= delta; that is,
dL >= w_J - delta and dR >= w_J - delta.

Proof. w_J - dL = rank Delta_SJ and w_J - dR = rank Delta_JS.
Each is a submatrix of Delta, whose rank is delta. QED.

Claim-191 used only the sum of the two deficits against the budget
delta + e. The individual bound is stronger whenever e > 0, and it
applies to every pair (S, J) at once, not only to the pair chosen
there.

**Corollary (span form).** For a single term t and J = all other
terms, the images A_j B_t P_j (j != t) span a subspace of X / D_t
of dimension at most delta, and the functionals r_j A_t B_j
(r_j in the row space of C_j, j != t) span a subspace of Z^* of
dimension at most delta.

Proof. The map (l_j) -> sum_j A_j B_t l_j mod D_t has kernel
exactly ker Delta_{tJ} (the annihilator description of claim-191
section 1), so its rank is w_J - dL <= delta, and its image is the
span named. The functional statement is the transpose. QED.

## 2. Type (15,5,1): dL >= 2 and dR >= 2 separately

Here delta = 1, S = five rank-2 terms, J = {invertible term 6},
w_J = 3. The lemma gives

  **dL >= 2 and dR >= 2,**

so of claim-191's list {(1,3),(2,2),(2,3),(3,1),(3,2),(3,3)} the
cases (1,3) and (3,1) are impossible: both sides carry a plane.
There is a plane Lambda in Z with A_6 B_i Lambda subset D_i for all
five singular i, and a plane of functionals annihilating every
A_i B_6 P_i, simultaneously, not merely one or the other.

The span form with t = 6 says more: all A_j B_6 P_j for j != 6
(singular and rank-1 terms alike) lie in a single line E in X, and
all functionals r_j A_6 B_j lie in a single line in Z^*.

### Equality classification and sharing rigidity

Delta has rank 1, so Delta = v u with v, u nonzero, unique up to
scale; vanishing of a component v_S, u_S, v_6, u_6 is therefore
well defined. Since Delta_SJ = v_S u_6 and Delta_JS = v_6 u_S:

- dL = 2 with Lambda = ker u_6, unless v_S = 0 or u_6 = 0, in
  which case dL = 3 and A_6 B_i Z subset D_i for all i.
- dR = 2 with annihilating plane (span v_6)^perp, unless v_6 = 0
  or u_S = 0, in which case dR = 3 and A_i B_6 P_i = 0 for all i.

Sharing between sections: for a 4-subset S' of the singular terms,
dL(S') is 2 or 3, and if u_6 != 0 then dL(S') = 3 iff v_i = 0 for
every i in S'. So either every 4-subset has the same annihilator
plane Lambda = ker u_6 (the rigid case, the analogue of adjacent
sections sharing enough points to force the whole projection), or
the vanishing of the v_i is concentrated and read off from which
4-subsets jump to dimension 3. The same holds on the right with
the u_i. In particular the minimal configuration (dL, dR) = (2, 2)
is exactly the case v_S, u_S, v_6, u_6 all nonzero, and then
Lambda and E are determined by the defect vector alone.

## 3. Type (15,4,2): dL >= 4 and dR >= 4 separately

Here delta = 2, S = four rank-2 terms, J = both invertible terms,
w_J = 6. The lemma gives dL >= 4 and dR >= 4 separately (claim-191
gave the sum >= 8), with equality on a side iff the corresponding
off-diagonal block of Delta has rank exactly 2. The span form with
t an invertible term bounds the span of A_j B_t P_j (j != t) by a
plane in X.

## 4. What this does not do

The annihilator conditions alone do not exclude either type: the
verification script exhibits rational matrices A_i, B_i, A_6, B_6
and lines D_i, planes P_i satisfying dL = dR = 2 with
Lambda = ker u_6 form, which are not claimed to come from a
decomposition. So the missing one dimension of claim-191 is not
recovered by subset simultaneity at the annihilator level; it must
come from coupling these planes with the known structure
((15,5,1): the A1/A2 branches, beta support, and the common line
in the P_i for beta-supported i; (15,4,2): the (5,5) support
types), or from the CAB identities beyond the Delta blocks used
here. What is gained is that the target is now two-sided and
rigid: an exclusion must rule out a plane Lambda and a line E
existing simultaneously with the stated incidences, in the rigid
case determined by the defect components, rather than a one-sided
alignment.

## 5. Verification

verify_m6_simultaneous_subsets.py checks exactly over Q: on the
Laderman decomposition, for 200 random disjoint pairs (S, J), both
deficits are at most delta = 4; the (15,5,1) and (15,4,2)
arithmetic; and the abstract model of section 4 with dL = dR = 2.
The hand proofs are sections 1-3; the script does not prove the
geometric readings, which are direct restatements of the kernel
definitions and of Delta = v u.
