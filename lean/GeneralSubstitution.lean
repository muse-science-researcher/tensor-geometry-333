import TensorGeometry

/-!
# General linear substitution for the matrix multiplication tensor

**STATUS: VERIFIED.** Built successfully with `lake build` on 2026-12-17; the main theorems depend only on the standard axioms (propext, Classical.choice, Quot.sound), checked with `#print axioms`.

## What this file adds

`TensorGeometry.lean`'s substitution-counting machinery
(`add_card_le_of_substitution`, `RankLE.transform`) is already fully
general: it works for *any* linear transform `P` of the first
factor, not just coordinate projections. But the two concrete
payloads built on top of it —
`transformTensor_coordProj_matMulTensor` (what the substituted tensor
looks like) and `sq_le_of_rankLE_coordProj_of_no_full_column` /
`..._of_no_full_row` (a flattening lower bound for the substituted
tensor) — are both stated only for `coordProj S`, i.e. substitutions
that zero out a *coordinate* subspace (spanned by a subset of the
matrix units `e_{pq}`). Any substitution-method argument going beyond
the trivial `n² ≤ r` bound — Bläser's included — needs substitutions
along *general* linear subspaces of the first-factor space, not just
coordinate-aligned ones. This is exactly the "一般の部分空間形式" item
that `TensorGeometry.lean`'s own end-of-file TODO and `README.md`
list as open formalisation work.

This file generalises both payloads to an arbitrary linear transform
`P : (Fin n × Fin n) → (Fin n × Fin n) → K` of the first factor:

* `transformTensor_linProj_matMulTensor`: the substituted tensor has
  the closed form `if u = s then P (p, q) (t, r') else 0`, for *any*
  `P` (not assumed idempotent or diagonal).
* `SecondFlatteningSurvives P`: a condition on `P`, satisfied by
  `coordProj S` exactly when `S` has no full column (see
  `coordProj_secondFlatteningSurvives_of_no_full_column`), under
  which the substituted tensor's second flattening still forces
  `n² ≤ r`.
* `sq_le_of_rankLE_linProj_of_second_flattening_survives`: the
  general flattening bound under that condition.
* `ThirdFlatteningSurvives` and
  `sq_le_of_rankLE_linProj_of_third_flattening_survives`: the symmetric
  third-flattening condition and bound, with
  `coordProj_thirdFlatteningSurvives_of_no_full_row` recovering the
  coordinate case.
* `sq_add_card_le_of_linProj_substitution_of_second_flattening_survives`
  / `..._of_third_flattening_survives`: capacity bounds
  `n² + |J| ≤ r` for a general `P` killing the first factors in `J`.
* Partial flattenings: only the indices admitting a probe need to
  survive.  A set `T` of first-factor coordinates isolated by
  columns of `P` forces `|T| ≤ r`
  (`card_le_of_rankLE_linProj_first_flattening_partial`), and sets
  `Q` of second- resp. third-factor row indices admitting probes
  force `n * |Q| ≤ r`
  (`mul_card_le_of_rankLE_linProj_second_flattening_partial` /
  `..._third_flattening_partial`), with matching capacity bounds.
  The `coordProj_*_flattening_probe` lemmas show the coordinate
  case satisfies these hypotheses, recovering the three
  coordinate-case partial bounds.
* The flattening profile of `P`: the maximal probe sets
  `firstFlatteningProbeSet` / `secondFlatteningProbeSet` /
  `thirdFlatteningProbeSet` make the partial bounds intrinsic to
  `P`, packaged as
  `flatteningProfile_add_card_le_of_linProj_substitution`:
  `max(|probe₁(P)|, n·|probe₂(P)|, n·|probe₃(P)|) + |J| ≤ r`.
* The profile ceiling `flatteningProfile_le`: the profile term is
  at most `n * n` for every `P`, so flattenings under any
  substitution never certify more than `n²` for the substituted
  tensor.  And exactness for coordinate substitution
  (`first/second/thirdFlatteningProbeSet_coordProj`): the probe
  sets of `coordProj S` are exactly the surviving coordinates,
  non-full columns and non-full rows — no hidden extra probes.
* The profile as a single number, `flatteningProfile P`, with the
  capacity bound and ceiling restated about it, the exact
  coordinate formula `flatteningProfile_coordProj`, the two
  endpoints `flatteningProfile_idTransform = n * n` (ceiling sharp)
  and `flatteningProfile_zero = 0` (killing everything certifies
  nothing), and `flatteningProfile_le_tensorRank`: the profile
  bounds the rank of the substituted tensor itself.
* Permutation (relabeling) substitutions `permTransform σ`: all
  three probe sets are full — for the second and third flattenings
  this uses surjectivity of `σ` to choose probes, since a general
  permutation preserves neither rows nor columns — so
  `flatteningProfile_permTransform = n * n` over any commutative
  ring, with the corresponding survival and capacity bounds.
  Relabeling after killing coordinates does not change the
  profile: `flatteningProfile (composeTransform (permTransform σ)
  (coordProj S)) = flatteningProfile (coordProj S)`, the second
  and third probe sets being literally unchanged and the first
  being the relabeled surviving set.

* Diagonal (scaling) substitutions `diagTransform d`, with exact
  probe sets: a coordinate admits a probe iff its scale is exactly
  `1`.  Constant scaling by `c ≠ 1` therefore has profile `0`
  (`flatteningProfile_diagTransform_const_of_ne_one`) — the profile
  is not scale-invariant, and scaled probes are the natural repair.
* Scaled probes, the repair: probes allowed to read off any
  nonzero scalar, giving `scaledFlatteningProfile` with its own
  capacity bound, ceiling and rank bound.  It dominates the exact
  profile, sees exactly the nonzero-scaled coordinates for
  `diagTransform d` (constant scaling by `c ≠ 0` has scaled profile
  `n * n`), and coincides with the exact profile for
  `coordProj S`, whose `0`/`1` entries force the scalar to be `1`.

This does not by itself reach a new numerical bound (no concrete
non-coordinate `P` is exhibited here with a decomposition-counting
argument attached) — it is infrastructure that a future, genuinely
non-coordinate choice of `P` (e.g. one built from a matrix pencil, as
in the real Bläser/Strassen substitution arguments) could plug into,
exactly as `coordProj S` already does for the coordinate case.
-/

/-- The substituted matrix multiplication tensor under an **arbitrary**
linear transform `P` of the first factor — not assumed to be a
coordinate projection, or even idempotent. This is the fact that
makes any substitution-method argument possible: it says exactly what
tensor results from substituting. It strictly generalises
`transformTensor_coordProj_matMulTensor`, which is the special case
`P = coordProj S`. -/
theorem transformTensor_linProj_matMulTensor {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (p q r' s t u : Fin n) :
    transformTensor P idTransform idTransform
        (matMulTensor n K) (p, q) (r', s) (t, u) =
      if u = s then P (p, q) (t, r') else 0 := by
  have step1 : transformTensor P idTransform idTransform
        (matMulTensor n K) (p, q) (r', s) (t, u) =
      ∑ x', P (p, q) x' * matMulTensor n K x' (r', s) (t, u) := by
    show (∑ x', ∑ y', ∑ z',
        P (p, q) x' * idTransform (r', s) y' *
          idTransform (t, u) z' * matMulTensor n K x' y' z') = _
    apply Finset.sum_congr rfl
    intro x' _
    have hz : ∀ y' : Fin n × Fin n,
        (∑ z', idTransform (t, u) z' *
            (P (p, q) x' * matMulTensor n K x' y' z')) =
          P (p, q) x' * matMulTensor n K x' y' (t, u) := by
      intro y'
      rw [Finset.sum_eq_single (t, u)]
      · simp [idTransform]
      · intro z' _ hzz
        have hzz' : (t, u) ≠ z' := fun he => hzz he.symm
        simp [idTransform, hzz']
      · simp
    have reshuffle :
        (∑ y', ∑ z', P (p, q) x' * idTransform (r', s) y' *
            idTransform (t, u) z' * matMulTensor n K x' y' z') =
          ∑ y', idTransform (r', s) y' *
            (∑ z', idTransform (t, u) z' *
              (P (p, q) x' * matMulTensor n K x' y' z')) := by
      apply Finset.sum_congr rfl
      intro y' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z' _
      ring
    rw [reshuffle]
    simp_rw [hz]
    rw [Finset.sum_eq_single (r', s)]
    · simp [idTransform]
    · intro y' _ hyy
      have hyy' : (r', s) ≠ y' := fun he => hyy he.symm
      simp [idTransform, hyy']
    · simp
  rw [step1]
  by_cases hus : u = s
  · subst hus
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (t, r')]
    · simp [matMulTensor]
    · intro x' _ hx
      obtain ⟨x1, x2⟩ := x'
      have hne : ¬ (x2 = r' ∧ t = x1) := by
        rintro ⟨h1, h2⟩
        exact hx (by rw [h2, h1])
      simp [matMulTensor, hne]
    · simp
  · rw [if_neg hus]
    apply Finset.sum_eq_zero
    intro x' _
    obtain ⟨x1, x2⟩ := x'
    have hne : ¬ (x2 = r' ∧ t = x1 ∧ u = s) := fun h => hus h.2.2
    simp [matMulTensor, hne]

/-! ## General flattening bound for a substituted tensor

Generalises `sq_le_of_rankLE_coordProj_of_no_full_column` from
`coordProj S` to an arbitrary first-factor transform `P`. (The
third-flattening / "no full row" analogue is at the end of this
file.) -/

/-- The condition on `P` under which the second flattening of the
substituted tensor still forces `n² ≤ r`: for every target row index
`r₀`, some "probe" `(p, q, t)` makes `r ↦ P (p, q) (t, r)` the
indicator of `r₀`. For `P = coordProj S` this holds exactly when `S`
has no full column (`coordProj_secondFlatteningSurvives_of_no_full_column`
below reproduces that hypothesis), but nothing here requires `P` to
be diagonal or coordinate-aligned: it is the natural generalisation
for a genuinely mixing substitution. -/
def SecondFlatteningSurvives {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) : Prop :=
  ∀ r₀ : Fin n, ∃ p q t : Fin n,
    ∀ r : Fin n, P (p, q) (t, r) = if r = r₀ then (1 : K) else 0

/-- Under `SecondFlatteningSurvives P`, any decomposition of the
`P`-substituted matrix multiplication tensor needs at least `n²`
terms. The proof is the linear-independence argument of
`sq_le_of_rankLE_coordProj_of_no_full_column`, with the single probe
point `(p₀, r₀)` / `(p₀, s₀)` of the coordinate case replaced by the
independently-chosen `(p, q)` and `(t, s₀)` furnished by
`SecondFlatteningSurvives`. -/
theorem sq_le_of_rankLE_linProj_of_second_flattening_survives {n r : ℕ}
    {K : Type*} [Field K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : SecondFlatteningSurvives P)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * n ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun rs : Fin n × Fin n => fun i => b i rs.1 rs.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨r₀, s₀⟩
    obtain ⟨p, q, t, hpqt⟩ := hP r₀
    have hgi : ∀ i, ∑ rs, g rs * b i rs.1 rs.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (r₀, s₀) =
        ∑ rs, g rs *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) rs (t, s₀) := by
      rw [Finset.sum_eq_single (r₀, s₀)]
      · rw [transformTensor_linProj_matMulTensor]
        simp [hpqt]
      · intro rs _ hne
        obtain ⟨r', s'⟩ := rs
        rw [transformTensor_linProj_matMulTensor]
        by_cases hs : s₀ = s'
        · rw [if_pos hs, hpqt]
          have hr : r' ≠ r₀ := by
            intro he
            exact hne (Prod.ext he hs.symm)
          simp [hr]
        · simp [hs]
      · simp
    rw [key]
    have hterm : ∀ rs : Fin n × Fin n,
        g rs *
            transformTensor P idTransform idTransform
              (matMulTensor n K) (p, q) rs (t, s₀) =
          ∑ i, (g rs * b i rs.1 rs.2) * (a i p q * c i t s₀) := by
      intro ⟨r', s'⟩
      rw [ha p q r' s' t s₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- `coordProj S` satisfies `SecondFlatteningSurvives` exactly when `S`
has no full column — reproducing the hypothesis of
`sq_le_of_rankLE_coordProj_of_no_full_column` and showing the new
machinery is a genuine, backward-compatible generalisation: applying
`sq_le_of_rankLE_linProj_of_second_flattening_survives` to
`coordProj S` via this lemma gives back (a fresh proof of) the
already-verified coordinate-case theorem. -/
theorem coordProj_secondFlatteningSurvives_of_no_full_column {n : ℕ}
    {K : Type*} [CommRing K] (S : Finset (Fin n × Fin n))
    (hS : ∀ q, ∃ p, (p, q) ∉ S) :
    SecondFlatteningSurvives (K := K) (coordProj S) := by
  intro r₀
  obtain ⟨p₀, hp₀⟩ := hS r₀
  refine ⟨p₀, r₀, p₀, ?_⟩
  intro r
  by_cases hr : r = r₀
  · subst hr
    simp [coordProj, hp₀]
  · have hne : (p₀, r₀) ≠ (p₀, r) := by
      intro he
      exact hr (Prod.ext_iff.mp he).2.symm
    simp [coordProj, hne, hr]

/-! ## Third flattening: the symmetric analogue

The substituted tensor is
`T (p,q) (r',s) (t,u) = if u = s then P (p,q) (t,r') else 0`
(`transformTensor_linProj_matMulTensor`).  Probing it at second-factor
index `(r', u₀)` therefore reads off `t ↦ P (p,q) (t, r')` on the
third-factor slice `u = u₀`, which is what makes the third flattening
survive under the condition below. -/

/-- The condition on `P` under which the third flattening of the
substituted tensor still forces `n² ≤ r`: for every target row index
`t₀`, some probe `(p, q, r')` makes `t ↦ P (p, q) (t, r')` the
indicator of `t₀`.  For `P = coordProj S` this holds exactly when `S`
has no full row (`coordProj_thirdFlatteningSurvives_of_no_full_row`). -/
def ThirdFlatteningSurvives {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) : Prop :=
  ∀ t₀ : Fin n, ∃ p q r' : Fin n,
    ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then (1 : K) else 0

/-- Under `ThirdFlatteningSurvives P`, any decomposition of the
`P`-substituted matrix multiplication tensor needs at least `n²`
terms: the third factors `c i` stay linearly independent.  Symmetric
to `sq_le_of_rankLE_linProj_of_second_flattening_survives`, with the
probe furnished by `ThirdFlatteningSurvives` in place of the single
surviving coordinate of `sq_le_of_rankLE_coordProj_of_no_full_row`. -/
theorem sq_le_of_rankLE_linProj_of_third_flattening_survives {n r : ℕ}
    {K : Type*} [Field K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : ThirdFlatteningSurvives P)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * n ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun tu : Fin n × Fin n => fun i => c i tu.1 tu.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨t₀, u₀⟩
    obtain ⟨p, q, r', hpqr⟩ := hP t₀
    have hgi : ∀ i, ∑ tu, g tu * c i tu.1 tu.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (t₀, u₀) =
        ∑ tu, g tu *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (r', u₀) tu := by
      rw [Finset.sum_eq_single (t₀, u₀)]
      · rw [transformTensor_linProj_matMulTensor]
        simp [hpqr]
      · intro tu _ hne
        obtain ⟨t, u⟩ := tu
        rw [transformTensor_linProj_matMulTensor]
        by_cases hu : u = u₀
        · rw [if_pos hu, hpqr]
          have ht : t ≠ t₀ := by
            intro he
            exact hne (Prod.ext he hu)
          simp [ht]
        · simp [hu]
      · simp
    rw [key]
    have hterm : ∀ tu : Fin n × Fin n,
        g tu *
            transformTensor P idTransform idTransform
              (matMulTensor n K) (p, q) (r', u₀) tu =
          ∑ i, (g tu * c i tu.1 tu.2) * (a i p q * b i r' u₀) := by
      intro ⟨t, u⟩
      rw [ha p q r' u₀ t u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- `coordProj S` satisfies `ThirdFlatteningSurvives` exactly when `S`
has no full row — reproducing the hypothesis of
`sq_le_of_rankLE_coordProj_of_no_full_row`, so the general machinery
recovers the coordinate-case theorem. -/
theorem coordProj_thirdFlatteningSurvives_of_no_full_row {n : ℕ}
    {K : Type*} [CommRing K] (S : Finset (Fin n × Fin n))
    (hS : ∀ p, ∃ q, (p, q) ∉ S) :
    ThirdFlatteningSurvives (K := K) (coordProj S) := by
  intro t₀
  obtain ⟨q₀, hq₀⟩ := hS t₀
  refine ⟨t₀, q₀, q₀, ?_⟩
  intro t
  by_cases ht : t = t₀
  · subst ht
    simp [coordProj, hq₀]
  · have hne : (t₀, q₀) ≠ (t, q₀) := by
      intro he
      exact ht (Prod.ext_iff.mp he).1.symm
    simp [coordProj, hne, ht]

/-! ## Capacity bounds for a general substitution

Feeding the two flattening bounds above into the counting skeleton
`add_card_le_of_substitution`: if `P` kills the first factors of the
terms in `J` and either flattening of the substituted tensor
survives, then `n² + |J| ≤ r`.  This is the general-`P` form of
`sq_add_card_le_of_coord_substitution_of_no_full_column` /
`..._of_no_full_row`; for `n = 3` it still gives at most `9 + |J|`,
so it is a baseline for, not a proof of, Bläser's `19`. -/

/-- Capacity bound, second-flattening form, for a general first-factor
transform `P`. -/
theorem sq_add_card_le_of_linProj_substitution_of_second_flattening_survives
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : SecondFlatteningSurvives P)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    n * n + J.card ≤ r :=
  add_card_le_of_substitution P idTransform idTransform ha J hJ
    fun _ hs =>
      sq_le_of_rankLE_linProj_of_second_flattening_survives hP hs

/-- Capacity bound, third-flattening form, for a general first-factor
transform `P`. -/
theorem sq_add_card_le_of_linProj_substitution_of_third_flattening_survives
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : ThirdFlatteningSurvives P)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    n * n + J.card ≤ r :=
  add_card_le_of_substitution P idTransform idTransform ha J hJ
    fun _ hs =>
      sq_le_of_rankLE_linProj_of_third_flattening_survives hP hs

/-! ## Partial flattenings for a general substitution

The full-survival conditions above require *every* index of the
second (resp. third) factor to admit a probe.  In a substitution
argument one typically only needs the indices that survive: a set
`Q` of second-factor row indices each admitting a probe already
forces `n * |Q| ≤ r`, and symmetrically for the third factor.
The first factor has a partial form as well: a set `T` of
first-factor coordinates each of which can be isolated by some
column of `P` forces `|T| ≤ r`.  For `P = coordProj S` these
recover exactly the three coordinate-case bounds
`card_le_of_rankLE_coordProj_surviving`,
`mul_card_le_of_rankLE_coordProj_columns` and
`mul_card_le_of_rankLE_coordProj_rows` (see the three
`coordProj_*_flattening_probe` lemmas at the end), so the
coordinate theory is the special case of the general one at the
partial level too, not only at the full-survival level. -/

/-- Partial first flattening: every first-factor coordinate in `T`
that some column `(t, r')` of `P` isolates contributes one
independent first-factor vector, so `|T| ≤ r` for the substituted
tensor. -/
theorem card_le_of_rankLE_linProj_first_flattening_partial {n r : ℕ}
    {K : Type*} [Field K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (T : Finset (Fin n × Fin n))
    (hT : ∀ pq ∈ T, ∃ t r' : Fin n,
      ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then (1 : K) else 0)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    T.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : T => fun i => a i x.1.1 x.1.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨p₀, q₀⟩, h₀⟩
    obtain ⟨t, r', htr⟩ := hT (p₀, q₀) h₀
    have hgi : ∀ i, ∑ x : T, g x * a i x.1.1 x.1.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g ⟨(p₀, q₀), h₀⟩ =
        ∑ x : T, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) x.1 (r', p₀) (t, p₀) := by
      rw [Finset.sum_eq_single ⟨(p₀, q₀), h₀⟩]
      · rw [transformTensor_linProj_matMulTensor]
        simp [htr]
      · intro x _ hne
        obtain ⟨⟨p, q⟩, hx⟩ := x
        have hne' : ¬ (p, q) = (p₀, q₀) :=
          fun he => hne (Subtype.ext he)
        rw [transformTensor_linProj_matMulTensor]
        simp [htr, hne']
      · simp
    rw [key]
    have hterm : ∀ x : T,
        g x *
            transformTensor P idTransform idTransform
              (matMulTensor n K) x.1 (r', p₀) (t, p₀) =
          ∑ i, (g x * a i x.1.1 x.1.2) * (b i r' p₀ * c i t p₀) := by
      intro ⟨⟨p, q⟩, _⟩
      rw [ha p q r' p₀ t p₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Partial second flattening: every second-factor row index in `Q`
admitting a probe contributes `n` independent second-factor
vectors, so `n * |Q| ≤ r` for the substituted tensor.  Taking
`Q = Finset.univ` under `SecondFlatteningSurvives P` recovers
`sq_le_of_rankLE_linProj_of_second_flattening_survives`. -/
theorem mul_card_le_of_rankLE_linProj_second_flattening_partial {n r : ℕ}
    {K : Type*} [Field K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (Q : Finset (Fin n))
    (hQ : ∀ r₀ ∈ Q, ∃ p q t : Fin n,
      ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then (1 : K) else 0)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * Q.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : Q × Fin n => fun i => b i x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨r₀, hr₀⟩, s₀⟩
    obtain ⟨p, q, t, hpqt⟩ := hQ r₀ hr₀
    have hgi : ∀ i, ∑ x : Q × Fin n, g x * b i x.1.1 x.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (⟨r₀, hr₀⟩, s₀) =
        ∑ x : Q × Fin n, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (x.1.1, x.2) (t, s₀) := by
      rw [Finset.sum_eq_single (⟨r₀, hr₀⟩, s₀)]
      · rw [transformTensor_linProj_matMulTensor]
        simp [hpqt]
      · intro x _ hne
        obtain ⟨⟨r', _⟩, s'⟩ := x
        rw [transformTensor_linProj_matMulTensor]
        by_cases hs : s₀ = s'
        · rw [if_pos hs, hpqt]
          have hr : r' ≠ r₀ := by
            intro he
            exact hne (Prod.ext (Subtype.ext he) hs.symm)
          simp [hr]
        · simp [hs]
      · simp
    rw [key]
    have hterm : ∀ x : Q × Fin n,
        g x *
            transformTensor P idTransform idTransform
              (matMulTensor n K) (p, q) (x.1.1, x.2) (t, s₀) =
          ∑ i, (g x * b i x.1.1 x.2) * (a i p q * c i t s₀) := by
      intro ⟨⟨r', _⟩, s'⟩
      rw [ha p q r' s' t s₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    mul_comm] using hcard

/-- Partial third flattening: every third-factor row index in `Q`
admitting a probe contributes `n` independent third-factor
vectors, so `n * |Q| ≤ r` for the substituted tensor.  Taking
`Q = Finset.univ` under `ThirdFlatteningSurvives P` recovers
`sq_le_of_rankLE_linProj_of_third_flattening_survives`. -/
theorem mul_card_le_of_rankLE_linProj_third_flattening_partial {n r : ℕ}
    {K : Type*} [Field K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (Q : Finset (Fin n))
    (hQ : ∀ t₀ ∈ Q, ∃ p q r' : Fin n,
      ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then (1 : K) else 0)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * Q.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : Q × Fin n => fun i => c i x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨t₀, ht₀⟩, u₀⟩
    obtain ⟨p, q, r', hpqr⟩ := hQ t₀ ht₀
    have hgi : ∀ i, ∑ x : Q × Fin n, g x * c i x.1.1 x.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (⟨t₀, ht₀⟩, u₀) =
        ∑ x : Q × Fin n, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (r', u₀) (x.1.1, x.2) := by
      rw [Finset.sum_eq_single (⟨t₀, ht₀⟩, u₀)]
      · rw [transformTensor_linProj_matMulTensor]
        simp [hpqr]
      · intro x _ hne
        obtain ⟨⟨t, _⟩, u⟩ := x
        rw [transformTensor_linProj_matMulTensor]
        by_cases hu : u = u₀
        · rw [if_pos hu, hpqr]
          have ht : t ≠ t₀ := by
            intro he
            exact hne (Prod.ext (Subtype.ext he) hu)
          simp [ht]
        · simp [hu]
      · simp
    rw [key]
    have hterm : ∀ x : Q × Fin n,
        g x *
            transformTensor P idTransform idTransform
              (matMulTensor n K) (p, q) (r', u₀) (x.1.1, x.2) =
          ∑ i, (g x * c i x.1.1 x.2) * (a i p q * b i r' u₀) := by
      intro ⟨⟨t, _⟩, u⟩
      rw [ha p q r' u₀ t u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    mul_comm] using hcard

/-! ## Capacity bounds from the partial flattenings

Feeding the three partial bounds into `add_card_le_of_substitution`:
if `P` kills the first factors of the terms in `J`, then the number
of killed terms plus whatever part of a flattening survives the
substitution is at most `r`.  These are the general-`P` forms of
`card_add_card_le_of_coord_substitution_surviving`,
`mul_card_add_card_le_of_coord_substitution_columns` and
`mul_card_add_card_le_of_coord_substitution_rows`. -/

/-- Capacity bound from the partial first flattening, general `P`. -/
theorem card_add_card_le_of_linProj_substitution_first_flattening_partial
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (T : Finset (Fin n × Fin n))
    (hT : ∀ pq ∈ T, ∃ t r' : Fin n,
      ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then (1 : K) else 0)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    T.card + J.card ≤ r :=
  add_card_le_of_substitution P idTransform idTransform ha J hJ
    fun _ hs =>
      card_le_of_rankLE_linProj_first_flattening_partial T hT hs

/-- Capacity bound from the partial second flattening, general `P`. -/
theorem mul_card_add_card_le_of_linProj_substitution_second_flattening_partial
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (Q : Finset (Fin n))
    (hQ : ∀ r₀ ∈ Q, ∃ p q t : Fin n,
      ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then (1 : K) else 0)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    n * Q.card + J.card ≤ r :=
  add_card_le_of_substitution P idTransform idTransform ha J hJ
    fun _ hs =>
      mul_card_le_of_rankLE_linProj_second_flattening_partial Q hQ hs

/-- Capacity bound from the partial third flattening, general `P`. -/
theorem mul_card_add_card_le_of_linProj_substitution_third_flattening_partial
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (Q : Finset (Fin n))
    (hQ : ∀ t₀ ∈ Q, ∃ p q r' : Fin n,
      ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then (1 : K) else 0)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    n * Q.card + J.card ≤ r :=
  add_card_le_of_substitution P idTransform idTransform ha J hJ
    fun _ hs =>
      mul_card_le_of_rankLE_linProj_third_flattening_partial Q hQ hs

/-! ## The coordinate case satisfies the probe hypotheses

So each partial bound above, applied to `P = coordProj S` via the
matching lemma below, gives back the corresponding coordinate-case
theorem of `TensorGeometry.lean`. -/

/-- First-factor coordinates outside `S` are isolated by their own
column of `coordProj S`. -/
theorem coordProj_first_flattening_probe {n : ℕ} {K : Type*} [CommRing K]
    {S T : Finset (Fin n × Fin n)} (hT : ∀ pq ∈ T, pq ∉ S) :
    ∀ pq ∈ T, ∃ t r' : Fin n,
      ∀ p q : Fin n,
        coordProj S (p, q) (t, r') = if (p, q) = pq then (1 : K) else 0 := by
  intro ⟨p₀, q₀⟩ h₀
  refine ⟨p₀, q₀, ?_⟩
  intro p q
  by_cases h : (p, q) = (p₀, q₀)
  · simp [coordProj, h, hT _ h₀]
  · simp [coordProj, h]

/-- A column `r₀` not fully contained in `S` admits a second-flattening
probe for `coordProj S`. -/
theorem coordProj_second_flattening_probe {n : ℕ} {K : Type*} [CommRing K]
    {S : Finset (Fin n × Fin n)} {Q : Finset (Fin n)}
    (hQ : ∀ q ∈ Q, ∃ p, (p, q) ∉ S) :
    ∀ r₀ ∈ Q, ∃ p q t : Fin n,
      ∀ r' : Fin n,
        coordProj S (p, q) (t, r') = if r' = r₀ then (1 : K) else 0 := by
  intro r₀ hr₀
  obtain ⟨p₀, hp₀⟩ := hQ r₀ hr₀
  refine ⟨p₀, r₀, p₀, ?_⟩
  intro r'
  by_cases hr : r' = r₀
  · subst hr
    simp [coordProj, hp₀]
  · have hne : (p₀, r₀) ≠ (p₀, r') := by
      intro he
      exact hr (Prod.ext_iff.mp he).2.symm
    simp [coordProj, hne, hr]

/-- A row `t₀` not fully contained in `S` admits a third-flattening
probe for `coordProj S`. -/
theorem coordProj_third_flattening_probe {n : ℕ} {K : Type*} [CommRing K]
    {S : Finset (Fin n × Fin n)} {Q : Finset (Fin n)}
    (hQ : ∀ p ∈ Q, ∃ q, (p, q) ∉ S) :
    ∀ t₀ ∈ Q, ∃ p q r' : Fin n,
      ∀ t : Fin n,
        coordProj S (p, q) (t, r') = if t = t₀ then (1 : K) else 0 := by
  intro t₀ ht₀
  obtain ⟨q₀, hq₀⟩ := hQ t₀ ht₀
  refine ⟨t₀, q₀, q₀, ?_⟩
  intro t
  by_cases ht : t = t₀
  · subst ht
    simp [coordProj, hq₀]
  · have hne : (t₀, q₀) ≠ (t, q₀) := by
      intro he
      exact ht (Prod.ext_iff.mp he).1.symm
    simp [coordProj, hne, ht]

/-! ## The flattening profile of a general substitution

The partial-flattening theorems above take the probe set `T`/`Q` as
an input.  For a fixed transform `P` there is a canonical maximal
choice: *all* indices admitting a probe.  The three probe sets below
make the flattening profile of `P` intrinsic — no set has to be
chosen or guessed — and the bounds then read: the profile of `P`,
plus the number of terms `P` kills, is at most `r`.  For
`P = coordProj S` the profile contains the surviving coordinates,
the non-full columns and the non-full rows, recovering the
coordinate-case profile `max(|Sᶜ|, n·#{non-full columns},
n·#{non-full rows})`.  For `n = 3` every entry is at most `9`, so
this is still a baseline for, not a proof of, Bläser's `19`: a
sharper `m` must come from beyond flattenings. -/

/-- All first-factor coordinates isolated by some column of `P`:
the maximal `T` for `card_le_of_rankLE_linProj_first_flattening_partial`. -/
noncomputable def firstFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun pq =>
    ∃ t r' : Fin n,
      ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then (1 : K) else 0

/-- All second-factor row indices admitting a probe for `P`:
the maximal `Q` for
`mul_card_le_of_rankLE_linProj_second_flattening_partial`. -/
noncomputable def secondFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun r₀ =>
    ∃ p q t : Fin n,
      ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then (1 : K) else 0

/-- All third-factor row indices admitting a probe for `P`:
the maximal `Q` for
`mul_card_le_of_rankLE_linProj_third_flattening_partial`. -/
noncomputable def thirdFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun t₀ =>
    ∃ p q r' : Fin n,
      ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then (1 : K) else 0

theorem mem_firstFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K} {pq : Fin n × Fin n} :
    pq ∈ firstFlatteningProbeSet P ↔
      ∃ t r' : Fin n,
        ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then (1 : K) else 0 := by
  classical
  simp [firstFlatteningProbeSet]

theorem mem_secondFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K} {r₀ : Fin n} :
    r₀ ∈ secondFlatteningProbeSet P ↔
      ∃ p q t : Fin n,
        ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then (1 : K) else 0 := by
  classical
  simp [secondFlatteningProbeSet]

theorem mem_thirdFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K} {t₀ : Fin n} :
    t₀ ∈ thirdFlatteningProbeSet P ↔
      ∃ p q r' : Fin n,
        ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then (1 : K) else 0 := by
  classical
  simp [thirdFlatteningProbeSet]

/-- Maximality: any first-factor probe set for `P` is contained in
`firstFlatteningProbeSet P`. -/
theorem subset_firstFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {T : Finset (Fin n × Fin n)}
    (hT : ∀ pq ∈ T, ∃ t r' : Fin n,
      ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then (1 : K) else 0) :
    T ⊆ firstFlatteningProbeSet P :=
  fun pq hpq => mem_firstFlatteningProbeSet.mpr (hT pq hpq)

/-- Maximality, second flattening. -/
theorem subset_secondFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {Q : Finset (Fin n)}
    (hQ : ∀ r₀ ∈ Q, ∃ p q t : Fin n,
      ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then (1 : K) else 0) :
    Q ⊆ secondFlatteningProbeSet P :=
  fun r₀ hr₀ => mem_secondFlatteningProbeSet.mpr (hQ r₀ hr₀)

/-- Maximality, third flattening. -/
theorem subset_thirdFlatteningProbeSet {n : ℕ} {K : Type*} [CommRing K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {Q : Finset (Fin n)}
    (hQ : ∀ t₀ ∈ Q, ∃ p q r' : Fin n,
      ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then (1 : K) else 0) :
    Q ⊆ thirdFlatteningProbeSet P :=
  fun t₀ ht₀ => mem_thirdFlatteningProbeSet.mpr (hQ t₀ ht₀)

/-- The intrinsic first-flattening bound for `P`: no probe set
needs to be chosen. -/
theorem card_probeSet_le_of_rankLE_linProj_first_flattening
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    (firstFlatteningProbeSet P).card ≤ r :=
  card_le_of_rankLE_linProj_first_flattening_partial _
    (fun _pq hpq => mem_firstFlatteningProbeSet.mp hpq) h

/-- The intrinsic second-flattening bound for `P`. -/
theorem mul_card_probeSet_le_of_rankLE_linProj_second_flattening
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * (secondFlatteningProbeSet P).card ≤ r :=
  mul_card_le_of_rankLE_linProj_second_flattening_partial _
    (fun _r₀ hr₀ => mem_secondFlatteningProbeSet.mp hr₀) h

/-- The intrinsic third-flattening bound for `P`. -/
theorem mul_card_probeSet_le_of_rankLE_linProj_third_flattening
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * (thirdFlatteningProbeSet P).card ≤ r :=
  mul_card_le_of_rankLE_linProj_third_flattening_partial _
    (fun _t₀ ht₀ => mem_thirdFlatteningProbeSet.mp ht₀) h

/-- Capacity form of the intrinsic first-flattening bound. -/
theorem card_probeSet_add_card_le_of_linProj_substitution_first_flattening
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    (firstFlatteningProbeSet P).card + J.card ≤ r :=
  card_add_card_le_of_linProj_substitution_first_flattening_partial _
    (fun _pq hpq => mem_firstFlatteningProbeSet.mp hpq) ha J hJ

/-- Capacity form of the intrinsic second-flattening bound. -/
theorem mul_card_probeSet_add_card_le_of_linProj_substitution_second_flattening
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    n * (secondFlatteningProbeSet P).card + J.card ≤ r :=
  mul_card_add_card_le_of_linProj_substitution_second_flattening_partial _
    (fun _r₀ hr₀ => mem_secondFlatteningProbeSet.mp hr₀) ha J hJ

/-- Capacity form of the intrinsic third-flattening bound. -/
theorem mul_card_probeSet_add_card_le_of_linProj_substitution_third_flattening
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    n * (thirdFlatteningProbeSet P).card + J.card ≤ r :=
  mul_card_add_card_le_of_linProj_substitution_third_flattening_partial _
    (fun _t₀ ht₀ => mem_thirdFlatteningProbeSet.mp ht₀) ha J hJ

/-- **The flattening profile bound.**  For any first-factor
transform `P` and any set `J` of decomposition terms whose first
factors `P` kills,

`max(|probe₁(P)|, n·|probe₂(P)|, n·|probe₃(P)|) + |J| ≤ r`.

This packages the three partial flattenings into the single
intrinsic profile of `P`.  It is the general-`P` analogue of the
coordinate profile `max(|Sᶜ|, n·#{non-full columns},
n·#{non-full rows}) + |J| ≤ r`, and for `n = 3` the profile term
is at most `9`: reaching Bläser's `19` needs a lower bound for the
substituted tensor sharper than any flattening. -/
theorem flatteningProfile_add_card_le_of_linProj_substitution
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    max (max (firstFlatteningProbeSet P).card
        (n * (secondFlatteningProbeSet P).card))
      (n * (thirdFlatteningProbeSet P).card) + J.card ≤ r := by
  have h1 := card_probeSet_add_card_le_of_linProj_substitution_first_flattening
    ha J hJ
  have h2 :=
    mul_card_probeSet_add_card_le_of_linProj_substitution_second_flattening
      ha J hJ
  have h3 :=
    mul_card_probeSet_add_card_le_of_linProj_substitution_third_flattening
      ha J hJ
  omega

/-- For `P = coordProj S`, every surviving coordinate lies in the
first probe set. -/
theorem compl_subset_firstFlatteningProbeSet_coordProj {n : ℕ}
    {K : Type*} [CommRing K] (S : Finset (Fin n × Fin n)) :
    Sᶜ ⊆ firstFlatteningProbeSet (K := K) (coordProj S) :=
  subset_firstFlatteningProbeSet
    (coordProj_first_flattening_probe (fun _pq hpq => Finset.mem_compl.mp hpq))

/-- For `P = coordProj S`, every non-full column lies in the
second probe set. -/
theorem nonfull_columns_subset_secondFlatteningProbeSet_coordProj {n : ℕ}
    {K : Type*} [CommRing K] (S : Finset (Fin n × Fin n)) :
    Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) ⊆
      secondFlatteningProbeSet (K := K) (coordProj S) := by
  classical
  refine subset_secondFlatteningProbeSet ?_
  refine coordProj_second_flattening_probe ?_
  intro q hq
  simpa using (Finset.mem_filter.mp hq).2

/-- For `P = coordProj S`, every non-full row lies in the third
probe set. -/
theorem nonfull_rows_subset_thirdFlatteningProbeSet_coordProj {n : ℕ}
    {K : Type*} [CommRing K] (S : Finset (Fin n × Fin n)) :
    Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S) ⊆
      thirdFlatteningProbeSet (K := K) (coordProj S) := by
  classical
  refine subset_thirdFlatteningProbeSet ?_
  refine coordProj_third_flattening_probe ?_
  intro p hp
  simpa using (Finset.mem_filter.mp hp).2

/-! ## The profile ceiling, and exactness for coordinate substitution

The profile bound above is only useful once one knows how large
the profile term can be.  For *every* `P` it is at most `n * n`:
the first probe set lives in `Fin n × Fin n`, and the second and
third probe sets live in `Fin n`.  So no choice of first-factor
substitution makes a flattening argument alone certify more than
the plain `n²` bound for the substituted tensor — for `n = 3`,
at most `9`, however cleverly `P` mixes coordinates.  Any
substitution proof of a bound like Bläser's `19` must therefore
attach a genuinely sharper lower bound for the substituted
tensor; the flattening profile only measures the baseline.

For coordinate substitution the probe sets are also *exact*:
`coordProj S` admits no probes beyond the surviving coordinates,
the non-full columns and the non-full rows already exhibited.
So the coordinate profile `max(|Sᶜ|, n·#{non-full columns},
n·#{non-full rows})` is the whole flattening story for
`coordProj S`, with nothing hidden in the maximal probe sets. -/

/-- The first probe set has at most `n * n` elements, for any `P`. -/
theorem card_firstFlatteningProbeSet_le {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    (firstFlatteningProbeSet P).card ≤ n * n := by
  have h := Finset.card_le_univ (firstFlatteningProbeSet P)
  simpa [Fintype.card_prod] using h

/-- `n` times the second probe set has at most `n * n` elements. -/
theorem mul_card_secondFlatteningProbeSet_le {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    n * (secondFlatteningProbeSet P).card ≤ n * n := by
  apply Nat.mul_le_mul_left
  have h := Finset.card_le_univ (secondFlatteningProbeSet P)
  simpa using h

/-- `n` times the third probe set has at most `n * n` elements. -/
theorem mul_card_thirdFlatteningProbeSet_le {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    n * (thirdFlatteningProbeSet P).card ≤ n * n := by
  apply Nat.mul_le_mul_left
  have h := Finset.card_le_univ (thirdFlatteningProbeSet P)
  simpa using h

/-- **The flattening profile ceiling.**  For every first-factor
transform `P`, the profile term in
`flatteningProfile_add_card_le_of_linProj_substitution` is at
most `n * n`.  Flattenings alone, under any substitution, never
certify more than `n²` for the substituted tensor. -/
theorem flatteningProfile_le {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    max (max (firstFlatteningProbeSet P).card
        (n * (secondFlatteningProbeSet P).card))
      (n * (thirdFlatteningProbeSet P).card) ≤ n * n := by
  have h1 := card_firstFlatteningProbeSet_le P
  have h2 := mul_card_secondFlatteningProbeSet_le P
  have h3 := mul_card_thirdFlatteningProbeSet_le P
  omega

/-- Exactness, first flattening: the first probe set of
`coordProj S` is exactly the surviving coordinates `Sᶜ`
(over a nontrivial ring, so that `1 ≠ 0` can be read off a
probe). -/
theorem firstFlatteningProbeSet_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    firstFlatteningProbeSet (K := K) (coordProj S) = Sᶜ := by
  apply Finset.Subset.antisymm _ (compl_subset_firstFlatteningProbeSet_coordProj S)
  intro pq hpq
  obtain ⟨t, r', h⟩ := mem_firstFlatteningProbeSet.mp hpq
  have h1 := h pq.1 pq.2
  rw [Prod.mk.eta] at h1
  simp only [coordProj, if_pos rfl] at h1
  by_cases hS : pq ∈ S
  · rw [if_neg (fun hc => hc.2 hS)] at h1
    exact absurd h1.symm one_ne_zero
  · exact Finset.mem_compl.mpr hS

/-- Exactness, second flattening: the second probe set of
`coordProj S` is exactly the non-full columns of `S`. -/
theorem secondFlatteningProbeSet_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    secondFlatteningProbeSet (K := K) (coordProj S) =
      Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) := by
  apply Finset.Subset.antisymm _
    (nonfull_columns_subset_secondFlatteningProbeSet_coordProj S)
  intro r₀ hr₀
  obtain ⟨p, q, t, h⟩ := mem_secondFlatteningProbeSet.mp hr₀
  have h1 := h r₀
  simp only [coordProj, if_pos rfl] at h1
  by_cases hc : (p, q) = (t, r₀) ∧ (p, q) ∉ S
  · obtain ⟨hpq, hS⟩ := hc
    have hq : q = r₀ := congrArg Prod.snd hpq
    subst hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hS⟩
  · rw [if_neg hc] at h1
    exact absurd h1.symm one_ne_zero

/-- Exactness, third flattening: the third probe set of
`coordProj S` is exactly the non-full rows of `S`. -/
theorem thirdFlatteningProbeSet_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    thirdFlatteningProbeSet (K := K) (coordProj S) =
      Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S) := by
  apply Finset.Subset.antisymm _
    (nonfull_rows_subset_thirdFlatteningProbeSet_coordProj S)
  intro t₀ ht₀
  obtain ⟨p, q, r', h⟩ := mem_thirdFlatteningProbeSet.mp ht₀
  have h1 := h t₀
  simp only [coordProj, if_pos rfl] at h1
  by_cases hc : (p, q) = (t₀, r') ∧ (p, q) ∉ S
  · obtain ⟨hpq, hS⟩ := hc
    have hp : p = t₀ := congrArg Prod.fst hpq
    subst hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hS⟩
  · rw [if_neg hc] at h1
    exact absurd h1.symm one_ne_zero

/-! ## The flattening profile as a single number, and its endpoints

The profile term `max(|probe₁(P)|, n·|probe₂(P)|, n·|probe₃(P)|)`
has so far appeared only inline.  Naming it `flatteningProfile P`
lets the capacity bound, the ceiling, the exact coordinate formula
and the two endpoints be stated about one object:

* `P = idTransform` (no substitution): the profile is exactly
  `n * n`, so the ceiling `flatteningProfile_le` is sharp and the
  plain flattening bound `n² ≤ r` is the `J = ∅` case.
* `P = 0` (kill everything): the profile is `0`.  Killing more terms
  is bought with a smaller substituted bound; the profile measures
  exactly the flattening side of that trade-off, and at the extreme
  it certifies nothing.
* `flatteningProfile_coordProj`: for coordinate substitution the
  profile is exactly `max(|Sᶜ|, n·#{non-full columns},
  n·#{non-full rows})`, combining the three exactness theorems.
* `flatteningProfile_le_tensorRank`: the profile is a lower bound
  for the rank of the substituted tensor itself, in the
  `tensorRank` sense, not only for every decomposition length. -/

/-- The flattening profile of a first-factor transform `P`: the
largest lower bound for the substituted tensor that the three
flattenings certify. -/
noncomputable def flatteningProfile {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) : ℕ :=
  max (max (firstFlatteningProbeSet P).card
      (n * (secondFlatteningProbeSet P).card))
    (n * (thirdFlatteningProbeSet P).card)

/-- Capacity bound in profile form: profile plus killed terms is at
most the decomposition length. -/
theorem flatteningProfile_add_card_le {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    flatteningProfile P + J.card ≤ r :=
  flatteningProfile_add_card_le_of_linProj_substitution ha J hJ

/-- The profile ceiling in profile form. -/
theorem flatteningProfile_le_sq {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    flatteningProfile P ≤ n * n :=
  flatteningProfile_le P

/-- Exact coordinate formula: the profile of `coordProj S` is
`max(|Sᶜ|, n·#{non-full columns}, n·#{non-full rows})`. -/
theorem flatteningProfile_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj S) =
      max (max Sᶜ.card
          (n * (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card))
        (n * (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card) := by
  unfold flatteningProfile
  rw [firstFlatteningProbeSet_coordProj,
    secondFlatteningProbeSet_coordProj,
    thirdFlatteningProbeSet_coordProj]

/-- With no substitution every first-factor coordinate admits a
probe. -/
theorem firstFlatteningProbeSet_idTransform {n : ℕ} {K : Type*}
    [CommRing K] :
    firstFlatteningProbeSet (K := K) (idTransform (n := n)) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨p₀, q₀⟩
  refine mem_firstFlatteningProbeSet.mpr ⟨p₀, q₀, fun p q => ?_⟩
  by_cases h : (p, q) = (p₀, q₀)
  · simp [idTransform, h]
  · simp [idTransform, h]

/-- With no substitution every second-factor row index admits a
probe. -/
theorem secondFlatteningProbeSet_idTransform {n : ℕ} {K : Type*}
    [CommRing K] :
    secondFlatteningProbeSet (K := K) (idTransform (n := n)) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro r₀
  refine mem_secondFlatteningProbeSet.mpr ⟨r₀, r₀, r₀, fun r' => ?_⟩
  by_cases h : r' = r₀
  · subst h; simp [idTransform]
  · have hpair : (r₀, r₀) ≠ (r₀, r') :=
      fun he => h (congrArg Prod.snd he).symm
    simp [idTransform, h, hpair]

/-- With no substitution every third-factor row index admits a
probe. -/
theorem thirdFlatteningProbeSet_idTransform {n : ℕ} {K : Type*}
    [CommRing K] :
    thirdFlatteningProbeSet (K := K) (idTransform (n := n)) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro t₀
  refine mem_thirdFlatteningProbeSet.mpr ⟨t₀, t₀, t₀, fun t => ?_⟩
  by_cases h : t = t₀
  · subst h; simp [idTransform]
  · have hpair : (t₀, t₀) ≠ (t, t₀) :=
      fun he => h (congrArg Prod.fst he).symm
    simp [idTransform, h, hpair]

/-- The ceiling is sharp: no substitution has profile exactly
`n * n`, recovering the plain flattening bound. -/
theorem flatteningProfile_idTransform {n : ℕ} {K : Type*}
    [CommRing K] :
    flatteningProfile (K := K) (idTransform (n := n)) = n * n := by
  unfold flatteningProfile
  rw [firstFlatteningProbeSet_idTransform,
    secondFlatteningProbeSet_idTransform,
    thirdFlatteningProbeSet_idTransform]
  simp [Fintype.card_prod]

/-- Killing everything admits no first-flattening probe. -/
theorem firstFlatteningProbeSet_zero {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] :
    firstFlatteningProbeSet (K := K)
        ((fun _ _ => (0 : K)) : (Fin n × Fin n) → (Fin n × Fin n) → K) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro pq hpq
  obtain ⟨t, r', h⟩ := mem_firstFlatteningProbeSet.mp hpq
  have h1 := h pq.1 pq.2
  rw [Prod.mk.eta, if_pos rfl] at h1
  exact one_ne_zero h1.symm

/-- Killing everything admits no second-flattening probe. -/
theorem secondFlatteningProbeSet_zero {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] :
    secondFlatteningProbeSet (K := K)
        ((fun _ _ => (0 : K)) : (Fin n × Fin n) → (Fin n × Fin n) → K) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro r₀ hr₀
  obtain ⟨p, q, t, h⟩ := mem_secondFlatteningProbeSet.mp hr₀
  have h1 := h r₀
  rw [if_pos rfl] at h1
  exact one_ne_zero h1.symm

/-- Killing everything admits no third-flattening probe. -/
theorem thirdFlatteningProbeSet_zero {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] :
    thirdFlatteningProbeSet (K := K)
        ((fun _ _ => (0 : K)) : (Fin n × Fin n) → (Fin n × Fin n) → K) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro t₀ ht₀
  obtain ⟨p, q, r', h⟩ := mem_thirdFlatteningProbeSet.mp ht₀
  have h1 := h t₀
  rw [if_pos rfl] at h1
  exact one_ne_zero h1.symm

/-- The other endpoint: the zero substitution has profile `0`.
Killing every term certifies nothing about the substituted tensor. -/
theorem flatteningProfile_zero {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] :
    flatteningProfile (K := K) ((fun _ _ => (0 : K)) : (Fin n × Fin n) → (Fin n × Fin n) → K) = 0 := by
  unfold flatteningProfile
  rw [firstFlatteningProbeSet_zero, secondFlatteningProbeSet_zero,
    thirdFlatteningProbeSet_zero]
  simp

/-- The profile bounds the rank of the substituted tensor itself:
`flatteningProfile P ≤ tensorRank (P-substituted ⟨n,n,n⟩)`,
whenever some decomposition of the substituted tensor exists. -/
theorem flatteningProfile_le_tensorRank {n : ℕ} {K : Type*}
    [Field K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (h : ∃ r, RankLE
      (transformTensor P idTransform idTransform
        (matMulTensor n K)) r) :
    flatteningProfile P ≤ tensorRank
      (transformTensor P idTransform idTransform
        (matMulTensor n K)) := by
  apply le_tensorRank h
  intro r hr
  unfold flatteningProfile
  have h1 := card_probeSet_le_of_rankLE_linProj_first_flattening hr
  have h2 := mul_card_probeSet_le_of_rankLE_linProj_second_flattening hr
  have h3 := mul_card_probeSet_le_of_rankLE_linProj_third_flattening hr
  omega

/-! ## Monotonicity in the killed set, and the coordinate trade-off

Killing more coordinates can only shrink every probe set: for
`S ⊆ T` each probe set of `coordProj T` is contained in the
corresponding probe set of `coordProj S`, so the profile is
antitone in the killed set.  This is the formal content of the
substitution trade-off on the flattening side — a larger killed
set may kill more decomposition terms, but the flattening bound
certified for the substituted tensor never goes up.  The two
endpoints of the coordinate family are `S = ∅` (profile `n * n`,
no substitution) and `S = univ` (profile `0`, kill everything),
and quantitatively `n * n ≤ flatteningProfile (coordProj S) +
|S|`: the profile drops below the ceiling only by at most the
number of coordinates killed, via the surviving-coordinate term.
That last inequality is weak in the other direction — killing one
coordinate in each column leaves the profile at `n * n` through
the second flattening — which is exactly why coordinate choice,
not just killed-set size, matters for substitution arguments. -/

/-- Killing more coordinates shrinks the first probe set. -/
theorem firstFlatteningProbeSet_coordProj_mono {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] {S T : Finset (Fin n × Fin n)}
    (hST : S ⊆ T) :
    firstFlatteningProbeSet (K := K) (coordProj T) ⊆
      firstFlatteningProbeSet (K := K) (coordProj S) := by
  rw [firstFlatteningProbeSet_coordProj, firstFlatteningProbeSet_coordProj]
  exact Finset.compl_subset_compl.mpr hST

/-- Killing more coordinates shrinks the second probe set:
a column not fully killed by `T` is not fully killed by `S ⊆ T`
either. -/
theorem secondFlatteningProbeSet_coordProj_mono {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] {S T : Finset (Fin n × Fin n)}
    (hST : S ⊆ T) :
    secondFlatteningProbeSet (K := K) (coordProj T) ⊆
      secondFlatteningProbeSet (K := K) (coordProj S) := by
  rw [secondFlatteningProbeSet_coordProj, secondFlatteningProbeSet_coordProj]
  intro q hq
  obtain ⟨-, p, hp⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ q, p, fun h => hp (hST h)⟩

/-- Killing more coordinates shrinks the third probe set. -/
theorem thirdFlatteningProbeSet_coordProj_mono {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] {S T : Finset (Fin n × Fin n)}
    (hST : S ⊆ T) :
    thirdFlatteningProbeSet (K := K) (coordProj T) ⊆
      thirdFlatteningProbeSet (K := K) (coordProj S) := by
  rw [thirdFlatteningProbeSet_coordProj, thirdFlatteningProbeSet_coordProj]
  intro p hp
  obtain ⟨-, q, hq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ p, q, fun h => hq (hST h)⟩

/-- **The profile is antitone in the killed set.**  Enlarging the
set of killed coordinates never raises the flattening bound
certified for the substituted tensor. -/
theorem flatteningProfile_coordProj_mono {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] {S T : Finset (Fin n × Fin n)}
    (hST : S ⊆ T) :
    flatteningProfile (K := K) (coordProj T) ≤
      flatteningProfile (K := K) (coordProj S) := by
  unfold flatteningProfile
  have h1 := Finset.card_le_card
    (firstFlatteningProbeSet_coordProj_mono (K := K) hST)
  have h2 := Nat.mul_le_mul_left n (Finset.card_le_card
    (secondFlatteningProbeSet_coordProj_mono (K := K) hST))
  have h3 := Nat.mul_le_mul_left n (Finset.card_le_card
    (thirdFlatteningProbeSet_coordProj_mono (K := K) hST))
  omega

/-- Endpoint of the coordinate family: killing nothing is no
substitution, with profile exactly `n * n`. -/
theorem flatteningProfile_coordProj_empty {n : ℕ} {K : Type*}
    [CommRing K] :
    flatteningProfile (K := K) (coordProj (∅ : Finset (Fin n × Fin n))) =
      n * n := by
  have h : coordProj (K := K) (∅ : Finset (Fin n × Fin n)) =
      idTransform (n := n) := by
    funext x x'
    simp [coordProj, idTransform]
  rw [h]
  exact flatteningProfile_idTransform

/-- Endpoint of the coordinate family: killing every coordinate
has profile `0`. -/
theorem flatteningProfile_coordProj_univ {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] :
    flatteningProfile (K := K)
        (coordProj (Finset.univ : Finset (Fin n × Fin n))) = 0 := by
  have h : coordProj (K := K) (Finset.univ : Finset (Fin n × Fin n)) =
      (fun _ _ => (0 : K)) := by
    funext x x'
    simp [coordProj]
  rw [h]
  exact flatteningProfile_zero

/-- Quantitative trade-off: the profile of `coordProj S` drops
below the ceiling `n * n` by at most `|S|`, through the
surviving-coordinate term `|Sᶜ|` of the exact formula. -/
theorem le_flatteningProfile_coordProj_add_card {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    n * n ≤ flatteningProfile (K := K) (coordProj S) + S.card := by
  rw [flatteningProfile_coordProj]
  have hcard : Sᶜ.card + S.card = n * n := by
    rw [Finset.card_compl]
    have hle : S.card ≤ n * n := by
      have h := Finset.card_le_univ S
      simpa [Fintype.card_prod] using h
    simp [Fintype.card_prod]
    omega
  omega

/-! ## When does the coordinate profile drop below the ceiling?

The exact formula says the profile is
`max(|Sᶜ|, n·#{non-full columns}, n·#{non-full rows})`.  The
second term alone reaches the ceiling `n * n` unless some column is
fully killed, and the third unless some row is fully killed.  Hence
(for `n > 0`) the profile drops strictly below `n * n` **iff `S`
contains a full column and a full row** — a cross.  In particular
killing fewer than `n` coordinates never drops the flattening bound
at all, and killing coordinates in a single row (or a single column)
never does either, however many: the other flattening still
certifies the full `n * n`.  For `n = 3`: a coordinate substitution
whose killed set contains no full row or no full column leaves the
substituted tensor with flattening bound `9`; to go below `9` the
killed set must contain a cross, i.e. at least `2n - 1 = 5`
coordinates arranged as a full row plus a full column. -/

/-- **The profile drops below the ceiling iff `S` contains a cross**:
a full column and a full row. -/
theorem flatteningProfile_coordProj_lt_sq_iff {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj S) < n * n ↔
      (∃ q, ∀ p, (p, q) ∈ S) ∧ (∃ p, ∀ q, (p, q) ∈ S) := by
  rw [flatteningProfile_coordProj]
  set B := Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) with hB
  set C := Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S) with hC
  constructor
  · intro h
    have hBlt : n * B.card < n * n :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
    have hClt : n * C.card < n * n :=
      lt_of_le_of_lt (le_max_right _ _) h
    have hBcard : B.card < n := (Nat.mul_lt_mul_left hn).mp hBlt
    have hCcard : C.card < n := (Nat.mul_lt_mul_left hn).mp hClt
    obtain ⟨q, hq⟩ : ∃ q, q ∉ B := by
      by_contra hcon
      push_neg at hcon
      have huniv : B = Finset.univ := Finset.eq_univ_of_forall hcon
      rw [huniv] at hBcard
      simp at hBcard
    obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
      by_contra hcon
      push_neg at hcon
      have huniv : C = Finset.univ := Finset.eq_univ_of_forall hcon
      rw [huniv] at hCcard
      simp at hCcard
    refine ⟨⟨q, ?_⟩, ⟨p, ?_⟩⟩
    · intro p'
      by_contra hmem
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, p', hmem⟩)
    · intro q'
      by_contra hmem
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, q', hmem⟩)
  · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    have hqB : q ∉ B := by
      intro hmem
      obtain ⟨-, p', hp'⟩ := Finset.mem_filter.mp hmem
      exact hp' (hq p')
    have hpC : p ∉ C := by
      intro hmem
      obtain ⟨-, q', hq'⟩ := Finset.mem_filter.mp hmem
      exact hq' (hp q')
    have hBcard : B.card < n := by
      have hsub : B ⊆ Finset.univ.erase q := by
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun he => hqB (he ▸ hx), Finset.mem_univ x⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ q)] at hle
      simp at hle
      omega
    have hCcard : C.card < n := by
      have hsub : C ⊆ Finset.univ.erase p := by
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun he => hpC (he ▸ hx), Finset.mem_univ x⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ p)] at hle
      simp at hle
      omega
    have hA : Sᶜ.card < n * n := by
      have hmem : (p, q) ∈ S := hp q
      have hcard : Sᶜ.card + S.card = n * n := by
        rw [Finset.card_compl]
        have hle : S.card ≤ n * n := by
          have h := Finset.card_le_univ S
          simpa [Fintype.card_prod] using h
        simp [Fintype.card_prod]
        omega
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨(p, q), hmem⟩
      omega
    exact max_lt (max_lt hA ((Nat.mul_lt_mul_left hn).mpr hBcard))
      ((Nat.mul_lt_mul_left hn).mpr hCcard)

/-- The profile attains the ceiling iff no column is fully killed or
no row is fully killed (the negation of containing a cross). -/
theorem flatteningProfile_coordProj_eq_sq_iff {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj S) = n * n ↔
      (∀ q, ∃ p, (p, q) ∉ S) ∨ (∀ p, ∃ q, (p, q) ∉ S) := by
  have hle := flatteningProfile_le_sq (K := K) (coordProj S)
  constructor
  · intro heq
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ := hcon
    have hlt := (flatteningProfile_coordProj_lt_sq_iff (K := K) hn S).mpr
      ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    omega
  · intro h
    by_contra hne
    have hlt : flatteningProfile (K := K) (coordProj S) < n * n :=
      lt_of_le_of_ne hle hne
    obtain ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ :=
      (flatteningProfile_coordProj_lt_sq_iff (K := K) hn S).mp hlt
    rcases h with h | h
    · obtain ⟨p', hp'⟩ := h q
      exact hp' (hq p')
    · obtain ⟨q', hq'⟩ := h p
      exact hq' (hp q')

/-- Killing fewer than `n` coordinates never drops the flattening
bound: the profile stays at the ceiling `n * n`. -/
theorem flatteningProfile_coordProj_eq_sq_of_card_lt {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (hn : 0 < n)
    {S : Finset (Fin n × Fin n)} (hS : S.card < n) :
    flatteningProfile (K := K) (coordProj S) = n * n := by
  apply (flatteningProfile_coordProj_eq_sq_iff (K := K) hn S).mpr
  left
  intro q
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.univ.image (fun p : Fin n => (p, q)) ⊆ S := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact hcon p
  have hcard : (Finset.univ.image (fun p : Fin n => (p, q))).card = n := by
    have hinj : Function.Injective (fun p : Fin n => (p, q)) :=
      fun a b hab => congrArg Prod.fst hab
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle := Finset.card_le_card hsub
  omega

/-! ## How far below the ceiling does a cross drop the profile?

The previous section characterised *whether* the coordinate profile
drops below `n * n`.  This section quantifies the drop: once `S`
contains a cross (a full row and a full column), the profile is at
most `n * (n - 1)` — the drop is at least `n`, not merely positive —
and this is sharp, attained by killing exactly one cross.  For
`n = 3`: a coordinate substitution either leaves the flattening
bound at `9`, or drops it to at most `6`; there is no coordinate
substitution with profile `7` or `8`.  The flattening bound for a
coordinate-substituted tensor jumps over the values just below the
ceiling. -/

/-- **A cross drops the profile by at least `n`**: if `S` contains a
full column and a full row, the profile is at most `n * (n - 1)`. -/
theorem flatteningProfile_coordProj_le_of_cross {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] {S : Finset (Fin n × Fin n)}
    (hq : ∃ q, ∀ p, (p, q) ∈ S) (hp : ∃ p, ∀ q, (p, q) ∈ S) :
    flatteningProfile (K := K) (coordProj S) ≤ n * (n - 1) := by
  obtain ⟨q, hq⟩ := hq
  obtain ⟨p, hp⟩ := hp
  rw [flatteningProfile_coordProj]
  set B := Finset.univ.filter (fun q' => ∃ p', (p', q') ∉ S) with hB
  set C := Finset.univ.filter (fun p' => ∃ q', (p', q') ∉ S) with hC
  have hBcard : B.card ≤ n - 1 := by
    have hsub : B ⊆ Finset.univ.erase q := by
      intro x hx
      obtain ⟨-, p', hp'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr
        ⟨fun he => hp' (he ▸ hq p'), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ q)] at hle
    simpa using hle
  have hCcard : C.card ≤ n - 1 := by
    have hsub : C ⊆ Finset.univ.erase p := by
      intro x hx
      obtain ⟨-, q', hq'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr
        ⟨fun he => hq' (he ▸ hp q'), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ p)] at hle
    simpa using hle
  have hA : Sᶜ.card ≤ n * (n - 1) := by
    have hsub : Sᶜ ⊆ (Finset.univ.erase p) ×ˢ (Finset.univ.erase q) := by
      intro x hx
      have hxS : x ∉ S := Finset.mem_compl.mp hx
      have h1 : x.1 ≠ p := fun he => hxS (by
        have hmem := hp x.2
        rw [← he] at hmem
        exact hmem)
      have h2 : x.2 ≠ q := fun he => hxS (by
        have hmem := hq x.1
        rw [← he] at hmem
        exact hmem)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ x.1⟩,
         Finset.mem_erase.mpr ⟨h2, Finset.mem_univ x.2⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_erase_of_mem (Finset.mem_univ q)] at hle
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact le_trans hle (Nat.mul_le_mul (Nat.sub_le n 1) le_rfl)
  exact max_le (max_le hA (Nat.mul_le_mul_left n hBcard))
    (Nat.mul_le_mul_left n hCcard)

/-- **Sharpness**: killing exactly one cross (row `p` together with
column `q`, nothing else) gives profile exactly `n * (n - 1)`, for
`n ≥ 2`.  So the bound above is attained, and the first drop below
the ceiling lands exactly at `n * (n - 1)`. -/
theorem flatteningProfile_coordProj_cross {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (hn : 2 ≤ n) (p q : Fin n) :
    flatteningProfile (K := K)
        (coordProj (Finset.univ.filter
          (fun x : Fin n × Fin n => x.1 = p ∨ x.2 = q))) =
      n * (n - 1) := by
  set S := Finset.univ.filter
    (fun x : Fin n × Fin n => x.1 = p ∨ x.2 = q) with hS
  have hupper : flatteningProfile (K := K) (coordProj S) ≤
      n * (n - 1) := by
    apply flatteningProfile_coordProj_le_of_cross
    · exact ⟨q, fun p' => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    · exact ⟨p, fun q' => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  have hlower : n * (n - 1) ≤
      flatteningProfile (K := K) (coordProj S) := by
    rw [flatteningProfile_coordProj]
    obtain ⟨p', hp'⟩ : ∃ p' : Fin n, p' ≠ p := by
      have hcard : 1 < Fintype.card (Fin n) := by
        simp only [Fintype.card_fin]; omega
      exact Fintype.exists_ne_of_one_lt_card hcard p
    have hsub : Finset.univ.erase q ⊆
        Finset.univ.filter (fun q' => ∃ p'', (p'', q') ∉ S) := by
      intro q' hq'
      have hq'ne : q' ≠ q := (Finset.mem_erase.mp hq').1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ q', p', ?_⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or]
      exact ⟨hp', hq'ne⟩
    have hcard : n - 1 ≤
        (Finset.univ.filter (fun q' => ∃ p'', (p'', q') ∉ S)).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ q)] at hle
      simpa using hle
    exact le_trans (Nat.mul_le_mul_left n hcard)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  exact le_antisymm hupper hlower

/-- The `n = 3` case: killing exactly one cross leaves flattening
profile exactly `6`.  Together with
`flatteningProfile_coordProj_lt_sq_iff` and
`flatteningProfile_coordProj_le_of_cross`, a coordinate substitution
of `⟨3,3,3⟩` has profile `9` or at most `6` — never `7` or `8`. -/
theorem flatteningProfile_coordProj_cross_three {K : Type*}
    [CommRing K] [Nontrivial K] (p q : Fin 3) :
    flatteningProfile (K := K)
        (coordProj (Finset.univ.filter
          (fun x : Fin 3 × Fin 3 => x.1 = p ∨ x.2 = q))) = 6 :=
  flatteningProfile_coordProj_cross (by norm_num) p q

/-! ## Several full rows and columns

The cross bound above is the `k = 1` case of a general statement:
if the killed set contains at least `k` full rows and at least `k`
full columns, the profile is at most `n * (n - k)`, and killing
exactly `k` rows together with `k` columns attains it (for `k < n`).
So the coordinate profile can only land on the values
`n * n, n * (n - 1), n * (n - 2), ...` at its successive drops
below the ceiling, as far as full rows/columns force it down. -/

/-- **Generalised cross bound**: if `S` contains every row in `P`
and every column in `Q`, with `k ≤ |P|` and `k ≤ |Q|`, then the
coordinate profile is at most `n * (n - k)`. -/
theorem flatteningProfile_coordProj_le_of_full_rows_cols
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {S : Finset (Fin n × Fin n)} {P Q : Finset (Fin n)}
    (hPcard : k ≤ P.card) (hQcard : k ≤ Q.card)
    (hP : ∀ p ∈ P, ∀ q, (p, q) ∈ S)
    (hQ : ∀ q ∈ Q, ∀ p, (p, q) ∈ S) :
    flatteningProfile (K := K) (coordProj S) ≤ n * (n - k) := by
  rw [flatteningProfile_coordProj]
  set B := Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) with hB
  set C := Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S) with hC
  have hPn : P.card ≤ n := by
    have h := Finset.card_le_univ P
    simpa using h
  have hQn : Q.card ≤ n := by
    have h := Finset.card_le_univ Q
    simpa using h
  have hBcard : B.card ≤ n - k := by
    have hsub : B ⊆ Qᶜ := by
      intro x hx
      obtain ⟨-, p, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_compl.mpr
        (fun hxQ => hp (hQ x hxQ p))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl] at hle
    simp only [Fintype.card_fin] at hle
    omega
  have hCcard : C.card ≤ n - k := by
    have hsub : C ⊆ Pᶜ := by
      intro x hx
      obtain ⟨-, q, hq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_compl.mpr
        (fun hxP => hq (hP x hxP q))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl] at hle
    simp only [Fintype.card_fin] at hle
    omega
  have hA : Sᶜ.card ≤ n * (n - k) := by
    have hsub : Sᶜ ⊆ Pᶜ ×ˢ Qᶜ := by
      intro x hx
      have hxS : x ∉ S := Finset.mem_compl.mp hx
      have h1 : x.1 ∉ P := fun hmem => hxS (hP x.1 hmem x.2)
      have h2 : x.2 ∉ Q := fun hmem => hxS (hQ x.2 hmem x.1)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_compl.mpr h1, Finset.mem_compl.mpr h2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product] at hle
    have hPc : Pᶜ.card = n - P.card := by
      rw [Finset.card_compl]; simp
    have hQc : Qᶜ.card = n - Q.card := by
      rw [Finset.card_compl]; simp
    rw [hPc, hQc] at hle
    exact le_trans hle
      (Nat.mul_le_mul (by omega) (by omega))
  exact max_le (max_le hA (Nat.mul_le_mul_left n hBcard))
    (Nat.mul_le_mul_left n hCcard)

/-- **Sharpness**: killing exactly the rows in `P` together with
the columns in `Q`, where `|P| = |Q| = k < n`, gives profile
exactly `n * (n - k)`. -/
theorem flatteningProfile_coordProj_rows_cols
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {P Q : Finset (Fin n)} (hP : P.card = k) (hQ : Q.card = k)
    (hk : k < n) :
    flatteningProfile (K := K)
        (coordProj (Finset.univ.filter
          (fun x : Fin n × Fin n => x.1 ∈ P ∨ x.2 ∈ Q))) =
      n * (n - k) := by
  set S := Finset.univ.filter
    (fun x : Fin n × Fin n => x.1 ∈ P ∨ x.2 ∈ Q) with hS
  have hupper : flatteningProfile (K := K) (coordProj S) ≤
      n * (n - k) := by
    apply flatteningProfile_coordProj_le_of_full_rows_cols
      (P := P) (Q := Q)
    · omega
    · omega
    · intro p hp q
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl hp⟩
    · intro q hq p
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr hq⟩
  have hlower : n * (n - k) ≤
      flatteningProfile (K := K) (coordProj S) := by
    rw [flatteningProfile_coordProj]
    obtain ⟨p', hp'⟩ : ∃ p' : Fin n, p' ∉ P := by
      by_contra hcon
      push_neg at hcon
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ P :=
        fun x _ => hcon x
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hsub : Qᶜ ⊆
        Finset.univ.filter (fun q' => ∃ p'', (p'', q') ∉ S) := by
      intro q' hq'
      have hq'Q : q' ∉ Q := Finset.mem_compl.mp hq'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ q', p', ?_⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or]
      exact ⟨hp', hq'Q⟩
    have hcard : n - k ≤
        (Finset.univ.filter (fun q' => ∃ p'', (p'', q') ∉ S)).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_compl] at hle
      simp only [Fintype.card_fin] at hle
      omega
    exact le_trans (Nat.mul_le_mul_left n hcard)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  exact le_antisymm hupper hlower

/-- The `n = 3` gap, stated directly: a coordinate substitution
of `⟨3,3,3⟩` has flattening profile `9` or at most `6`. -/
theorem flatteningProfile_coordProj_three_eq_nine_or_le_six
    {K : Type*} [CommRing K] [Nontrivial K]
    (S : Finset (Fin 3 × Fin 3)) :
    flatteningProfile (K := K) (coordProj S) = 9 ∨
      flatteningProfile (K := K) (coordProj S) ≤ 6 := by
  by_cases h : flatteningProfile (K := K) (coordProj S) < 9
  · right
    obtain ⟨hq, hp⟩ :=
      (flatteningProfile_coordProj_lt_sq_iff (K := K)
        (by norm_num) S).mp h
    have hle := flatteningProfile_coordProj_le_of_cross
      (K := K) hq hp
    norm_num at hle ⊢
    omega
  · left
    have hle := flatteningProfile_le_sq (K := K) (coordProj S)
    norm_num at hle ⊢
    omega

/-- **Cost of dropping below the ceiling**: if the coordinate
profile is strictly below `n * n`, then at least `2 * n - 1`
coordinates were killed.  The killed set contains a full column
and a full row, which meet in one coordinate.  For `n = 3` this
says going below `9` costs at least `5` killed coordinates,
arranged as a cross. -/
theorem card_ge_of_flatteningProfile_coordProj_lt_sq
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] (hn : 0 < n)
    (S : Finset (Fin n × Fin n))
    (h : flatteningProfile (K := K) (coordProj S) < n * n) :
    2 * n - 1 ≤ S.card := by
  obtain ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ :=
    (flatteningProfile_coordProj_lt_sq_iff (K := K) hn S).mp h
  have hsub : (Finset.univ ×ˢ {q}) ∪ ({p} ×ˢ Finset.univ) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxq : x.2 = q :=
        Finset.mem_singleton.mp (Finset.mem_product.mp hx).2
      have hxeq : x = (x.1, q) := Prod.ext rfl hxq
      rw [hxeq]; exact hq x.1
    · have hxp : x.1 = p :=
        Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
      have hxeq : x = (p, x.2) := Prod.ext hxp rfl
      rw [hxeq]; exact hp x.2
  have hcard := Finset.card_le_card hsub
  have hunion :
      ((Finset.univ ×ˢ {q}) ∪ ({p} ×ˢ Finset.univ) :
        Finset (Fin n × Fin n)).card = 2 * n - 1 := by
    have h1 : (Finset.univ ×ˢ {q} : Finset (Fin n × Fin n)).card = n := by
      rw [Finset.card_product]; simp
    have h2 : ({p} ×ˢ Finset.univ : Finset (Fin n × Fin n)).card = n := by
      rw [Finset.card_product]; simp
    have hinter :
        ((Finset.univ ×ˢ {q}) ∩ ({p} ×ˢ Finset.univ) :
          Finset (Fin n × Fin n)) = {(p, q)} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        have hxq : x.2 = q :=
          Finset.mem_singleton.mp (Finset.mem_product.mp hx1).2
        have hxp : x.1 = p :=
          Finset.mem_singleton.mp (Finset.mem_product.mp hx2).1
        exact Finset.mem_singleton.mpr (Prod.ext hxp hxq)
      · intro hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_univ p, Finset.mem_singleton_self q⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_singleton_self p, Finset.mem_univ q⟩⟩
    have hsum :
        ((Finset.univ ×ˢ {q}) ∪ ({p} ×ˢ Finset.univ) :
          Finset (Fin n × Fin n)).card + 1 = n + n := by
      have hsum := Finset.card_union_add_card_inter
        (Finset.univ ×ˢ {q}) ({p} ×ˢ Finset.univ)
      rw [hinter, Finset.card_singleton, h1, h2] at hsum
      exact hsum
    omega
  rw [hunion] at hcard
  exact hcard

/-- The `n = 3` form: a coordinate substitution of `⟨3,3,3⟩`
whose flattening profile is below `9` kills at least `5`
coordinates. -/
theorem card_ge_five_of_flatteningProfile_coordProj_lt_nine
    {K : Type*} [CommRing K] [Nontrivial K]
    (S : Finset (Fin 3 × Fin 3))
    (h : flatteningProfile (K := K) (coordProj S) < 9) :
    5 ≤ S.card := by
  have h' := card_ge_of_flatteningProfile_coordProj_lt_sq
    (K := K) (by norm_num) S (by norm_num at h ⊢; exact h)
  norm_num at h'
  exact h'

/-- **Necessary and sufficient for a profile drop**: the coordinate
profile is at most `n * (n - k)` if and only if the killed set
contains at least `k` full rows and at least `k` full columns.
The forward direction is the converse of
`flatteningProfile_coordProj_le_of_full_rows_cols`: the full rows
and columns are exactly the complements of the non-full row/column
index sets appearing in the exact formula
`flatteningProfile_coordProj`.  So full rows/columns are not merely
one way to force the profile down — they are the only way. -/
theorem flatteningProfile_coordProj_le_iff_exists_full_rows_cols
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K] (hn : 0 < n)
    (hk : k ≤ n) (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj S) ≤ n * (n - k) ↔
      ∃ P Q : Finset (Fin n), k ≤ P.card ∧ k ≤ Q.card ∧
        (∀ p ∈ P, ∀ q, (p, q) ∈ S) ∧ (∀ q ∈ Q, ∀ p, (p, q) ∈ S) := by
  constructor
  · intro h
    rw [flatteningProfile_coordProj] at h
    set B := Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) with hB
    set C := Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S) with hC
    have hB' : n * B.card ≤ n * (n - k) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
    have hC' : n * C.card ≤ n * (n - k) :=
      le_trans (le_max_right _ _) h
    have hBcard : B.card ≤ n - k := Nat.le_of_mul_le_mul_left hB' hn
    have hCcard : C.card ≤ n - k := Nat.le_of_mul_le_mul_left hC' hn
    refine ⟨Cᶜ, Bᶜ, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    · rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    · intro p hp q
      by_contra hcon
      have hpC : p ∈ C := by
        rw [hC]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, q, hcon⟩
      exact (Finset.mem_compl.mp hp) hpC
    · intro q hq p
      by_contra hcon
      have hqB : q ∈ B := by
        rw [hB]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, p, hcon⟩
      exact (Finset.mem_compl.mp hq) hqB
  · rintro ⟨P, Q, hP, hQ, hPS, hQS⟩
    exact flatteningProfile_coordProj_le_of_full_rows_cols hP hQ hPS hQS

/-- **Generalised cost of a profile drop**: if the coordinate
profile is at most `n * (n - k)`, then at least `k * n + k * (n - k)`
coordinates were killed — `k` full rows and `k` full columns,
overlapping in a `k × k` block.  This generalises
`card_ge_of_flatteningProfile_coordProj_lt_sq` (the case `k = 1`,
cost `2 * n - 1`) to every rung of the ladder
`n * n, n * (n - 1), n * (n - 2), ...`. -/
theorem card_ge_of_flatteningProfile_coordProj_le
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K] (hn : 0 < n)
    (hk : k ≤ n) (S : Finset (Fin n × Fin n))
    (h : flatteningProfile (K := K) (coordProj S) ≤ n * (n - k)) :
    k * n + k * (n - k) ≤ S.card := by
  obtain ⟨P, Q, hP, hQ, hPS, hQS⟩ :=
    (flatteningProfile_coordProj_le_iff_exists_full_rows_cols
      hn hk S).mp h
  obtain ⟨P', hP'P, hP'card⟩ := Finset.exists_subset_card_eq hP
  obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq hQ
  have hsub : (P' ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Q') ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hPS x.1 (hP'P (Finset.mem_product.mp hx).1) x.2
    · exact hQS x.2 (hQ'Q (Finset.mem_product.mp hx).2) x.1
  have hinter :
      (P' ×ˢ Finset.univ) ∩ (Finset.univ ×ˢ Q') = P' ×ˢ Q' := by
    ext ⟨a, b⟩
    simp [Finset.mem_product]
  have hcard := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter
    (P' ×ˢ Finset.univ) (Finset.univ ×ˢ Q')
  rw [hinter, Finset.card_product, Finset.card_product,
    Finset.card_product, hP'card, hQ'card] at hsum
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hmul : k * (n - k) + k * k = k * n := by
    rw [← mul_add, Nat.sub_add_cancel hk]
  have hcomm : n * k = k * n := Nat.mul_comm n k
  omega

/-- The `n = 3`, `k = 2` rung: a coordinate substitution of
`⟨3,3,3⟩` whose flattening profile is at most `3` kills at least
`8` of the `9` coordinates. -/
theorem card_ge_eight_of_flatteningProfile_coordProj_le_three
    {K : Type*} [CommRing K] [Nontrivial K]
    (S : Finset (Fin 3 × Fin 3))
    (h : flatteningProfile (K := K) (coordProj S) ≤ 3) :
    8 ≤ S.card := by
  have h' := card_ge_of_flatteningProfile_coordProj_le
    (K := K) (k := 2) (by norm_num) (by norm_num) S (by simpa using h)
  norm_num at h'
  exact h'

/-! ## The coordinate profile simplifies: the first flattening never wins

In the exact formula `flatteningProfile_coordProj` the first term
`|Sᶜ|` looks like it could dominate.  It never does: a surviving
coordinate `(p, q) ∉ S` witnesses that row `p` and column `q` are
both non-full, so `Sᶜ` is contained in the product of the non-full
rows and the non-full columns, giving
`|Sᶜ| ≤ #{non-full rows} · #{non-full columns}
      ≤ n · max(#{non-full columns}, #{non-full rows})`.
Hence the coordinate profile is exactly
`n · max(#{non-full columns}, #{non-full rows})` — always a
multiple of `n`, taking only the values `0, n, 2n, …, n²`.  For
`n = 3` the only possible values are `0, 3, 6, 9`; the gaps found
earlier (no `7` or `8`) are part of this rigid ladder. -/

/-- **Simplified coordinate formula**: the profile of `coordProj S`
is `n * max(#{non-full columns}, #{non-full rows})`.  The
first-flattening term `|Sᶜ|` in `flatteningProfile_coordProj` is
always dominated, since `Sᶜ` sits inside the product of the
non-full rows and columns. -/
theorem flatteningProfile_coordProj_eq {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj S) =
      n * max (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
        (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card := by
  rw [flatteningProfile_coordProj]
  set B := Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) with hB
  set C := Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S) with hC
  have hsub : Sᶜ ⊆ C ×ˢ B := by
    intro x hx
    have hxS : x ∉ S := Finset.mem_compl.mp hx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2, by
          simpa using hxS⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ x.2, x.1, by
          simpa using hxS⟩⟩
  have hcard : Sᶜ.card ≤ C.card * B.card := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_product] at h
  have hBn : B.card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun q => ∃ p, (p, q) ∉ S) Finset.univ)
    simpa [hB] using h
  have hCn : C.card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun p => ∃ q, (p, q) ∉ S) Finset.univ)
    simpa [hC] using h
  have hdom : Sᶜ.card ≤ n * max B.card C.card := by
    rcases le_total B.card C.card with h | h
    · rw [max_eq_right h]
      exact le_trans hcard
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hBn)
    · rw [max_eq_left h]
      exact le_trans hcard (Nat.mul_le_mul_right _ hCn)
  apply le_antisymm
  · apply max_le _ (Nat.mul_le_mul_left n (le_max_right _ _))
    exact max_le hdom (Nat.mul_le_mul_left n (le_max_left _ _))
  · rw [mul_max]
    exact max_le
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _)

/-- The coordinate profile is always a multiple of `n`. -/
theorem dvd_flatteningProfile_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    n ∣ flatteningProfile (K := K) (coordProj S) := by
  rw [flatteningProfile_coordProj_eq]
  exact Dvd.intro _ rfl

/-- For `⟨3,3,3⟩` a coordinate substitution's flattening profile
takes only the four values `0, 3, 6, 9` — the ladder has no other
rungs. -/
theorem flatteningProfile_coordProj_three_mem {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin 3 × Fin 3)) :
    flatteningProfile (K := K) (coordProj S) ∈
      ({0, 3, 6, 9} : Finset ℕ) := by
  rw [flatteningProfile_coordProj_eq]
  have hB : (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card ≤ 3 := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun q => ∃ p, (p, q) ∉ S) Finset.univ)
    simpa using h
  have hC : (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card ≤ 3 := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun p => ∃ q, (p, q) ∉ S) Finset.univ)
    simpa using h
  have hmax : max
      (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
      (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card ≤ 3 :=
    max_le hB hC
  interval_cases h : max
      (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
      (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card <;> simp [h]

/-! ## The ladder, its bottom rung, and the explicit capacity bound

The simplified formula says the coordinate profile is
`n * max(#{non-full columns}, #{non-full rows})`.  Three immediate
consequences worth naming: the profile always sits on the ladder
`0, n, 2n, …, n²` (some `k ≤ n` with profile `= n * k`); the bottom
rung `0` is reached only by killing every coordinate; and the
capacity bound for a coordinate substitution can be stated with the
explicit profile value, with no probe sets left in the statement. -/

/-- **The ladder**: a coordinate profile is `n * k` for some
`k ≤ n`. -/
theorem exists_flatteningProfile_coordProj_eq_mul {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    ∃ k ≤ n, flatteningProfile (K := K) (coordProj S) = n * k := by
  rw [flatteningProfile_coordProj_eq]
  refine ⟨max (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
    (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card, ?_, rfl⟩
  apply max_le
  · have h := Finset.card_le_card
      (Finset.filter_subset (fun q => ∃ p, (p, q) ∉ S) Finset.univ)
    simpa using h
  · have h := Finset.card_le_card
      (Finset.filter_subset (fun p => ∃ q, (p, q) ∉ S) Finset.univ)
    simpa using h

/-- **Bottom rung**: for `n > 0` the coordinate profile is `0` if and
only if every coordinate is killed.  Killing anything less leaves a
non-full row and column, hence a positive profile. -/
theorem flatteningProfile_coordProj_eq_zero_iff {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj S) = 0 ↔ S = Finset.univ := by
  rw [flatteningProfile_coordProj_eq]
  constructor
  · intro h
    have hmax : max (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
        (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card = 0 := by
      rcases Nat.eq_zero_or_pos (max
          (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
          (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card) with h0 | hpos
      · exact h0
      · exact absurd h (Nat.ne_of_gt (Nat.mul_pos hn hpos))
    have hB : (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) (le_of_eq hmax))
    apply Finset.eq_univ_of_forall
    rintro ⟨p, q⟩
    by_contra hcon
    have hq : q ∈ Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, p, hcon⟩
    rw [Finset.card_eq_zero] at hB
    rw [hB] at hq
    exact Finset.not_mem_empty q hq
  · intro h
    subst h
    simp

/-- **Explicit coordinate capacity bound**: in any decomposition of
`⟨n,n,n⟩` over a field, the terms whose first factor is supported on
`S`, plus `n * max(#{non-full columns}, #{non-full rows})`, number at
most `r`.  This is `flatteningProfile_add_card_le` with the profile
of `coordProj S` evaluated by `flatteningProfile_coordProj_eq`, so
the statement mentions only `S` and the decomposition. -/
theorem mul_max_add_card_le_of_coord_substitution {n r : ℕ} {K : Type*}
    [Field K] (S : Finset (Fin n × Fin n))
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0) :
    n * max (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
        (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card
      + J.card ≤ r := by
  have h := flatteningProfile_add_card_le (P := coordProj S) ha J
    (fun i hi p q => coordProj_kills_supported S (hJ i hi) p q)
  rwa [flatteningProfile_coordProj_eq] at h

/-! ## Every rung of the ladder is attained

The ladder theorem says a coordinate profile is `n * k` for some
`k ≤ n`.  The converse also holds: every rung occurs.  For `k > 0`,
killing `n - k` full rows together with `n - k` full columns gives
profile `n * (n - (n - k)) = n * k` by the sharpness theorem
`flatteningProfile_coordProj_rows_cols`; for `k = 0`, killing every
coordinate gives profile `0`.  So the set of coordinate profiles is
exactly `{0, n, 2n, …, n²}` — for `n = 3`, exactly `{0, 3, 6, 9}`,
with no rung empty. -/

/-- **Every rung is attained**: for every `k ≤ n` there is a
coordinate set `S` whose flattening profile is exactly `n * k`. -/
theorem exists_flatteningProfile_coordProj_eq_mul_of_le
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K] (hk : k ≤ n) :
    ∃ S : Finset (Fin n × Fin n),
      flatteningProfile (K := K) (coordProj S) = n * k := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · refine ⟨Finset.univ, ?_⟩
    rw [flatteningProfile_coordProj_univ, hk0, Nat.mul_zero]
  · obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := n - k) (by simp)
    refine ⟨Finset.univ.filter
      (fun x : Fin n × Fin n => x.1 ∈ P ∨ x.2 ∈ P), ?_⟩
    rw [flatteningProfile_coordProj_rows_cols hP hP (by omega)]
    congr 1
    omega

/-- For `⟨3,3,3⟩` every value allowed by
`flatteningProfile_coordProj_three_mem` actually occurs: each of
`0, 3, 6, 9` is the profile of some coordinate substitution. -/
theorem forall_mem_exists_flatteningProfile_coordProj_three
    {K : Type*} [CommRing K] [Nontrivial K] {v : ℕ}
    (hv : v ∈ ({0, 3, 6, 9} : Finset ℕ)) :
    ∃ S : Finset (Fin 3 × Fin 3),
      flatteningProfile (K := K) (coordProj S) = v := by
  fin_cases hv
  · simpa using exists_flatteningProfile_coordProj_eq_mul_of_le
      (K := K) (n := 3) (k := 0) (by norm_num)
  · simpa using exists_flatteningProfile_coordProj_eq_mul_of_le
      (K := K) (n := 3) (k := 1) (by norm_num)
  · simpa using exists_flatteningProfile_coordProj_eq_mul_of_le
      (K := K) (n := 3) (k := 2) (by norm_num)
  · simpa using exists_flatteningProfile_coordProj_eq_mul_of_le
      (K := K) (n := 3) (k := 3) (by norm_num)

/-! ## Transpose symmetry and the exact set of coordinate profiles

The simplified formula
`n * max(#{non-full columns}, #{non-full rows})` is symmetric in
rows and columns, so transposing the killed set does not change the
profile: killing the transpose of `S` certifies exactly as much as
killing `S`.  Together with the ladder and its attainment, this
also pins down the set of coordinate profiles exactly: it is
`{n * k | k ≤ n}`, with no value missing and none extra. -/

/-- **Transpose symmetry**: the coordinate profile of the transposed
killed set `S.image Prod.swap` equals that of `S`, since transposing
swaps the non-full rows and columns in
`flatteningProfile_coordProj_eq`. -/
theorem flatteningProfile_coordProj_image_swap {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K) (coordProj (S.image Prod.swap)) =
      flatteningProfile (K := K) (coordProj S) := by
  rw [flatteningProfile_coordProj_eq, flatteningProfile_coordProj_eq,
    max_comm]
  congr 2
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      intro hmem
      exact hp (Finset.mem_image.mpr ⟨(p, q), hmem, rfl⟩)
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      intro hmem
      obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hmem
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.swap] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hx
      exact hp hxS
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      intro hmem
      exact hq (Finset.mem_image.mpr ⟨(p, q), hmem, rfl⟩)
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      intro hmem
      obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hmem
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.swap] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hx
      exact hq hxS

/-- **The exact set of coordinate profiles**: a natural number is
the flattening profile of some coordinate substitution if and only
if it is `n * k` for some `k ≤ n`.  This packages the ladder
(`exists_flatteningProfile_coordProj_eq_mul`) and the attainment of
every rung (`exists_flatteningProfile_coordProj_eq_mul_of_le`) into
one statement. -/
theorem mem_setOf_flatteningProfile_coordProj_iff {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] {v : ℕ} :
    (∃ S : Finset (Fin n × Fin n),
        flatteningProfile (K := K) (coordProj S) = v) ↔
      ∃ k ≤ n, v = n * k := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨k, hk, h⟩ := exists_flatteningProfile_coordProj_eq_mul (K := K) S
    exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, rfl⟩
    exact exists_flatteningProfile_coordProj_eq_mul_of_le (K := K) hk

/-! ## Permutation (relabeling) substitutions

The endpoints above are `idTransform` (profile `n * n`) and the zero
transform (profile `0`).  A first genuinely non-diagonal family
attaining the ceiling is given by *permutations* of the first-factor
coordinates: relabeling the coordinates before substituting kills
nothing, so every flattening probe survives.  This needs a check for
the second and third flattenings, whose probes have a specific row
structure: a general permutation of `Fin n × Fin n` does not preserve
rows or columns, yet the probes still exist, because surjectivity of
`σ` lets one choose the probe's first-factor index to be
`σ⁻¹ (t, r₀)` for any prescribed target `(t, r₀)`.  So all three
probe sets of a permutation transform are full and its profile is
exactly `n * n`, over any commutative ring (no nontriviality needed:
the probes are exhibited, not read off from `1 ≠ 0`).

Relabeling *after* a coordinate substitution also changes nothing:
the profile of `composeTransform (permTransform σ) (coordProj S)`
equals that of `coordProj S`.  The second and third probe sets are
literally the same sets (a column, resp. row, admits a probe iff it
is not fully killed, the probe being pulled back along `σ`), and
the first probe set is the relabeled surviving set, of the same
cardinality.  In other words the flattening profile is invariant
under relabeling the output coordinates of a substitution — as it
must be, since relabeling is an isomorphism of the first factor —
while relabeling *before* killing coordinates (the other order of
composition) genuinely changes which coordinates die and is not
invariant. -/

/-- The first-factor transform that relabels coordinates by a
permutation `σ` of `Fin n × Fin n`: output coordinate `x` reads
input coordinate `σ x`.  With the convention `P x x'` (output `x`,
input `x'`) used by `idTransform` and `coordProj`, this is
`fun x x' => if x' = σ x then 1 else 0`. -/
def permTransform {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n)) :
    (Fin n × Fin n) → (Fin n × Fin n) → K :=
  fun x x' => if x' = σ x then 1 else 0

theorem permTransform_apply {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n)) (x x' : Fin n × Fin n) :
    permTransform σ x x' = if x' = σ x then (1 : K) else 0 :=
  rfl

/-- The identity permutation is no substitution. -/
theorem permTransform_one {n : ℕ} {K : Type*} [CommRing K] :
    permTransform (K := K) (1 : Equiv.Perm (Fin n × Fin n)) =
      idTransform (n := n) := by
  funext x x'
  by_cases h : x' = x
  · simp [permTransform, idTransform, h]
  · have h' : x ≠ x' := fun he => h he.symm
    simp [permTransform, idTransform, h, h']

/-- Permutation transforms compose as permutations do: substituting
by `τ` and then relabeling by `σ` (in the `composeTransform`
convention, `composeTransform P₂ P₁` applies `P₁` first) is the
single relabeling `σ.trans τ`, since output `x` then reads input
`τ (σ x)`. -/
theorem composeTransform_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ τ : Equiv.Perm (Fin n × Fin n)) :
    composeTransform (permTransform (K := K) σ)
        (permTransform (K := K) τ) =
      permTransform (K := K) (σ.trans τ) := by
  funext x x'
  unfold composeTransform
  rw [Finset.sum_eq_single (σ x)]
  · simp [permTransform, Equiv.trans_apply]
  · intro y _ hy
    simp [permTransform, hy]
  · simp

/-- Every first-factor coordinate admits a probe for a permutation
transform: the column `σ (p₀, q₀)` isolates `(p₀, q₀)`, by
injectivity of `σ`. -/
theorem firstFlatteningProbeSet_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n)) :
    firstFlatteningProbeSet (K := K) (permTransform σ) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨p₀, q₀⟩
  refine mem_firstFlatteningProbeSet.mpr
    ⟨(σ (p₀, q₀)).1, (σ (p₀, q₀)).2, fun p q => ?_⟩
  rw [Prod.mk.eta]
  by_cases h : (p, q) = (p₀, q₀)
  · rw [h]
    simp [permTransform]
  · have hne : σ (p₀, q₀) ≠ σ (p, q) :=
      fun he => h (σ.injective he).symm
    simp [permTransform, h, hne]

/-- Every second-factor row index admits a probe for a permutation
transform, even though `σ` need not preserve rows: surjectivity
supplies a first-factor index `(p, q) = σ⁻¹ (r₀, r₀)` whose image
has second component `r₀`, and probing at `t = r₀` then reads off
the indicator of `r₀`. -/
theorem secondFlatteningProbeSet_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n)) :
    secondFlatteningProbeSet (K := K) (permTransform σ) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro r₀
  refine mem_secondFlatteningProbeSet.mpr
    ⟨(σ.symm (r₀, r₀)).1, (σ.symm (r₀, r₀)).2, r₀, fun r' => ?_⟩
  rw [Prod.mk.eta]
  have hσ : σ (σ.symm (r₀, r₀)) = (r₀, r₀) := σ.apply_symm_apply _
  by_cases h : r' = r₀
  · subst h
    simp [permTransform, hσ]
  · have hne : (r₀, r') ≠ (r₀, r₀) :=
      fun he => h (Prod.ext_iff.mp he).2
    simp [permTransform, h, hσ, hne]

/-- Every third-factor row index admits a probe for a permutation
transform: symmetrically, `(p, q) = σ⁻¹ (t₀, t₀)` probed at
`r' = t₀` reads off the indicator of `t₀`. -/
theorem thirdFlatteningProbeSet_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n)) :
    thirdFlatteningProbeSet (K := K) (permTransform σ) =
      Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro t₀
  refine mem_thirdFlatteningProbeSet.mpr
    ⟨(σ.symm (t₀, t₀)).1, (σ.symm (t₀, t₀)).2, t₀, fun t => ?_⟩
  rw [Prod.mk.eta]
  have hσ : σ (σ.symm (t₀, t₀)) = (t₀, t₀) := σ.apply_symm_apply _
  by_cases h : t = t₀
  · subst h
    simp [permTransform, hσ]
  · have hne : (t, t₀) ≠ (t₀, t₀) :=
      fun he => h (Prod.ext_iff.mp he).1
    simp [permTransform, h, hσ, hne]

/-- **Relabeling attains the ceiling**: the flattening profile of
any permutation transform is exactly `n * n`, like
`idTransform` — permuting the first-factor coordinates loses no
flattening information, over any commutative ring. -/
theorem flatteningProfile_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n)) :
    flatteningProfile (K := K) (permTransform σ) = n * n := by
  unfold flatteningProfile
  rw [firstFlatteningProbeSet_permTransform,
    secondFlatteningProbeSet_permTransform,
    thirdFlatteningProbeSet_permTransform]
  simp [Fintype.card_prod]

/-- The second flattening survives a permutation substitution
intact. -/
theorem secondFlatteningSurvives_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n)) :
    SecondFlatteningSurvives (K := K) (permTransform σ) := by
  intro r₀
  have h : r₀ ∈ secondFlatteningProbeSet (K := K) (permTransform σ) := by
    rw [secondFlatteningProbeSet_permTransform]
    exact Finset.mem_univ r₀
  exact mem_secondFlatteningProbeSet.mp h

/-- The third flattening survives a permutation substitution
intact. -/
theorem thirdFlatteningSurvives_permTransform {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n)) :
    ThirdFlatteningSurvives (K := K) (permTransform σ) := by
  intro t₀
  have h : t₀ ∈ thirdFlatteningProbeSet (K := K) (permTransform σ) := by
    rw [thirdFlatteningProbeSet_permTransform]
    exact Finset.mem_univ t₀
  exact mem_thirdFlatteningProbeSet.mp h

/-- Capacity bound for a permutation substitution: terms whose
first factors a relabeling kills (which forces those first factors
to be zero, since relabeling is an isomorphism) plus `n * n` number
at most `r` — the same bound as no substitution, as it should be. -/
theorem sq_add_card_le_of_permTransform_substitution {n r : ℕ}
    {K : Type*} [Field K] (σ : Equiv.Perm (Fin n × Fin n))
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q,
      ∑ x', permTransform σ (p, q) x' * a i x'.1 x'.2 = 0) :
    n * n + J.card ≤ r :=
  sq_add_card_le_of_linProj_substitution_of_second_flattening_survives
    (secondFlatteningSurvives_permTransform σ) ha J hJ

/-! ### Relabeling after killing coordinates

Composing a coordinate substitution with a relabeling of its output
coordinates: `composeTransform (permTransform σ) (coordProj S)`
first kills `S`, then relabels.  Its profile equals that of
`coordProj S`. -/

/-- Pointwise form of relabeling after a coordinate substitution:
output `x` reads input `σ x`, provided `σ x` was not killed. -/
theorem composeTransform_permTransform_coordProj_apply {n : ℕ}
    {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n × Fin n))
    (S : Finset (Fin n × Fin n)) (x x' : Fin n × Fin n) :
    composeTransform (permTransform σ) (coordProj S) x x' =
      if x' = σ x ∧ σ x ∉ S then (1 : K) else 0 := by
  unfold composeTransform
  rw [Finset.sum_eq_single (σ x)]
  · by_cases h : x' = σ x ∧ σ x ∉ S
    · have h' : σ x = x' ∧ σ x ∉ S := ⟨h.1.symm, h.2⟩
      simp only [permTransform, coordProj]
      rw [if_pos h', if_pos h]
      simp
    · have h' : ¬ (σ x = x' ∧ σ x ∉ S) :=
        fun hc => h ⟨hc.1.symm, hc.2⟩
      simp only [permTransform, coordProj]
      rw [if_neg h', if_neg h]
      simp
  · intro y _ hy
    simp [permTransform, hy]
  · simp

/-- The first probe set of relabeling after killing `S` is the
relabeled surviving set `σ⁻¹ '' Sᶜ`. -/
theorem firstFlatteningProbeSet_composeTransform_permTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    firstFlatteningProbeSet (K := K)
        (composeTransform (permTransform σ) (coordProj S)) =
      Sᶜ.image σ.symm := by
  apply Finset.Subset.antisymm
  · rintro ⟨p₀, q₀⟩ hpq
    obtain ⟨t, r', h⟩ := mem_firstFlatteningProbeSet.mp hpq
    have h1 := h p₀ q₀
    rw [if_pos rfl,
      composeTransform_permTransform_coordProj_apply] at h1
    by_cases hc : (t, r') = σ (p₀, q₀) ∧ σ (p₀, q₀) ∉ S
    · exact Finset.mem_image.mpr
        ⟨σ (p₀, q₀), Finset.mem_compl.mpr hc.2,
          σ.symm_apply_apply _⟩
    · rw [if_neg hc] at h1
      exact absurd h1.symm one_ne_zero
  · intro x hx
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx
    have hy : y ∉ S := Finset.mem_compl.mp hyS
    refine mem_firstFlatteningProbeSet.mpr ⟨y.1, y.2, fun p q => ?_⟩
    rw [Prod.mk.eta, composeTransform_permTransform_coordProj_apply]
    by_cases h : (p, q) = σ.symm y
    · have hσ : σ (p, q) = y := by
        rw [h]
        exact σ.apply_symm_apply y
      simp [h, hσ, hy]
    · have hne : ¬ (y = σ (p, q) ∧ σ (p, q) ∉ S) := by
        rintro ⟨h1, -⟩
        have h2 : σ.symm y = (p, q) := by
          rw [h1]
          exact σ.symm_apply_apply _
        exact h h2.symm
      simp [h, hne]

/-- Hence the first probe set keeps the cardinality `|Sᶜ|` of the
unrelabeled substitution. -/
theorem card_firstFlatteningProbeSet_composeTransform_permTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    (firstFlatteningProbeSet (K := K)
      (composeTransform (permTransform σ) (coordProj S))).card =
      Sᶜ.card := by
  rw [firstFlatteningProbeSet_composeTransform_permTransform_coordProj,
    Finset.card_image_of_injective _ σ.symm.injective]

/-- The second probe set is unchanged by relabeling after killing
`S`: a column admits a probe iff it is not fully killed, the probe
being pulled back along `σ`. -/
theorem secondFlatteningProbeSet_composeTransform_permTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    secondFlatteningProbeSet (K := K)
        (composeTransform (permTransform σ) (coordProj S)) =
      secondFlatteningProbeSet (K := K) (coordProj S) := by
  rw [secondFlatteningProbeSet_coordProj]
  apply Finset.Subset.antisymm
  · intro r₀ hr₀
    obtain ⟨p, q, t, h⟩ := mem_secondFlatteningProbeSet.mp hr₀
    have h1 := h r₀
    rw [if_pos rfl,
      composeTransform_permTransform_coordProj_apply] at h1
    by_cases hc : (t, r₀) = σ (p, q) ∧ σ (p, q) ∉ S
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ r₀, t, hc.1 ▸ hc.2⟩
    · rw [if_neg hc] at h1
      exact absurd h1.symm one_ne_zero
  · intro r₀ hr₀
    obtain ⟨-, t, ht⟩ := Finset.mem_filter.mp hr₀
    refine mem_secondFlatteningProbeSet.mpr
      ⟨(σ.symm (t, r₀)).1, (σ.symm (t, r₀)).2, t, fun r' => ?_⟩
    rw [Prod.mk.eta, composeTransform_permTransform_coordProj_apply]
    have hσ : σ (σ.symm (t, r₀)) = (t, r₀) := σ.apply_symm_apply _
    by_cases h : r' = r₀
    · subst h
      simp [hσ, ht]
    · have hne : ¬ ((t, r') = σ (σ.symm (t, r₀)) ∧
          σ (σ.symm (t, r₀)) ∉ S) := by
        rintro ⟨h1, -⟩
        rw [hσ] at h1
        exact h (Prod.ext_iff.mp h1).2
      simp [h, hne]

/-- The third probe set is likewise unchanged by relabeling after
killing `S`. -/
theorem thirdFlatteningProbeSet_composeTransform_permTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    thirdFlatteningProbeSet (K := K)
        (composeTransform (permTransform σ) (coordProj S)) =
      thirdFlatteningProbeSet (K := K) (coordProj S) := by
  rw [thirdFlatteningProbeSet_coordProj]
  apply Finset.Subset.antisymm
  · intro t₀ ht₀
    obtain ⟨p, q, r', h⟩ := mem_thirdFlatteningProbeSet.mp ht₀
    have h1 := h t₀
    rw [if_pos rfl,
      composeTransform_permTransform_coordProj_apply] at h1
    by_cases hc : (t₀, r') = σ (p, q) ∧ σ (p, q) ∉ S
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ t₀, r', hc.1 ▸ hc.2⟩
    · rw [if_neg hc] at h1
      exact absurd h1.symm one_ne_zero
  · intro t₀ ht₀
    obtain ⟨-, r', hr'⟩ := Finset.mem_filter.mp ht₀
    refine mem_thirdFlatteningProbeSet.mpr
      ⟨(σ.symm (t₀, r')).1, (σ.symm (t₀, r')).2, r', fun t => ?_⟩
    rw [Prod.mk.eta, composeTransform_permTransform_coordProj_apply]
    have hσ : σ (σ.symm (t₀, r')) = (t₀, r') := σ.apply_symm_apply _
    by_cases h : t = t₀
    · subst h
      simp [hσ, hr']
    · have hne : ¬ ((t, r') = σ (σ.symm (t₀, r')) ∧
          σ (σ.symm (t₀, r')) ∉ S) := by
        rintro ⟨h1, -⟩
        rw [hσ] at h1
        exact h (Prod.ext_iff.mp h1).1
      simp [h, hne]

/-- **The profile is invariant under relabeling the output
coordinates of a coordinate substitution**: killing `S` and then
permuting coordinates certifies exactly as much, by flattenings,
as killing `S` alone. -/
theorem flatteningProfile_composeTransform_permTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K)
        (composeTransform (permTransform σ) (coordProj S)) =
      flatteningProfile (K := K) (coordProj S) := by
  unfold flatteningProfile
  rw [card_firstFlatteningProbeSet_composeTransform_permTransform_coordProj,
    secondFlatteningProbeSet_composeTransform_permTransform_coordProj,
    thirdFlatteningProbeSet_composeTransform_permTransform_coordProj,
    firstFlatteningProbeSet_coordProj]

/-- The invariant profile in simplified form: relabeling after
killing `S` has profile `n * max(#{non-full columns},
#{non-full rows})`, the same ladder value as `coordProj S`. -/
theorem flatteningProfile_composeTransform_permTransform_coordProj_eq
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K)
        (composeTransform (permTransform σ) (coordProj S)) =
      n * max (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
        (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card := by
  rw [flatteningProfile_composeTransform_permTransform_coordProj,
    flatteningProfile_coordProj_eq]

/-! ### Relabeling before killing coordinates

The other order of composition, `composeTransform (coordProj S)
(permTransform σ)`, first relabels and then kills the output
coordinates in `S`.  This is *not* profile-invariant in general:
which input coordinates die has changed.  But it factors through
the previous case: relabeling by `σ` and then killing `S` is the
same transform as killing the image set `σ '' S` first and then
relabeling by `σ`.  Hence its profile is exactly the coordinate
profile of `σ '' S`, a ladder value that can differ from that of
`S` (for instance a cross, profile `n * (n - 1)`, can be relabeled
to a set with no full row or column, profile `n * n`, and vice
versa).  So a relabeling can be moved past a coordinate killing at
the cost of relabeling the killed set. -/

/-- Pointwise form of relabeling before a coordinate substitution:
output `x` reads input `σ x`, provided `x` itself was not killed. -/
theorem composeTransform_coordProj_permTransform_apply {n : ℕ}
    {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n × Fin n))
    (S : Finset (Fin n × Fin n)) (x x' : Fin n × Fin n) :
    composeTransform (coordProj S) (permTransform σ) x x' =
      if x' = σ x ∧ x ∉ S then (1 : K) else 0 := by
  unfold composeTransform
  rw [Finset.sum_eq_single x]
  · by_cases hxS : x ∈ S
    · have h : ¬ (x' = σ x ∧ x ∉ S) := fun hc => hc.2 hxS
      simp [coordProj, permTransform, hxS, h]
    · by_cases hx' : x' = σ x
      · simp [coordProj, permTransform, hxS, hx']
      · have h : ¬ (x' = σ x ∧ x ∉ S) := fun hc => hx' hc.1
        simp [coordProj, permTransform, hxS, hx', h]
  · intro y _ hy
    have hy' : x ≠ y := fun he => hy he.symm
    simp [coordProj, hy']
  · simp

/-- **Moving a relabeling past a coordinate killing**: relabeling
by `σ` and then killing `S` equals killing the image set
`S.image σ` and then relabeling by `σ`. -/
theorem composeTransform_coordProj_permTransform_eq {n : ℕ}
    {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n × Fin n))
    (S : Finset (Fin n × Fin n)) :
    composeTransform (coordProj (K := K) S) (permTransform σ) =
      composeTransform (permTransform σ) (coordProj (S.image σ)) := by
  funext x x'
  rw [composeTransform_coordProj_permTransform_apply,
    composeTransform_permTransform_coordProj_apply]
  have hmem : σ x ∈ S.image σ ↔ x ∈ S := by
    constructor
    · intro h
      obtain ⟨y, hyS, hy⟩ := Finset.mem_image.mp h
      have : y = x := σ.injective hy
      rwa [this] at hyS
    · intro h
      exact Finset.mem_image.mpr ⟨x, h, rfl⟩
  by_cases h : x' = σ x ∧ x ∉ S
  · rw [if_pos h, if_pos ⟨h.1, fun hm => h.2 (hmem.mp hm)⟩]
  · rw [if_neg h, if_neg (fun hc => h ⟨hc.1,
      fun hm => hc.2 (hmem.mpr hm)⟩)]

/-- **The profile of relabeling before killing `S`** is the
coordinate profile of the image set `σ '' S`: the relabeling can be
moved past the killing, at the cost of relabeling what dies.  In
particular it need not equal the profile of `coordProj S`. -/
theorem flatteningProfile_composeTransform_coordProj_permTransform
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K)
        (composeTransform (coordProj S) (permTransform σ)) =
      flatteningProfile (K := K) (coordProj (S.image σ)) := by
  rw [composeTransform_coordProj_permTransform_eq,
    flatteningProfile_composeTransform_permTransform_coordProj]

/-- The same profile in simplified form: `n * max(#{non-full
columns of σ '' S}, #{non-full rows of σ '' S})`. -/
theorem flatteningProfile_composeTransform_coordProj_permTransform_eq
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    flatteningProfile (K := K)
        (composeTransform (coordProj S) (permTransform σ)) =
      n * max
        (Finset.univ.filter
          (fun q => ∃ p, (p, q) ∉ S.image σ)).card
        (Finset.univ.filter
          (fun p => ∃ q, (p, q) ∉ S.image σ)).card := by
  rw [flatteningProfile_composeTransform_coordProj_permTransform,
    flatteningProfile_coordProj_eq]

/-- Relabeling before killing does not change how many coordinates
die: the image set has the same cardinality as `S`, even though
its profile can differ. -/
theorem card_image_permTransform {n : ℕ}
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    (S.image σ).card = S.card :=
  Finset.card_image_of_injective S σ.injective

/-! ### Diagonal (scaling) substitutions, and a normalisation warning

A diagonal substitution `diagTransform d` scales each first-factor
coordinate `x` by `d x` and mixes nothing: `coordProj S` is the case
`d = 1` off `S`, `0` on `S`, and the identity is `d ≡ 1`.  Its probe
sets can be read off exactly, and the answer exposes a genuine
limitation of the profile as defined above: a probe must read off
the value *exactly* `1`, so a coordinate scaled by `d x ≠ 1` admits
no probe even when `d x ≠ 0` and nothing was killed.  In particular
the constant scaling `d ≡ c` with `c ≠ 1` has profile `0`, although
the substituted tensor is just `c` times the original and (for
`c ≠ 0`) has the same rank.  The capacity bound
`flatteningProfile_add_card_le` remains valid — it is simply far
from sharp for scaled substitutions.  Repairing this needs probes
allowed to read off a nonzero scalar (a unit, over a general ring);
that scaled-probe generalisation is the natural next step, and the
exact diagonal computation below is the test case it must pass:
with scaled probes, `diagTransform d` should see exactly the
coordinates where `d x ≠ 0`. -/

/-- The diagonal first-factor transform scaling coordinate `x` by
`d x`: output `x` reads `d x` times input `x`, nothing else. -/
def diagTransform {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n × Fin n → K) :
    (Fin n × Fin n) → (Fin n × Fin n) → K :=
  fun x x' => if x = x' then d x else 0

theorem diagTransform_apply {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n × Fin n → K) (x x' : Fin n × Fin n) :
    diagTransform d x x' = if x = x' then d x else 0 :=
  rfl

/-- Scaling every coordinate by `1` is no substitution. -/
theorem diagTransform_const_one {n : ℕ} {K : Type*} [CommRing K] :
    diagTransform (K := K) (fun _ => (1 : K)) =
      idTransform (n := n) := by
  funext x x'
  by_cases h : x = x' <;> simp [diagTransform, idTransform, h]

/-- Coordinate killing is the diagonal substitution with scales
`0` on `S` and `1` off `S`. -/
theorem diagTransform_indicator_eq_coordProj {n : ℕ} {K : Type*}
    [CommRing K] (S : Finset (Fin n × Fin n)) :
    diagTransform (K := K) (fun x => if x ∈ S then (0 : K) else 1) =
      coordProj (K := K) S := by
  funext x x'
  by_cases hx : x = x'
  · subst hx
    by_cases hS : x ∈ S <;> simp [diagTransform, coordProj, hS]
  · simp [diagTransform, coordProj, hx]

/-- Diagonal substitutions compose by pointwise multiplication of
the scales. -/
theorem composeTransform_diagTransform {n : ℕ} {K : Type*}
    [CommRing K] (d e : Fin n × Fin n → K) :
    composeTransform (diagTransform (K := K) d)
        (diagTransform (K := K) e) =
      diagTransform (K := K) (fun x => d x * e x) := by
  funext x x'
  show (∑ x'', diagTransform (K := K) d x x'' *
      diagTransform (K := K) e x'' x') =
    diagTransform (K := K) (fun x => d x * e x) x x'
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = x'
    · subst hx
      simp [diagTransform]
    · simp [diagTransform, hx]
  · intro x'' _ hx''
    simp [diagTransform, Ne.symm hx'']
  · simp

/-- The first probe set of a diagonal substitution is exactly the
set of coordinates scaled by `1` — not merely by a nonzero scalar.
This is the normalisation sensitivity described above. -/
theorem firstFlatteningProbeSet_diagTransform {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] [DecidableEq K] (d : Fin n × Fin n → K) :
    firstFlatteningProbeSet (K := K) (diagTransform d) =
      Finset.univ.filter (fun x => d x = 1) := by
  classical
  ext ⟨p₀, q₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨t, r', ht⟩ := mem_firstFlatteningProbeSet.mp h
    have h1 := ht p₀ q₀
    rw [if_pos rfl] at h1
    by_cases he : (p₀, q₀) = (t, r')
    · rw [diagTransform_apply, if_pos he] at h1
      exact h1
    · rw [diagTransform_apply, if_neg he] at h1
      exact absurd h1.symm one_ne_zero
  · intro hd
    refine mem_firstFlatteningProbeSet.mpr ⟨p₀, q₀, fun p q => ?_⟩
    by_cases h : (p, q) = (p₀, q₀)
    · rw [h]
      simp [diagTransform, hd]
    · simp [diagTransform, h]

/-- The second probe set of a diagonal substitution: the columns
containing a coordinate scaled by exactly `1`. -/
theorem secondFlatteningProbeSet_diagTransform {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] [DecidableEq K] (d : Fin n × Fin n → K) :
    secondFlatteningProbeSet (K := K) (diagTransform d) =
      Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) = 1) := by
  classical
  ext r₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨p, q, t, ht⟩ := mem_secondFlatteningProbeSet.mp h
    have h1 := ht r₀
    rw [if_pos rfl] at h1
    by_cases he : (p, q) = (t, r₀)
    · rw [diagTransform_apply, if_pos he] at h1
      have hq : q = r₀ := by simpa using congrArg Prod.snd he
      exact ⟨p, by rwa [hq] at h1⟩
    · rw [diagTransform_apply, if_neg he] at h1
      exact absurd h1.symm one_ne_zero
  · rintro ⟨t, hd⟩
    refine mem_secondFlatteningProbeSet.mpr ⟨t, r₀, t, fun r' => ?_⟩
    by_cases h : r' = r₀
    · subst h
      simp [diagTransform, hd]
    · have hne : (t, r₀) ≠ (t, r') :=
        fun he => h (Prod.ext_iff.mp he).2.symm
      simp [diagTransform, hne, h]

/-- The third probe set of a diagonal substitution: the rows
containing a coordinate scaled by exactly `1`. -/
theorem thirdFlatteningProbeSet_diagTransform {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] [DecidableEq K] (d : Fin n × Fin n → K) :
    thirdFlatteningProbeSet (K := K) (diagTransform d) =
      Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) = 1) := by
  classical
  ext t₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨p, q, r', ht⟩ := mem_thirdFlatteningProbeSet.mp h
    have h1 := ht t₀
    rw [if_pos rfl] at h1
    by_cases he : (p, q) = (t₀, r')
    · rw [diagTransform_apply, if_pos he] at h1
      have hp : p = t₀ := by simpa using congrArg Prod.fst he
      exact ⟨q, by rwa [hp] at h1⟩
    · rw [diagTransform_apply, if_neg he] at h1
      exact absurd h1.symm one_ne_zero
  · rintro ⟨q, hd⟩
    refine mem_thirdFlatteningProbeSet.mpr ⟨t₀, q, q, fun t => ?_⟩
    by_cases h : t = t₀
    · subst h
      simp [diagTransform, hd]
    · have hne : (t₀, q) ≠ (t, q) :=
        fun he => h (Prod.ext_iff.mp he).1.symm
      simp [diagTransform, hne, h]

/-- The exact profile of a diagonal substitution, in terms of
where the scale equals `1`. -/
theorem flatteningProfile_diagTransform {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] [DecidableEq K] (d : Fin n × Fin n → K) :
    flatteningProfile (K := K) (diagTransform d) =
      max (max (Finset.univ.filter (fun x => d x = 1)).card
          (n * (Finset.univ.filter
            (fun r₀ => ∃ t, d (t, r₀) = 1)).card))
        (n * (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) = 1)).card) := by
  unfold flatteningProfile
  rw [firstFlatteningProbeSet_diagTransform,
    secondFlatteningProbeSet_diagTransform,
    thirdFlatteningProbeSet_diagTransform]

/-- **The normalisation warning, concretely**: constant scaling by
any `c ≠ 1` has profile `0`, even though for `c ≠ 0` the
substituted tensor is a nonzero scalar multiple of the original.
The profile as defined is not scale-invariant; scaled probes are
needed to repair this. -/
theorem flatteningProfile_diagTransform_const_of_ne_one {n : ℕ}
    {K : Type*} [CommRing K] [Nontrivial K] [DecidableEq K] {c : K} (hc : c ≠ 1) :
    flatteningProfile (K := K)
        (diagTransform (n := n) (fun _ : Fin n × Fin n => c)) = 0 := by
  rw [flatteningProfile_diagTransform]
  simp [hc]

/-! ### Scaled probes: repairing the normalisation sensitivity

The diagonal computation above shows the profile's one defect: a
probe must read off exactly `1`, so scaling a coordinate by
`c ≠ 0, 1` destroys its probe although nothing was killed and the
substituted tensor's rank is unchanged.  The repair is to let a
probe read off any *nonzero* scalar `c`: in the linear-independence
argument the probe entry then contributes `g * c` instead of `g`,
and over a field `g * c = 0` with `c ≠ 0` still forces `g = 0`.
This section carries that repair through: scaled probe sets, the
three partial bounds, the scaled profile with its capacity bound
and ceiling, exact probes as the `c = 1` special case (so the
scaled profile dominates the old one), and the diagonal test case,
where scaled probes see exactly the coordinates with `d x ≠ 0` and
constant scaling by `c ≠ 0` has scaled profile `n * n`, as it
should.  For `coordProj S`, whose entries are `0`/`1`, a scaled
probe is forced to have `c = 1`, so scaled and exact probe sets
coincide there: the coordinate theory is unchanged. -/

/-- All first-factor coordinates isolated by some column of `P` up
to a nonzero scalar: the scaled analogue of
`firstFlatteningProbeSet`. -/
noncomputable def firstScaledFlatteningProbeSet {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun pq =>
    ∃ t r' : Fin n, ∃ c : K, c ≠ 0 ∧
      ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then c else 0

/-- All second-factor row indices admitting a scaled probe for `P`. -/
noncomputable def secondScaledFlatteningProbeSet {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun r₀ =>
    ∃ p q t : Fin n, ∃ c : K, c ≠ 0 ∧
      ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then c else 0

/-- All third-factor row indices admitting a scaled probe for `P`. -/
noncomputable def thirdScaledFlatteningProbeSet {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun t₀ =>
    ∃ p q r' : Fin n, ∃ c : K, c ≠ 0 ∧
      ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then c else 0

theorem mem_firstScaledFlatteningProbeSet {n : ℕ} {K : Type*}
    [CommRing K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {pq : Fin n × Fin n} :
    pq ∈ firstScaledFlatteningProbeSet P ↔
      ∃ t r' : Fin n, ∃ c : K, c ≠ 0 ∧
        ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then c else 0 := by
  classical
  simp [firstScaledFlatteningProbeSet]

theorem mem_secondScaledFlatteningProbeSet {n : ℕ} {K : Type*}
    [CommRing K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {r₀ : Fin n} :
    r₀ ∈ secondScaledFlatteningProbeSet P ↔
      ∃ p q t : Fin n, ∃ c : K, c ≠ 0 ∧
        ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then c else 0 := by
  classical
  simp [secondScaledFlatteningProbeSet]

theorem mem_thirdScaledFlatteningProbeSet {n : ℕ} {K : Type*}
    [CommRing K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {t₀ : Fin n} :
    t₀ ∈ thirdScaledFlatteningProbeSet P ↔
      ∃ p q r' : Fin n, ∃ c : K, c ≠ 0 ∧
        ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then c else 0 := by
  classical
  simp [thirdScaledFlatteningProbeSet]

/-- Partial first flattening, scaled probes: the proof of
`card_le_of_rankLE_linProj_first_flattening_partial` with the probe
entry contributing `g * c` and `c ≠ 0` cancelling over a field. -/
theorem card_le_of_rankLE_linProj_first_scaled_flattening_partial
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (T : Finset (Fin n × Fin n))
    (hT : ∀ pq ∈ T, ∃ t r' : Fin n, ∃ c : K, c ≠ 0 ∧
      ∀ p q : Fin n, P (p, q) (t, r') = if (p, q) = pq then c else 0)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    T.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : T => fun i => a i x.1.1 x.1.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨p₀, q₀⟩, h₀⟩
    obtain ⟨t, r', c₀, hc₀, htr⟩ := hT (p₀, q₀) h₀
    have hgi : ∀ i, ∑ x : T, g x * a i x.1.1 x.1.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g ⟨(p₀, q₀), h₀⟩ * c₀ =
        ∑ x : T, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) x.1 (r', p₀) (t, p₀) := by
      rw [Finset.sum_eq_single ⟨(p₀, q₀), h₀⟩]
      · rw [transformTensor_linProj_matMulTensor]
        simp [htr]
      · intro x _ hne
        obtain ⟨⟨p, q⟩, hx⟩ := x
        have hne' : ¬ (p, q) = (p₀, q₀) :=
          fun he => hne (Subtype.ext he)
        rw [transformTensor_linProj_matMulTensor]
        simp [htr, hne']
      · simp
    have hterm : ∀ x : T,
        g x *
            transformTensor P idTransform idTransform
              (matMulTensor n K) x.1 (r', p₀) (t, p₀) =
          ∑ i, (g x * a i x.1.1 x.1.2) * (b i r' p₀ * c i t p₀) := by
      intro ⟨⟨p, q⟩, _⟩
      rw [ha p q r' p₀ t p₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ x : T, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) x.1 (r', p₀) (t, p₀)) = 0 := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Finset.sum_mul, hgi i, zero_mul]
    have hgc : g ⟨(p₀, q₀), h₀⟩ * c₀ = 0 := by rw [key]; exact hsum
    exact (mul_eq_zero.mp hgc).resolve_right hc₀
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Partial second flattening, scaled probes. -/
theorem mul_card_le_of_rankLE_linProj_second_scaled_flattening_partial
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (Q : Finset (Fin n))
    (hQ : ∀ r₀ ∈ Q, ∃ p q t : Fin n, ∃ c : K, c ≠ 0 ∧
      ∀ r' : Fin n, P (p, q) (t, r') = if r' = r₀ then c else 0)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * Q.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : Q × Fin n => fun i => b i x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨r₀, hr₀⟩, s₀⟩
    obtain ⟨p, q, t, c₀, hc₀, hpqt⟩ := hQ r₀ hr₀
    have hgi : ∀ i, ∑ x : Q × Fin n, g x * b i x.1.1 x.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (⟨r₀, hr₀⟩, s₀) * c₀ =
        ∑ x : Q × Fin n, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (x.1.1, x.2) (t, s₀) := by
      rw [Finset.sum_eq_single (⟨r₀, hr₀⟩, s₀)]
      · rw [transformTensor_linProj_matMulTensor]
        simp [hpqt]
      · intro x _ hne
        obtain ⟨⟨r', _⟩, s'⟩ := x
        rw [transformTensor_linProj_matMulTensor]
        by_cases hs : s₀ = s'
        · rw [if_pos hs, hpqt]
          have hr : r' ≠ r₀ := by
            intro he
            exact hne (Prod.ext (Subtype.ext he) hs.symm)
          simp [hr]
        · simp [hs]
      · simp
    have hterm : ∀ x : Q × Fin n,
        g x *
            transformTensor P idTransform idTransform
              (matMulTensor n K) (p, q) (x.1.1, x.2) (t, s₀) =
          ∑ i, (g x * b i x.1.1 x.2) * (a i p q * c i t s₀) := by
      intro ⟨⟨r', _⟩, s'⟩
      rw [ha p q r' s' t s₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ x : Q × Fin n, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (x.1.1, x.2) (t, s₀)) = 0 := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Finset.sum_mul, hgi i, zero_mul]
    have hgc : g (⟨r₀, hr₀⟩, s₀) * c₀ = 0 := by rw [key]; exact hsum
    exact (mul_eq_zero.mp hgc).resolve_right hc₀
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    mul_comm] using hcard

/-- Partial third flattening, scaled probes. -/
theorem mul_card_le_of_rankLE_linProj_third_scaled_flattening_partial
    {n r : ℕ} {K : Type*} [Field K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (Q : Finset (Fin n))
    (hQ : ∀ t₀ ∈ Q, ∃ p q r' : Fin n, ∃ c : K, c ≠ 0 ∧
      ∀ t : Fin n, P (p, q) (t, r') = if t = t₀ then c else 0)
    (h : RankLE
      (transformTensor P idTransform idTransform (matMulTensor n K)) r) :
    n * Q.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : Q × Fin n => fun i => c i x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨t₀, ht₀⟩, u₀⟩
    obtain ⟨p, q, r', c₀, hc₀, hpqr⟩ := hQ t₀ ht₀
    have hgi : ∀ i, ∑ x : Q × Fin n, g x * c i x.1.1 x.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (⟨t₀, ht₀⟩, u₀) * c₀ =
        ∑ x : Q × Fin n, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (r', u₀) (x.1.1, x.2) := by
      rw [Finset.sum_eq_single (⟨t₀, ht₀⟩, u₀)]
      · rw [transformTensor_linProj_matMulTensor]
        simp [hpqr]
      · intro x _ hne
        obtain ⟨⟨t, _⟩, u⟩ := x
        rw [transformTensor_linProj_matMulTensor]
        by_cases hu : u = u₀
        · rw [if_pos hu, hpqr]
          have ht : t ≠ t₀ := by
            intro he
            exact hne (Prod.ext (Subtype.ext he) hu)
          simp [ht]
        · simp [hu]
      · simp
    have hterm : ∀ x : Q × Fin n,
        g x *
            transformTensor P idTransform idTransform
              (matMulTensor n K) (p, q) (r', u₀) (x.1.1, x.2) =
          ∑ i, (g x * c i x.1.1 x.2) * (a i p q * b i r' u₀) := by
      intro ⟨⟨t, _⟩, u⟩
      rw [ha p q r' u₀ t u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ x : Q × Fin n, g x *
          transformTensor P idTransform idTransform
            (matMulTensor n K) (p, q) (r', u₀) (x.1.1, x.2)) = 0 := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Finset.sum_mul, hgi i, zero_mul]
    have hgc : g (⟨t₀, ht₀⟩, u₀) * c₀ = 0 := by rw [key]; exact hsum
    exact (mul_eq_zero.mp hgc).resolve_right hc₀
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    mul_comm] using hcard

/-- The scaled flattening profile of `P`: like `flatteningProfile`
but with scaled probe sets, hence invariant under rescaling the
probes.  This is the repaired profile. -/
noncomputable def scaledFlatteningProfile {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) : ℕ :=
  max (max (firstScaledFlatteningProbeSet P).card
      (n * (secondScaledFlatteningProbeSet P).card))
    (n * (thirdScaledFlatteningProbeSet P).card)

/-- Capacity bound for the scaled profile: scaled profile plus
killed terms is at most the decomposition length. -/
theorem scaledFlatteningProfile_add_card_le {n r : ℕ} {K : Type*}
    [Field K] {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0) :
    scaledFlatteningProfile P + J.card ≤ r := by
  have h1 : (firstScaledFlatteningProbeSet P).card + J.card ≤ r :=
    add_card_le_of_substitution P idTransform idTransform ha J hJ
      fun _ hs =>
        card_le_of_rankLE_linProj_first_scaled_flattening_partial _
          (fun _pq hpq => mem_firstScaledFlatteningProbeSet.mp hpq) hs
  have h2 : n * (secondScaledFlatteningProbeSet P).card + J.card ≤ r :=
    add_card_le_of_substitution P idTransform idTransform ha J hJ
      fun _ hs =>
        mul_card_le_of_rankLE_linProj_second_scaled_flattening_partial _
          (fun _r₀ hr₀ => mem_secondScaledFlatteningProbeSet.mp hr₀) hs
  have h3 : n * (thirdScaledFlatteningProbeSet P).card + J.card ≤ r :=
    add_card_le_of_substitution P idTransform idTransform ha J hJ
      fun _ hs =>
        mul_card_le_of_rankLE_linProj_third_scaled_flattening_partial _
          (fun _t₀ ht₀ => mem_thirdScaledFlatteningProbeSet.mp ht₀) hs
  unfold scaledFlatteningProfile
  omega

/-- The scaled profile has the same ceiling `n * n`: scaled probes
are still flattening probes. -/
theorem scaledFlatteningProfile_le_sq {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile P ≤ n * n := by
  have h1 : (firstScaledFlatteningProbeSet P).card ≤ n * n := by
    simpa [Fintype.card_prod] using
      Finset.card_le_univ (firstScaledFlatteningProbeSet P)
  have h2 : n * (secondScaledFlatteningProbeSet P).card ≤ n * n :=
    Nat.mul_le_mul_left n (by
      simpa using Finset.card_le_univ (secondScaledFlatteningProbeSet P))
  have h3 : n * (thirdScaledFlatteningProbeSet P).card ≤ n * n :=
    Nat.mul_le_mul_left n (by
      simpa using Finset.card_le_univ (thirdScaledFlatteningProbeSet P))
  unfold scaledFlatteningProfile
  omega

/-- Exact probes are scaled probes with `c = 1`, first flattening. -/
theorem firstFlatteningProbeSet_subset_scaled {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    firstFlatteningProbeSet P ⊆ firstScaledFlatteningProbeSet P := by
  intro pq hpq
  obtain ⟨t, r', h⟩ := mem_firstFlatteningProbeSet.mp hpq
  exact mem_firstScaledFlatteningProbeSet.mpr ⟨t, r', 1, one_ne_zero, h⟩

/-- Exact probes are scaled probes with `c = 1`, second flattening. -/
theorem secondFlatteningProbeSet_subset_scaled {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondFlatteningProbeSet P ⊆ secondScaledFlatteningProbeSet P := by
  intro r₀ hr₀
  obtain ⟨p, q, t, h⟩ := mem_secondFlatteningProbeSet.mp hr₀
  exact mem_secondScaledFlatteningProbeSet.mpr ⟨p, q, t, 1, one_ne_zero, h⟩

/-- Exact probes are scaled probes with `c = 1`, third flattening. -/
theorem thirdFlatteningProbeSet_subset_scaled {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdFlatteningProbeSet P ⊆ thirdScaledFlatteningProbeSet P := by
  intro t₀ ht₀
  obtain ⟨p, q, r', h⟩ := mem_thirdFlatteningProbeSet.mp ht₀
  exact mem_thirdScaledFlatteningProbeSet.mpr ⟨p, q, r', 1, one_ne_zero, h⟩

/-- The scaled profile dominates the exact profile: the repair only
ever certifies more. -/
theorem flatteningProfile_le_scaledFlatteningProfile {n : ℕ}
    {K : Type*} [CommRing K] [Nontrivial K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    flatteningProfile P ≤ scaledFlatteningProfile P := by
  have h1 := Finset.card_le_card (firstFlatteningProbeSet_subset_scaled P)
  have h2 := Nat.mul_le_mul_left n
    (Finset.card_le_card (secondFlatteningProbeSet_subset_scaled P))
  have h3 := Nat.mul_le_mul_left n
    (Finset.card_le_card (thirdFlatteningProbeSet_subset_scaled P))
  unfold flatteningProfile scaledFlatteningProfile
  omega

/-- The scaled profile bounds the rank of the substituted tensor
itself, in the `tensorRank` sense. -/
theorem scaledFlatteningProfile_le_tensorRank {n : ℕ} {K : Type*}
    [Field K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (h : ∃ r, RankLE
      (transformTensor P idTransform idTransform
        (matMulTensor n K)) r) :
    scaledFlatteningProfile P ≤ tensorRank
      (transformTensor P idTransform idTransform
        (matMulTensor n K)) := by
  apply le_tensorRank h
  intro r hr
  unfold scaledFlatteningProfile
  have h1 :=
    card_le_of_rankLE_linProj_first_scaled_flattening_partial _
      (fun _pq hpq => mem_firstScaledFlatteningProbeSet.mp hpq) hr
  have h2 :=
    mul_card_le_of_rankLE_linProj_second_scaled_flattening_partial _
      (fun _r₀ hr₀ => mem_secondScaledFlatteningProbeSet.mp hr₀) hr
  have h3 :=
    mul_card_le_of_rankLE_linProj_third_scaled_flattening_partial _
      (fun _t₀ ht₀ => mem_thirdScaledFlatteningProbeSet.mp ht₀) hr
  omega

/-- The diagonal test case, first flattening: scaled probes see
exactly the coordinates scaled by a *nonzero* scalar. -/
theorem firstScaledFlatteningProbeSet_diagTransform {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K] (d : Fin n × Fin n → K) :
    firstScaledFlatteningProbeSet (K := K) (diagTransform d) =
      Finset.univ.filter (fun x => d x ≠ 0) := by
  classical
  ext ⟨p₀, q₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨t, r', c, hc, ht⟩ := mem_firstScaledFlatteningProbeSet.mp h
    have h1 := ht p₀ q₀
    rw [if_pos rfl] at h1
    by_cases he : (p₀, q₀) = (t, r')
    · rw [diagTransform_apply, if_pos he] at h1
      rw [h1]
      exact hc
    · rw [diagTransform_apply, if_neg he] at h1
      exact absurd h1.symm hc
  · intro hd
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨p₀, q₀, d (p₀, q₀), hd, fun p q => ?_⟩
    by_cases h : (p, q) = (p₀, q₀)
    · rw [h]
      simp [diagTransform]
    · simp [diagTransform, h]

/-- The diagonal test case, second flattening: the columns
containing a coordinate scaled by a nonzero scalar. -/
theorem secondScaledFlatteningProbeSet_diagTransform {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K] (d : Fin n × Fin n → K) :
    secondScaledFlatteningProbeSet (K := K) (diagTransform d) =
      Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0) := by
  classical
  ext r₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨p, q, t, c, hc, ht⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    have h1 := ht r₀
    rw [if_pos rfl] at h1
    by_cases he : (p, q) = (t, r₀)
    · rw [diagTransform_apply, if_pos he] at h1
      have hq : q = r₀ := by simpa using congrArg Prod.snd he
      refine ⟨p, ?_⟩
      rw [← hq, h1]
      exact hc
    · rw [diagTransform_apply, if_neg he] at h1
      exact absurd h1.symm hc
  · rintro ⟨t, hd⟩
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨t, r₀, t, d (t, r₀), hd, fun r' => ?_⟩
    by_cases h : r' = r₀
    · subst h
      simp [diagTransform]
    · have hne : (t, r₀) ≠ (t, r') :=
        fun he => h (Prod.ext_iff.mp he).2.symm
      simp [diagTransform, hne, h]

/-- The diagonal test case, third flattening: the rows containing
a coordinate scaled by a nonzero scalar. -/
theorem thirdScaledFlatteningProbeSet_diagTransform {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K] (d : Fin n × Fin n → K) :
    thirdScaledFlatteningProbeSet (K := K) (diagTransform d) =
      Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0) := by
  classical
  ext t₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨p, q, r', c, hc, ht⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    have h1 := ht t₀
    rw [if_pos rfl] at h1
    by_cases he : (p, q) = (t₀, r')
    · rw [diagTransform_apply, if_pos he] at h1
      have hp : p = t₀ := by simpa using congrArg Prod.fst he
      refine ⟨q, ?_⟩
      rw [← hp, h1]
      exact hc
    · rw [diagTransform_apply, if_neg he] at h1
      exact absurd h1.symm hc
  · rintro ⟨q, hd⟩
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨t₀, q, q, d (t₀, q), hd, fun t => ?_⟩
    by_cases h : t = t₀
    · subst h
      simp [diagTransform]
    · have hne : (t₀, q) ≠ (t, q) :=
        fun he => h (Prod.ext_iff.mp he).1.symm
      simp [diagTransform, hne, h]

/-- The exact scaled profile of a diagonal substitution, in terms
of where the scale is nonzero. -/
theorem scaledFlatteningProfile_diagTransform {n : ℕ} {K : Type*}
    [CommRing K] [DecidableEq K] (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) =
      max (max (Finset.univ.filter (fun x => d x ≠ 0)).card
          (n * (Finset.univ.filter
            (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card))
        (n * (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card) := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_diagTransform,
    secondScaledFlatteningProbeSet_diagTransform,
    thirdScaledFlatteningProbeSet_diagTransform]

/-- **The repair, concretely**: constant scaling by any `c ≠ 0`
has scaled profile `n * n` — compare
`flatteningProfile_diagTransform_const_of_ne_one`, where the exact
profile of the same substitution is `0` when `c ≠ 1`.  The scaled
profile is scale-invariant on diagonal substitutions. -/
theorem scaledFlatteningProfile_diagTransform_const_of_ne_zero
    {n : ℕ} {K : Type*} [CommRing K] {c : K} (hc : c ≠ 0) :
    scaledFlatteningProfile (K := K)
        (diagTransform (n := n) (fun _ : Fin n × Fin n => c)) = n * n := by
  have h1 : firstScaledFlatteningProbeSet (K := K)
      (diagTransform (n := n) (fun _ : Fin n × Fin n => c)) =
      Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨p₀, q₀⟩
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨p₀, q₀, c, hc, fun p q => ?_⟩
    by_cases h : (p, q) = (p₀, q₀)
    · rw [h]; simp [diagTransform]
    · simp [diagTransform, h]
  have h2 : secondScaledFlatteningProbeSet (K := K)
      (diagTransform (n := n) (fun _ : Fin n × Fin n => c)) =
      Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r₀
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨r₀, r₀, r₀, c, hc, fun r' => ?_⟩
    by_cases h : r' = r₀
    · subst h; simp [diagTransform]
    · have hne : (r₀, r₀) ≠ (r₀, r') :=
        fun he => h (Prod.ext_iff.mp he).2.symm
      simp [diagTransform, hne, h]
  have h3 : thirdScaledFlatteningProbeSet (K := K)
      (diagTransform (n := n) (fun _ : Fin n × Fin n => c)) =
      Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro t₀
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨t₀, t₀, t₀, c, hc, fun t => ?_⟩
    by_cases h : t = t₀
    · subst h; simp [diagTransform]
    · have hne : (t₀, t₀) ≠ (t, t₀) :=
        fun he => h (Prod.ext_iff.mp he).1.symm
      simp [diagTransform, hne, h]
  unfold scaledFlatteningProfile
  rw [h1, h2, h3]
  simp [Fintype.card_prod]

/-- For coordinate killing, scaled probes gain nothing: the
entries of `coordProj S` are `0`/`1`, so a scaled probe's scalar
is forced to be `1`.  First flattening. -/
theorem firstScaledFlatteningProbeSet_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    firstScaledFlatteningProbeSet (K := K) (coordProj S) =
      firstFlatteningProbeSet (K := K) (coordProj S) := by
  apply Finset.Subset.antisymm _ (firstFlatteningProbeSet_subset_scaled _)
  intro pq hpq
  obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp hpq
  have h1 := h pq.1 pq.2
  rw [Prod.mk.eta, if_pos rfl] at h1
  have hc1 : c = 1 := by
    by_cases hcond : pq = (t, r') ∧ pq ∉ S
    · have : coordProj (K := K) S pq (t, r') = 1 := by
        show (if pq = (t, r') ∧ pq ∉ S then (1 : K) else 0) = 1
        rw [if_pos hcond]
      rw [this] at h1
      exact h1.symm
    · have : coordProj (K := K) S pq (t, r') = 0 := by
        show (if pq = (t, r') ∧ pq ∉ S then (1 : K) else 0) = 0
        rw [if_neg hcond]
      rw [this] at h1
      exact absurd h1.symm hc
  refine mem_firstFlatteningProbeSet.mpr ⟨t, r', fun p q => ?_⟩
  rw [h p q, hc1]

/-- For coordinate killing, scaled probes gain nothing, second
flattening. -/
theorem secondScaledFlatteningProbeSet_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    secondScaledFlatteningProbeSet (K := K) (coordProj S) =
      secondFlatteningProbeSet (K := K) (coordProj S) := by
  apply Finset.Subset.antisymm _ (secondFlatteningProbeSet_subset_scaled _)
  intro r₀ hr₀
  obtain ⟨p, q, t, c, hc, h⟩ := mem_secondScaledFlatteningProbeSet.mp hr₀
  have h1 := h r₀
  rw [if_pos rfl] at h1
  have hc1 : c = 1 := by
    by_cases hcond : (p, q) = (t, r₀) ∧ (p, q) ∉ S
    · have : coordProj (K := K) S (p, q) (t, r₀) = 1 := by
        show (if (p, q) = (t, r₀) ∧ (p, q) ∉ S then (1 : K) else 0) = 1
        rw [if_pos hcond]
      rw [this] at h1
      exact h1.symm
    · have : coordProj (K := K) S (p, q) (t, r₀) = 0 := by
        show (if (p, q) = (t, r₀) ∧ (p, q) ∉ S then (1 : K) else 0) = 0
        rw [if_neg hcond]
      rw [this] at h1
      exact absurd h1.symm hc
  refine mem_secondFlatteningProbeSet.mpr ⟨p, q, t, fun r' => ?_⟩
  rw [h r', hc1]

/-- For coordinate killing, scaled probes gain nothing, third
flattening. -/
theorem thirdScaledFlatteningProbeSet_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    thirdScaledFlatteningProbeSet (K := K) (coordProj S) =
      thirdFlatteningProbeSet (K := K) (coordProj S) := by
  apply Finset.Subset.antisymm _ (thirdFlatteningProbeSet_subset_scaled _)
  intro t₀ ht₀
  obtain ⟨p, q, r', c, hc, h⟩ := mem_thirdScaledFlatteningProbeSet.mp ht₀
  have h1 := h t₀
  rw [if_pos rfl] at h1
  have hc1 : c = 1 := by
    by_cases hcond : (p, q) = (t₀, r') ∧ (p, q) ∉ S
    · have : coordProj (K := K) S (p, q) (t₀, r') = 1 := by
        show (if (p, q) = (t₀, r') ∧ (p, q) ∉ S then (1 : K) else 0) = 1
        rw [if_pos hcond]
      rw [this] at h1
      exact h1.symm
    · have : coordProj (K := K) S (p, q) (t₀, r') = 0 := by
        show (if (p, q) = (t₀, r') ∧ (p, q) ∉ S then (1 : K) else 0) = 0
        rw [if_neg hcond]
      rw [this] at h1
      exact absurd h1.symm hc
  refine mem_thirdFlatteningProbeSet.mpr ⟨p, q, r', fun t => ?_⟩
  rw [h t, hc1]

/-- The coordinate theory is unchanged by the repair: scaled and
exact profiles of `coordProj S` coincide, so every coordinate
result above (ladder, cross, cost) is already a statement about
the scaled profile. -/
theorem scaledFlatteningProfile_coordProj {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K) (coordProj S) =
      flatteningProfile (K := K) (coordProj S) := by
  unfold scaledFlatteningProfile flatteningProfile
  rw [firstScaledFlatteningProbeSet_coordProj,
    secondScaledFlatteningProbeSet_coordProj,
    thirdScaledFlatteningProbeSet_coordProj]

/-! ### Scaled profile invariance under diagonal row scaling

The diagonal test case shows scaled probes tolerate rescaling of a
diagonal substitution itself.  The general statement is stronger:
pre-composing *any* substitution `P` with a diagonal transform
whose scales are all nonzero — rescaling each output coordinate
independently — does not change any scaled probe set, hence does
not change the scaled profile.  This is the invariance the exact
profile lacks (`flatteningProfile_diagTransform_const_of_ne_one`
is the failure already for constant rescaling of the identity).
The point is that a scaled probe only records that its entry is
some nonzero scalar, and row rescaling by nonzero scalars
preserves both the zero pattern of a probe column/row and the
nonzeroness of its distinguished entry. -/

/-- Pre-composing with a diagonal transform rescales each row:
the `(x, x')` entry of `composeTransform (diagTransform d) P` is
`d x * P x x'`. -/
theorem composeTransform_diagTransform_apply {n : ℕ} {K : Type*}
    [CommRing K] (d : Fin n × Fin n → K)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (x x' : Fin n × Fin n) :
    composeTransform (diagTransform (K := K) d) P x x' =
      d x * P x x' := by
  show (∑ x'', diagTransform (K := K) d x x'' * P x'' x') =
    d x * P x x'
  rw [Finset.sum_eq_single x]
  · simp [diagTransform]
  · intro x'' _ hx''
    simp [diagTransform, Ne.symm hx'']
  · simp

/-- First scaled probe set is invariant under pre-composition with
an everywhere-nonzero diagonal transform. -/
theorem firstScaledFlatteningProbeSet_composeTransform_diagTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    firstScaledFlatteningProbeSet
        (composeTransform (diagTransform (K := K) d) P) =
      firstScaledFlatteningProbeSet P := by
  ext pq
  constructor
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨t, r', (d pq)⁻¹ * c, mul_ne_zero (inv_ne_zero (hd pq)) hc,
        fun p q => ?_⟩
    have h' := h p q
    rw [composeTransform_diagTransform_apply] at h'
    by_cases hpq : (p, q) = pq
    · rw [if_pos hpq] at h'
      rw [if_pos hpq, ← hpq, ← h', inv_mul_cancel_left₀ (hd _)]
    · rw [if_neg hpq] at h'
      rw [if_neg hpq]
      exact (mul_eq_zero.mp h').resolve_left (hd _)
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨t, r', d pq * c, mul_ne_zero (hd pq) hc, fun p q => ?_⟩
    rw [composeTransform_diagTransform_apply, h p q]
    by_cases hpq : (p, q) = pq
    · rw [if_pos hpq, if_pos hpq, hpq]
    · rw [if_neg hpq, if_neg hpq, mul_zero]

/-- Second scaled probe set is invariant under pre-composition
with an everywhere-nonzero diagonal transform. -/
theorem secondScaledFlatteningProbeSet_composeTransform_diagTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondScaledFlatteningProbeSet
        (composeTransform (diagTransform (K := K) d) P) =
      secondScaledFlatteningProbeSet P := by
  ext r₀
  constructor
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ := mem_secondScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, t, (d (p, q))⁻¹ * c,
        mul_ne_zero (inv_ne_zero (hd _)) hc, fun r' => ?_⟩
    have h' := h r'
    rw [composeTransform_diagTransform_apply] at h'
    by_cases hr : r' = r₀
    · rw [if_pos hr] at h'
      rw [if_pos hr, ← h', inv_mul_cancel_left₀ (hd _)]
    · rw [if_neg hr] at h'
      rw [if_neg hr]
      exact (mul_eq_zero.mp h').resolve_left (hd _)
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ := mem_secondScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, t, d (p, q) * c, mul_ne_zero (hd _) hc, fun r' => ?_⟩
    rw [composeTransform_diagTransform_apply, h r']
    by_cases hr : r' = r₀
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr, mul_zero]

/-- Third scaled probe set is invariant under pre-composition with
an everywhere-nonzero diagonal transform. -/
theorem thirdScaledFlatteningProbeSet_composeTransform_diagTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdScaledFlatteningProbeSet
        (composeTransform (diagTransform (K := K) d) P) =
      thirdScaledFlatteningProbeSet P := by
  ext t₀
  constructor
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ := mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, r', (d (p, q))⁻¹ * c,
        mul_ne_zero (inv_ne_zero (hd _)) hc, fun t => ?_⟩
    have h' := h t
    rw [composeTransform_diagTransform_apply] at h'
    by_cases ht : t = t₀
    · rw [if_pos ht] at h'
      rw [if_pos ht, ← h', inv_mul_cancel_left₀ (hd _)]
    · rw [if_neg ht] at h'
      rw [if_neg ht]
      exact (mul_eq_zero.mp h').resolve_left (hd _)
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ := mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, r', d (p, q) * c, mul_ne_zero (hd _) hc, fun t => ?_⟩
    rw [composeTransform_diagTransform_apply, h t]
    by_cases ht : t = t₀
    · rw [if_pos ht, if_pos ht]
    · rw [if_neg ht, if_neg ht, mul_zero]

/-- **The repaired profile is invariant under diagonal row
scaling**: rescaling each output coordinate of a substitution by
an independent nonzero scalar does not change its scaled
flattening profile.  In particular the capacity bound certified
from the scaled profile is unchanged, although the exact profile
can collapse to `0` under such rescaling. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d) P) =
      scaledFlatteningProfile P := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_composeTransform_diagTransform hd,
    secondScaledFlatteningProbeSet_composeTransform_diagTransform hd,
    thirdScaledFlatteningProbeSet_composeTransform_diagTransform hd]

/-- Constant rescaling as a special case: for `c ≠ 0`, scaling
every output coordinate of `P` by `c` does not change the scaled
profile. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_const
    {n : ℕ} {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform
          (diagTransform (K := K) (fun _ : Fin n × Fin n => c)) P) =
      scaledFlatteningProfile P :=
  scaledFlatteningProfile_composeTransform_diagTransform
    (fun _ => hc) P

/-! ## Scaled profile under column scaling

The previous section rescaled the *output* coordinates of a
substitution (pre-composition with a diagonal transform).  The
mirror operation rescales the *input* coordinates:
post-composition `composeTransform P (diagTransform d)` multiplies
column `x'` of `P` by `d x'`.  A scaled probe survives this too:
its distinguished entry is multiplied by the nonzero scalar at the
probe position, and its zero entries stay zero.  For the second
and third probes the multiplier varies along the probe segment,
but only the distinguished position matters, where it is a single
nonzero scalar.  Hence all three scaled probe sets, and therefore
the scaled profile, are invariant under column scaling as well.
Together with row scaling, the scaled profile depends only on the
zero pattern of `P` up to independent nonzero rescaling of every
row and every column. -/

/-- Post-composing with a diagonal transform rescales each column:
the `(x, x')` entry of `composeTransform P (diagTransform d)` is
`P x x' * d x'`. -/
theorem composeTransform_diagTransform_right_apply {n : ℕ}
    {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (d : Fin n × Fin n → K) (x x' : Fin n × Fin n) :
    composeTransform P (diagTransform (K := K) d) x x' =
      P x x' * d x' := by
  show (∑ x'', P x x'' * diagTransform (K := K) d x'' x') =
    P x x' * d x'
  rw [Finset.sum_eq_single x']
  · simp [diagTransform]
  · intro x'' _ hx''
    simp [diagTransform, hx'']
  · simp

/-- First scaled probe set is invariant under post-composition
with an everywhere-nonzero diagonal transform. -/
theorem firstScaledFlatteningProbeSet_composeTransform_diagTransform_right
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    firstScaledFlatteningProbeSet
        (composeTransform P (diagTransform (K := K) d)) =
      firstScaledFlatteningProbeSet P := by
  ext pq
  constructor
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨t, r', c * (d (t, r'))⁻¹,
        mul_ne_zero hc (inv_ne_zero (hd _)), fun p q => ?_⟩
    have h' := h p q
    rw [composeTransform_diagTransform_right_apply] at h'
    by_cases hpq : (p, q) = pq
    · rw [if_pos hpq] at h' ⊢
      rw [← h', mul_assoc, mul_inv_cancel₀ (hd _), mul_one]
    · rw [if_neg hpq] at h' ⊢
      exact (mul_eq_zero.mp h').resolve_right (hd _)
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨t, r', c * d (t, r'), mul_ne_zero hc (hd _), fun p q => ?_⟩
    rw [composeTransform_diagTransform_right_apply, h p q]
    by_cases hpq : (p, q) = pq
    · rw [if_pos hpq, if_pos hpq]
    · rw [if_neg hpq, if_neg hpq, zero_mul]

/-- Second scaled probe set is invariant under post-composition
with an everywhere-nonzero diagonal transform.  Along the probe
segment the column multiplier varies, but at the distinguished
position `r₀` it is the single nonzero scalar `d (t, r₀)`. -/
theorem secondScaledFlatteningProbeSet_composeTransform_diagTransform_right
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondScaledFlatteningProbeSet
        (composeTransform P (diagTransform (K := K) d)) =
      secondScaledFlatteningProbeSet P := by
  ext r₀
  constructor
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, t, c * (d (t, r₀))⁻¹,
        mul_ne_zero hc (inv_ne_zero (hd _)), fun r' => ?_⟩
    have h' := h r'
    rw [composeTransform_diagTransform_right_apply] at h'
    by_cases hr : r' = r₀
    · rw [if_pos hr] at h' ⊢
      rw [← h', hr, mul_assoc, mul_inv_cancel₀ (hd _), mul_one]
    · rw [if_neg hr] at h' ⊢
      exact (mul_eq_zero.mp h').resolve_right (hd _)
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, t, c * d (t, r₀), mul_ne_zero hc (hd _), fun r' => ?_⟩
    rw [composeTransform_diagTransform_right_apply, h r']
    by_cases hr : r' = r₀
    · rw [if_pos hr, if_pos hr, hr]
    · rw [if_neg hr, if_neg hr, zero_mul]

/-- Third scaled probe set is invariant under post-composition
with an everywhere-nonzero diagonal transform. -/
theorem thirdScaledFlatteningProbeSet_composeTransform_diagTransform_right
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdScaledFlatteningProbeSet
        (composeTransform P (diagTransform (K := K) d)) =
      thirdScaledFlatteningProbeSet P := by
  ext t₀
  constructor
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, r', c * (d (t₀, r'))⁻¹,
        mul_ne_zero hc (inv_ne_zero (hd _)), fun t => ?_⟩
    have h' := h t
    rw [composeTransform_diagTransform_right_apply] at h'
    by_cases ht : t = t₀
    · rw [if_pos ht] at h' ⊢
      rw [← h', ht, mul_assoc, mul_inv_cancel₀ (hd _), mul_one]
    · rw [if_neg ht] at h' ⊢
      exact (mul_eq_zero.mp h').resolve_right (hd _)
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, r', c * d (t₀, r'), mul_ne_zero hc (hd _), fun t => ?_⟩
    rw [composeTransform_diagTransform_right_apply, h t]
    by_cases ht : t = t₀
    · rw [if_pos ht, if_pos ht, ht]
    · rw [if_neg ht, if_neg ht, zero_mul]

/-- **The scaled profile is invariant under column scaling**:
rescaling each input coordinate of a substitution by an
independent nonzero scalar does not change its scaled flattening
profile.  With
`scaledFlatteningProfile_composeTransform_diagTransform`, the
scaled profile depends only on the zero pattern of `P` up to
independent nonzero rescaling of every row and every column. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_right
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform P (diagTransform (K := K) d)) =
      scaledFlatteningProfile P := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_composeTransform_diagTransform_right hd,
    secondScaledFlatteningProbeSet_composeTransform_diagTransform_right hd,
    thirdScaledFlatteningProbeSet_composeTransform_diagTransform_right hd]

/-! ## Monomial substitutions attain the scaled ceiling

Row scaling and column scaling can be applied simultaneously, and
a permutation composed with an everywhere-nonzero diagonal
transform on either side — a monomial substitution — still attains
the scaled ceiling `n * n`.  The exact profile of such a
substitution need not: already a constant diagonal factor `c ≠ 1`
collapses it to `0`.  The scaled profile sees through the
normalisation and records only that no flattening information was
lost. -/

/-- Relabeling attains the scaled ceiling: the exact profile
already does, and the scaled profile dominates it while obeying
the same ceiling. -/
theorem scaledFlatteningProfile_permTransform {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K) (permTransform σ) = n * n :=
  le_antisymm (scaledFlatteningProfile_le_sq (K := K) _)
    (flatteningProfile_permTransform (K := K) σ ▸
      flatteningProfile_le_scaledFlatteningProfile (K := K) _)

/-- **Simultaneous row and column scaling**: rescaling every
output coordinate and every input coordinate of a substitution by
independent nonzero scalars does not change its scaled flattening
profile. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_both
    {n : ℕ} {K : Type*} [Field K]
    {d₁ d₂ : Fin n × Fin n → K}
    (hd₁ : ∀ x, d₁ x ≠ 0) (hd₂ : ∀ x, d₂ x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d₁)
          (composeTransform P (diagTransform (K := K) d₂))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform hd₁,
    scaledFlatteningProfile_composeTransform_diagTransform_right hd₂]

/-- A monomial substitution, diagonal after permutation, attains
the scaled ceiling. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_permTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n)) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d)
          (permTransform σ)) = n * n := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform hd,
    scaledFlatteningProfile_permTransform]

/-- A monomial substitution, permutation after diagonal, attains
the scaled ceiling. -/
theorem scaledFlatteningProfile_composeTransform_permTransform_diagTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n)) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (diagTransform d)) = n * n := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform_right hd,
    scaledFlatteningProfile_permTransform]

/-! ### Zero-one substitutions: scaled probes are exact probes

The coordinate case `scaledFlatteningProfile_coordProj` used only
that the entries of `coordProj S` are `0` or `1`: a scaled probe
reads off a nonzero scalar `c` at its distinguished entry, and if
every entry is `0` or `1` then `c = 1` is forced.  This section
records that argument for an arbitrary zero-one substitution `P`,
so the scaled and exact probe sets coincide there, and applies it
to the two orders of composing a relabeling with a coordinate
killing: both composites are zero-one, so their scaled profiles
are the exact profiles already computed, namely the coordinate
ladder value of `S` (relabeling after killing) and of the image
set `S.image σ` (relabeling before killing). -/

/-- For a zero-one substitution, scaled first probes are exact. -/
theorem firstScaledFlatteningProbeSet_eq_of_zero_one {n : ℕ}
    {K : Type*} [CommRing K] [Nontrivial K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : ∀ x y, P x y = 0 ∨ P x y = 1) :
    firstScaledFlatteningProbeSet P = firstFlatteningProbeSet P := by
  ext pq
  rw [mem_firstScaledFlatteningProbeSet, mem_firstFlatteningProbeSet]
  constructor
  · rintro ⟨t, r', c, hc, h⟩
    have hentry : P pq (t, r') = c := by
      have := h pq.1 pq.2
      simpa using this
    have hc1 : c = 1 := by
      rcases hP pq (t, r') with h0 | h1
      · exact absurd (hentry ▸ h0) hc
      · rw [← hentry, h1]
    exact ⟨t, r', fun p q => by rw [h p q, hc1]⟩
  · rintro ⟨t, r', h⟩
    exact ⟨t, r', 1, one_ne_zero, h⟩

/-- For a zero-one substitution, scaled second probes are exact. -/
theorem secondScaledFlatteningProbeSet_eq_of_zero_one {n : ℕ}
    {K : Type*} [CommRing K] [Nontrivial K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : ∀ x y, P x y = 0 ∨ P x y = 1) :
    secondScaledFlatteningProbeSet P = secondFlatteningProbeSet P := by
  ext r₀
  rw [mem_secondScaledFlatteningProbeSet, mem_secondFlatteningProbeSet]
  constructor
  · rintro ⟨p, q, t, c, hc, h⟩
    have hentry : P (p, q) (t, r₀) = c := by simpa using h r₀
    have hc1 : c = 1 := by
      rcases hP (p, q) (t, r₀) with h0 | h1
      · exact absurd (hentry ▸ h0) hc
      · rw [← hentry, h1]
    exact ⟨p, q, t, fun r' => by rw [h r', hc1]⟩
  · rintro ⟨p, q, t, h⟩
    exact ⟨p, q, t, 1, one_ne_zero, h⟩

/-- For a zero-one substitution, scaled third probes are exact. -/
theorem thirdScaledFlatteningProbeSet_eq_of_zero_one {n : ℕ}
    {K : Type*} [CommRing K] [Nontrivial K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : ∀ x y, P x y = 0 ∨ P x y = 1) :
    thirdScaledFlatteningProbeSet P = thirdFlatteningProbeSet P := by
  ext t₀
  rw [mem_thirdScaledFlatteningProbeSet, mem_thirdFlatteningProbeSet]
  constructor
  · rintro ⟨p, q, r', c, hc, h⟩
    have hentry : P (p, q) (t₀, r') = c := by simpa using h t₀
    have hc1 : c = 1 := by
      rcases hP (p, q) (t₀, r') with h0 | h1
      · exact absurd (hentry ▸ h0) hc
      · rw [← hentry, h1]
    exact ⟨p, q, r', fun t => by rw [h t, hc1]⟩
  · rintro ⟨p, q, r', h⟩
    exact ⟨p, q, r', 1, one_ne_zero, h⟩

/-- **Scaled equals exact on zero-one substitutions**: the repair
changes nothing where there was no normalisation to repair.  This
subsumes `scaledFlatteningProfile_coordProj`. -/
theorem scaledFlatteningProfile_eq_of_zero_one {n : ℕ}
    {K : Type*} [CommRing K] [Nontrivial K]
    {P : (Fin n × Fin n) → (Fin n × Fin n) → K}
    (hP : ∀ x y, P x y = 0 ∨ P x y = 1) :
    scaledFlatteningProfile P = flatteningProfile P := by
  unfold scaledFlatteningProfile flatteningProfile
  rw [firstScaledFlatteningProbeSet_eq_of_zero_one hP,
    secondScaledFlatteningProbeSet_eq_of_zero_one hP,
    thirdScaledFlatteningProbeSet_eq_of_zero_one hP]

/-- Relabeling after killing `S` is zero-one, so its scaled
profile is the coordinate ladder value of `S`. -/
theorem scaledFlatteningProfile_composeTransform_permTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (permTransform σ) (coordProj S)) =
      n * max (Finset.univ.filter (fun q => ∃ p, (p, q) ∉ S)).card
        (Finset.univ.filter (fun p => ∃ q, (p, q) ∉ S)).card := by
  rw [scaledFlatteningProfile_eq_of_zero_one (fun x x' => by
    rw [composeTransform_permTransform_coordProj_apply]
    split <;> simp),
    flatteningProfile_composeTransform_permTransform_coordProj_eq]

/-- Relabeling before killing `S` is zero-one, so its scaled
profile is the coordinate ladder value of the image set
`S.image σ`. -/
theorem scaledFlatteningProfile_composeTransform_coordProj_permTransform
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (σ : Equiv.Perm (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (coordProj S) (permTransform σ)) =
      n * max
        (Finset.univ.filter
          (fun q => ∃ p, (p, q) ∉ S.image σ)).card
        (Finset.univ.filter
          (fun p => ∃ q, (p, q) ∉ S.image σ)).card := by
  rw [scaledFlatteningProfile_eq_of_zero_one (fun x x' => by
    rw [composeTransform_coordProj_permTransform_apply]
    split <;> simp),
    flatteningProfile_composeTransform_coordProj_permTransform_eq]

/-! ### Scaled profile invariance under relabeling output coordinates

Relabeling after a coordinate killing left the profile unchanged
(`flatteningProfile_composeTransform_permTransform_coordProj`).
The same holds for an arbitrary substitution `P` and the scaled
profile: pre-composing with `permTransform σ` only renames the
output coordinates, so the first scaled probe set is renamed by
`σ⁻¹` (same cardinality) and the second and third scaled probe
sets are literally unchanged (a probe row for the composite is a
probe row for `P` at the renamed row, and conversely by
surjectivity of `σ`).  Relabeling *before* the substitution is
the other order and is not invariant in general: it changes which
input coordinates `P` sees, as the coordinate-killing case
already showed. -/

/-- Pre-composing with a relabeling renames rows:
the `(x, x')` entry of `composeTransform (permTransform σ) P`
is `P (σ x) x'`. -/
theorem composeTransform_permTransform_apply {n : ℕ} {K : Type*}
    [CommRing K] (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (x x' : Fin n × Fin n) :
    composeTransform (permTransform (K := K) σ) P x x' =
      P (σ x) x' := by
  show (∑ x'', permTransform (K := K) σ x x'' * P x'' x') =
    P (σ x) x'
  rw [Finset.sum_eq_single (σ x)]
  · simp [permTransform]
  · intro x'' _ hx''
    simp [permTransform, hx'']
  · simp

/-- The first scaled probe set under output relabeling is the
`σ⁻¹`-image of the original: `pq` is isolated after relabeling
iff `σ pq` was isolated before. -/
theorem firstScaledFlatteningProbeSet_composeTransform_permTransform
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    firstScaledFlatteningProbeSet
        (composeTransform (permTransform (K := K) σ) P) =
      (firstScaledFlatteningProbeSet P).image σ.symm := by
  ext pq
  constructor
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine Finset.mem_image.mpr ⟨σ pq, ?_, by simp⟩
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨t, r', c, hc, fun p q => ?_⟩
    have h' := h (σ.symm (p, q)).1 (σ.symm (p, q)).2
    rw [Prod.mk.eta, composeTransform_permTransform_apply,
      Equiv.apply_symm_apply] at h'
    by_cases hpq : (p, q) = σ pq
    · rw [if_pos hpq, hpq]
      rw [hpq] at h'
      simpa using h'
    · have hne : σ.symm (p, q) ≠ pq := by
        intro he
        apply hpq
        rw [← he]
        simp
      rw [if_neg hne] at h'
      rw [if_neg hpq]
      exact h'
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp hy
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨t, r', c, hc, fun p q => ?_⟩
    rw [composeTransform_permTransform_apply]
    have h' := h (σ (p, q)).1 (σ (p, q)).2
    rw [Prod.mk.eta] at h'
    by_cases hpq : (p, q) = σ.symm y
    · rw [if_pos hpq]
      rw [if_pos (by rw [hpq]; simp)] at h'
      exact h'
    · have hne : σ (p, q) ≠ y := by
        intro he
        apply hpq
        rw [← he]
        simp
      rw [if_neg hne] at h'
      rw [if_neg hpq]
      exact h'

/-- The second scaled probe set is unchanged by output
relabeling: probe rows are renamed, the probed row index is not. -/
theorem secondScaledFlatteningProbeSet_composeTransform_permTransform
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondScaledFlatteningProbeSet
        (composeTransform (permTransform (K := K) σ) P) =
      secondScaledFlatteningProbeSet P := by
  ext r₀
  constructor
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨(σ (p, q)).1, (σ (p, q)).2, t, c, hc, fun r' => ?_⟩
    have h' := h r'
    rw [composeTransform_permTransform_apply] at h'
    rwa [Prod.mk.eta]
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨(σ.symm (p, q)).1, (σ.symm (p, q)).2, t, c, hc,
        fun r' => ?_⟩
    rw [composeTransform_permTransform_apply, Prod.mk.eta,
      Equiv.apply_symm_apply]
    exact h r'

/-- The third scaled probe set is unchanged by output
relabeling, symmetrically. -/
theorem thirdScaledFlatteningProbeSet_composeTransform_permTransform
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdScaledFlatteningProbeSet
        (composeTransform (permTransform (K := K) σ) P) =
      thirdScaledFlatteningProbeSet P := by
  ext t₀
  constructor
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨(σ (p, q)).1, (σ (p, q)).2, r', c, hc, fun t => ?_⟩
    have h' := h t
    rw [composeTransform_permTransform_apply] at h'
    rwa [Prod.mk.eta]
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨(σ.symm (p, q)).1, (σ.symm (p, q)).2, r', c, hc,
        fun t => ?_⟩
    rw [composeTransform_permTransform_apply, Prod.mk.eta,
      Equiv.apply_symm_apply]
    exact h t

/-- **The scaled profile is invariant under relabeling output
coordinates**: for any substitution `P` and any permutation `σ`
of the first-factor coordinates, pre-composing with the
relabeling does not change the scaled flattening profile.  This
generalises the coordinate-killing case
`flatteningProfile_composeTransform_permTransform_coordProj` to
arbitrary `P`. -/
theorem scaledFlatteningProfile_composeTransform_permTransform
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ) P) =
      scaledFlatteningProfile P := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_composeTransform_permTransform,
    secondScaledFlatteningProbeSet_composeTransform_permTransform,
    thirdScaledFlatteningProbeSet_composeTransform_permTransform,
    Finset.card_image_of_injective _ σ.symm.injective]

/-! ### Input relabeling: first probes survive, separable permutations preserve the profile

Relabeling *before* the substitution, `composeTransform P
(permTransform σ)`, permutes the columns of `P`: the `(x, x')`
entry is `P x (σ⁻¹ x')`.  The first scaled probe set is unchanged
for every `σ`, since a probe column of the composite is a probe
column of `P` at the renamed column and `σ⁻¹` ranges over all
columns.  The second and third probe sets, however, probe along
rows and columns of the column index, and a general `σ` does not
preserve that structure.  It does when `σ` is separable,
`σ = Equiv.prodCongr α β` (independent relabelings of the two
coordinates): then the second probe set is renamed by `β`, the
third by `α`, and the scaled profile is invariant.  So the
profile is invariant under row/column relabelings of the input,
but the coordinate-killing example shows a general input
relabeling can change it. -/

/-- Relabeling before the substitution permutes columns:
the `(x, x')` entry of `composeTransform P (permTransform σ)`
is `P x (σ⁻¹ x')`. -/
theorem composeTransform_permTransform_right_apply {n : ℕ}
    {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (x x' : Fin n × Fin n) :
    composeTransform P (permTransform (K := K) σ) x x' =
      P x (σ.symm x') := by
  show (∑ x'', P x x'' * permTransform (K := K) σ x'' x') =
    P x (σ.symm x')
  rw [Finset.sum_eq_single (σ.symm x')]
  · simp [permTransform]
  · intro x'' _ hx''
    have hne : x' ≠ σ x'' := by
      intro he
      apply hx''
      rw [he]
      simp
    simp [permTransform, hne]
  · simp

/-- The first scaled probe set is unchanged by input relabeling
for every permutation `σ`: probe columns are renamed, the
isolated coordinate is not. -/
theorem firstScaledFlatteningProbeSet_composeTransform_permTransform_right
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    firstScaledFlatteningProbeSet
        (composeTransform P (permTransform (K := K) σ)) =
      firstScaledFlatteningProbeSet P := by
  ext pq
  constructor
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨(σ.symm (t, r')).1, (σ.symm (t, r')).2, c, hc, fun p q => ?_⟩
    have h' := h p q
    rw [composeTransform_permTransform_right_apply] at h'
    rwa [Prod.mk.eta]
  · intro h
    obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp h
    refine mem_firstScaledFlatteningProbeSet.mpr
      ⟨(σ (t, r')).1, (σ (t, r')).2, c, hc, fun p q => ?_⟩
    rw [composeTransform_permTransform_right_apply]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    exact h p q

/-- Under a separable input relabeling `Equiv.prodCongr α β`,
the second scaled probe set is renamed by `β`. -/
theorem secondScaledFlatteningProbeSet_composeTransform_prodCongr
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondScaledFlatteningProbeSet
        (composeTransform P
          (permTransform (K := K) (Equiv.prodCongr α β))) =
      (secondScaledFlatteningProbeSet P).image β := by
  ext r₀
  constructor
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine Finset.mem_image.mpr ⟨β.symm r₀, ?_, by simp⟩
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, α.symm t, c, hc, fun s => ?_⟩
    have h' := h (β s)
    rw [composeTransform_permTransform_right_apply] at h'
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.symm_apply_apply] at h'
    by_cases hs : s = β.symm r₀
    · rw [if_pos hs]
      rw [if_pos (by rw [hs]; simp)] at h'
      exact h'
    · have hne : β s ≠ r₀ := by
        intro he
        apply hs
        rw [← he]
        simp
      rw [if_neg hne] at h'
      rw [if_neg hs]
      exact h'
  · intro h
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp hs₀
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, α t, c, hc, fun r' => ?_⟩
    rw [composeTransform_permTransform_right_apply]
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.symm_apply_apply]
    have h' := h (β.symm r')
    by_cases hr' : r' = β s₀
    · rw [if_pos hr']
      rw [if_pos (by rw [hr']; simp)] at h'
      exact h'
    · have hne : β.symm r' ≠ s₀ := by
        intro he
        apply hr'
        rw [← he]
        simp
      rw [if_neg hne] at h'
      rw [if_neg hr']
      exact h'

/-- Under a separable input relabeling `Equiv.prodCongr α β`,
the third scaled probe set is renamed by `α`. -/
theorem thirdScaledFlatteningProbeSet_composeTransform_prodCongr
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdScaledFlatteningProbeSet
        (composeTransform P
          (permTransform (K := K) (Equiv.prodCongr α β))) =
      (thirdScaledFlatteningProbeSet P).image α := by
  ext t₀
  constructor
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine Finset.mem_image.mpr ⟨α.symm t₀, ?_, by simp⟩
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, β.symm r', c, hc, fun s => ?_⟩
    have h' := h (α s)
    rw [composeTransform_permTransform_right_apply] at h'
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.symm_apply_apply] at h'
    by_cases hs : s = α.symm t₀
    · rw [if_pos hs]
      rw [if_pos (by rw [hs]; simp)] at h'
      exact h'
    · have hne : α s ≠ t₀ := by
        intro he
        apply hs
        rw [← he]
        simp
      rw [if_neg hne] at h'
      rw [if_neg hs]
      exact h'
  · intro h
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp hs₀
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, β r', c, hc, fun t => ?_⟩
    rw [composeTransform_permTransform_right_apply]
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.symm_apply_apply]
    have h' := h (α.symm t)
    by_cases ht : t = α s₀
    · rw [if_pos ht]
      rw [if_pos (by rw [ht]; simp)] at h'
      exact h'
    · have hne : α.symm t ≠ s₀ := by
        intro he
        apply ht
        rw [← he]
        simp
      rw [if_neg hne] at h'
      rw [if_neg ht]
      exact h'

/-- **The scaled profile is invariant under separable input
relabeling**: relabeling the two input coordinates independently
(`Equiv.prodCongr α β`) before the substitution does not change
the scaled flattening profile.  Together with output-relabeling
invariance, the profile depends only on the substitution up to
row/column relabelings on either side; a general input
relabeling is not covered, and can change the profile. -/
theorem scaledFlatteningProfile_composeTransform_prodCongr
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform P
          (permTransform (K := K) (Equiv.prodCongr α β))) =
      scaledFlatteningProfile P := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_composeTransform_permTransform_right,
    secondScaledFlatteningProbeSet_composeTransform_prodCongr,
    thirdScaledFlatteningProbeSet_composeTransform_prodCongr,
    Finset.card_image_of_injective _ β.injective,
    Finset.card_image_of_injective _ α.injective]

#print axioms composeTransform_permTransform_right_apply
#print axioms firstScaledFlatteningProbeSet_composeTransform_permTransform_right
#print axioms secondScaledFlatteningProbeSet_composeTransform_prodCongr
#print axioms thirdScaledFlatteningProbeSet_composeTransform_prodCongr
#print axioms scaledFlatteningProfile_composeTransform_prodCongr

/-- Input relabeling by transposition (`Equiv.prodComm`) swaps the
second and third scaled probe sets: a probe along the second
coordinate of the transposed substitution is a probe along the
first coordinate before transposing. -/
theorem secondScaledFlatteningProbeSet_composeTransform_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondScaledFlatteningProbeSet
        (composeTransform P
          (permTransform (K := K) (Equiv.prodComm (Fin n) (Fin n)))) =
      thirdScaledFlatteningProbeSet P := by
  ext r₀
  constructor
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, t, c, hc, fun s => ?_⟩
    have h' := h s
    rw [composeTransform_permTransform_right_apply] at h'
    simpa [Equiv.prodComm] using h'
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, r', c, hc, fun s => ?_⟩
    rw [composeTransform_permTransform_right_apply]
    simpa [Equiv.prodComm] using h s

/-- Input relabeling by transposition swaps the third scaled probe
set with the second. -/
theorem thirdScaledFlatteningProbeSet_composeTransform_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdScaledFlatteningProbeSet
        (composeTransform P
          (permTransform (K := K) (Equiv.prodComm (Fin n) (Fin n)))) =
      secondScaledFlatteningProbeSet P := by
  ext t₀
  constructor
  · intro h
    obtain ⟨p, q, r', c, hc, h⟩ :=
      mem_thirdScaledFlatteningProbeSet.mp h
    refine mem_secondScaledFlatteningProbeSet.mpr
      ⟨p, q, r', c, hc, fun s => ?_⟩
    have h' := h s
    rw [composeTransform_permTransform_right_apply] at h'
    simpa [Equiv.prodComm] using h'
  · intro h
    obtain ⟨p, q, t, c, hc, h⟩ :=
      mem_secondScaledFlatteningProbeSet.mp h
    refine mem_thirdScaledFlatteningProbeSet.mpr
      ⟨p, q, t, c, hc, fun s => ?_⟩
    rw [composeTransform_permTransform_right_apply]
    simpa [Equiv.prodComm] using h s

/-- **The scaled profile is invariant under input transposition**:
transposing the input coordinates before the substitution swaps
the second and third flattenings and leaves the first unchanged,
so the profile (a maximum over the three) does not move.  This is
a non-separable input relabeling that still preserves the profile,
complementing the separable case. -/
theorem scaledFlatteningProfile_composeTransform_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform P
          (permTransform (K := K) (Equiv.prodComm (Fin n) (Fin n)))) =
      scaledFlatteningProfile P := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_composeTransform_permTransform_right,
    secondScaledFlatteningProbeSet_composeTransform_prodComm,
    thirdScaledFlatteningProbeSet_composeTransform_prodComm]
  omega

#print axioms secondScaledFlatteningProbeSet_composeTransform_prodComm
#print axioms thirdScaledFlatteningProbeSet_composeTransform_prodComm
#print axioms scaledFlatteningProfile_composeTransform_prodComm

/-! ### Combined input relabelings: separable and transposed

The separable (`Equiv.prodCongr α β`) and transposition
(`Equiv.prodComm`) input relabelings each preserve the scaled
profile.  Their composites do too, in either order: these are
exactly the input relabelings that preserve or swap the two
coordinates (the monomial relabelings of the pair).  The proof is
iteration plus associativity of `composeTransform`, which also
identifies the two-step relabeling with the single permutation
`σ.trans τ`. -/

/-- Composition of substitutions is associative. -/
theorem composeTransform_assoc {n : ℕ} {K : Type*} [CommRing K]
    (P₃ P₂ P₁ : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    composeTransform (composeTransform P₃ P₂) P₁ =
      composeTransform P₃ (composeTransform P₂ P₁) := by
  funext x x'
  simp only [composeTransform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x'' _ =>
    Finset.sum_congr rfl fun x''' _ => by ring

/-- Two successive input relabelings are the single relabeling
`σ.trans τ`. -/
theorem composeTransform_composeTransform_permTransform
    {n : ℕ} {K : Type*} [CommRing K]
    (σ τ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    composeTransform (composeTransform P (permTransform (K := K) σ))
        (permTransform (K := K) τ) =
      composeTransform P (permTransform (K := K) (σ.trans τ)) := by
  rw [composeTransform_assoc, composeTransform_permTransform]

/-- Input relabeling by a separable permutation followed by
transposition, `(Equiv.prodCongr α β).trans (Equiv.prodComm _ _)`,
swaps the second and third scaled probe sets up to the renamings
`α` and `β`: the second probe set becomes the `α`-image of the
third, and the third becomes the `β`-image of the second. -/
theorem secondScaledFlatteningProbeSet_composeTransform_prodCongr_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    secondScaledFlatteningProbeSet
        (composeTransform P
          (permTransform (K := K)
            ((Equiv.prodCongr α β).trans
              (Equiv.prodComm (Fin n) (Fin n))))) =
      (thirdScaledFlatteningProbeSet P).image α := by
  rw [← composeTransform_composeTransform_permTransform,
    secondScaledFlatteningProbeSet_composeTransform_prodComm,
    thirdScaledFlatteningProbeSet_composeTransform_prodCongr]

/-- The third scaled probe set under separable-then-transposed
input relabeling is the `β`-image of the second. -/
theorem thirdScaledFlatteningProbeSet_composeTransform_prodCongr_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    thirdScaledFlatteningProbeSet
        (composeTransform P
          (permTransform (K := K)
            ((Equiv.prodCongr α β).trans
              (Equiv.prodComm (Fin n) (Fin n))))) =
      (secondScaledFlatteningProbeSet P).image β := by
  rw [← composeTransform_composeTransform_permTransform,
    thirdScaledFlatteningProbeSet_composeTransform_prodComm,
    secondScaledFlatteningProbeSet_composeTransform_prodCongr]

/-- **The scaled profile is invariant under separable-then-
transposed input relabeling.** -/
theorem scaledFlatteningProfile_composeTransform_prodCongr_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform P
          (permTransform (K := K)
            ((Equiv.prodCongr α β).trans
              (Equiv.prodComm (Fin n) (Fin n))))) =
      scaledFlatteningProfile P := by
  rw [← composeTransform_composeTransform_permTransform,
    scaledFlatteningProfile_composeTransform_prodComm,
    scaledFlatteningProfile_composeTransform_prodCongr]

/-- **The scaled profile is invariant under transposed-then-
separable input relabeling**,
`(Equiv.prodComm _ _).trans (Equiv.prodCongr α β)`.  Together with
the previous theorem, every input relabeling that preserves or
swaps the two coordinates preserves the scaled profile. -/
theorem scaledFlatteningProfile_composeTransform_prodComm_prodCongr
    {n : ℕ} {K : Type*} [CommRing K]
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform P
          (permTransform (K := K)
            ((Equiv.prodComm (Fin n) (Fin n)).trans
              (Equiv.prodCongr α β)))) =
      scaledFlatteningProfile P := by
  rw [← composeTransform_composeTransform_permTransform,
    scaledFlatteningProfile_composeTransform_prodCongr,
    scaledFlatteningProfile_composeTransform_prodComm]

#print axioms composeTransform_assoc
#print axioms composeTransform_composeTransform_permTransform
#print axioms secondScaledFlatteningProbeSet_composeTransform_prodCongr_prodComm
#print axioms thirdScaledFlatteningProbeSet_composeTransform_prodCongr_prodComm
#print axioms scaledFlatteningProfile_composeTransform_prodCongr_prodComm
#print axioms scaledFlatteningProfile_composeTransform_prodComm_prodCongr

/-! ### Output and input relabeling together

Output relabeling (any permutation `σ` of the first-factor
coordinates, pre-composed) and coordinate-preserving or
coordinate-swapping input relabeling (post-composed) each preserve
the scaled profile.  So does doing both, in either nesting order:
the two relabelings commute as substitutions, by associativity. -/

/-- Output relabeling commutes with input relabeling:
relabeling the output of `P` and then the input is relabeling the
input of `P` and then the output. -/
theorem composeTransform_permTransform_composeTransform_permTransform
    {n : ℕ} {K : Type*} [CommRing K]
    (σ τ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    composeTransform (permTransform (K := K) σ)
        (composeTransform P (permTransform (K := K) τ)) =
      composeTransform
        (composeTransform (permTransform (K := K) σ) P)
        (permTransform (K := K) τ) :=
  (composeTransform_assoc _ _ _).symm

/-- **The scaled profile is invariant under output relabeling
together with separable input relabeling.** -/
theorem scaledFlatteningProfile_permTransform_prodCongr
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (composeTransform P
            (permTransform (K := K) (Equiv.prodCongr α β)))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_permTransform,
    scaledFlatteningProfile_composeTransform_prodCongr]

/-- **The scaled profile is invariant under output relabeling
together with transposed input relabeling.** -/
theorem scaledFlatteningProfile_permTransform_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (composeTransform P
            (permTransform (K := K)
              (Equiv.prodComm (Fin n) (Fin n))))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_permTransform,
    scaledFlatteningProfile_composeTransform_prodComm]

/-- **The scaled profile is invariant under output relabeling
together with separable-then-transposed input relabeling**, the
full monomial relabeling group of the pair on the input side and
an arbitrary permutation on the output side. -/
theorem scaledFlatteningProfile_permTransform_prodCongr_prodComm
    {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n × Fin n))
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (composeTransform P
            (permTransform (K := K)
              ((Equiv.prodCongr α β).trans
                (Equiv.prodComm (Fin n) (Fin n)))))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_permTransform,
    scaledFlatteningProfile_composeTransform_prodCongr_prodComm]

#print axioms
  composeTransform_permTransform_composeTransform_permTransform
#print axioms scaledFlatteningProfile_permTransform_prodCongr
#print axioms scaledFlatteningProfile_permTransform_prodComm
#print axioms scaledFlatteningProfile_permTransform_prodCongr_prodComm

/-! ### Monomial output transforms

A monomial output transform rescales and relabels the output
coordinates: pre-composition with `diagTransform d` after (or
before) `permTransform σ`, with every `d x ≠ 0`.  Each factor
preserves the scaled profile, so the monomial composite does too,
also together with coordinate-preserving or coordinate-swapping
input relabeling.  Hence the scaled profile is an invariant of
the substitution up to the full monomial group on the output side
and the coordinate relabeling group on the input side. -/

/-- **The scaled profile is invariant under monomial output
transforms, diagonal after permutation**: rescaling the output
coordinates of a relabeled substitution does not change the
scaled flattening profile. -/
theorem scaledFlatteningProfile_diagTransform_permTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d)
          (composeTransform (permTransform (K := K) σ) P)) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform hd,
    scaledFlatteningProfile_composeTransform_permTransform]

/-- **The scaled profile is invariant under monomial output
transforms, permutation after diagonal**: relabeling the output
coordinates of a rescaled substitution does not change the
scaled flattening profile. -/
theorem scaledFlatteningProfile_permTransform_diagTransform
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (composeTransform (diagTransform (K := K) d) P)) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_permTransform,
    scaledFlatteningProfile_composeTransform_diagTransform hd]

/-- **The scaled profile is invariant under monomial output
transforms together with separable input relabeling.** -/
theorem scaledFlatteningProfile_diagTransform_permTransform_prodCongr
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n))
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d)
          (composeTransform (permTransform (K := K) σ)
            (composeTransform P
              (permTransform (K := K) (Equiv.prodCongr α β))))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_diagTransform_permTransform hd,
    scaledFlatteningProfile_composeTransform_prodCongr]

/-- **The scaled profile is invariant under monomial output
transforms together with separable-then-transposed input
relabeling**, the full monomial group on the output side and
the full coordinate relabeling group on the input side. -/
theorem
    scaledFlatteningProfile_diagTransform_permTransform_prodCongr_prodComm
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n))
    (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d)
          (composeTransform (permTransform (K := K) σ)
            (composeTransform P
              (permTransform (K := K)
                ((Equiv.prodCongr α β).trans
                  (Equiv.prodComm (Fin n) (Fin n))))))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_diagTransform_permTransform hd,
    scaledFlatteningProfile_composeTransform_prodCongr_prodComm]

#print axioms scaledFlatteningProfile_diagTransform_permTransform
#print axioms scaledFlatteningProfile_permTransform_diagTransform
#print axioms
  scaledFlatteningProfile_diagTransform_permTransform_prodCongr
#print axioms
  scaledFlatteningProfile_diagTransform_permTransform_prodCongr_prodComm

/-! ### Monomial input transforms

The mirror image on the input side: post-composing `P` with a
monomial transform of the input coordinates — a diagonal rescaling
with every entry nonzero (`diagTransform`, invariance already shown
for arbitrary `P`) together with coordinate-preserving or
coordinate-swapping relabeling (`prodCongr` / `prodComm`), in either
nesting order.  Combined with the monomial output invariance above,
the scaled profile is invariant under the full monomial group on
the output side and the monomial coordinate group on the input
side simultaneously. -/

/-- **The scaled profile is invariant under monomial input
transforms, diagonal after separable relabeling.** -/
theorem scaledFlatteningProfile_diagTransform_right_prodCongr
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform
          (composeTransform P
            (permTransform (K := K) (Equiv.prodCongr α β)))
          (diagTransform (K := K) d)) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform_right hd,
    scaledFlatteningProfile_composeTransform_prodCongr]

/-- **The scaled profile is invariant under monomial input
transforms, separable relabeling after diagonal.** -/
theorem scaledFlatteningProfile_prodCongr_diagTransform_right
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform
          (composeTransform P (diagTransform (K := K) d))
          (permTransform (K := K) (Equiv.prodCongr α β))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_prodCongr,
    scaledFlatteningProfile_composeTransform_diagTransform_right hd]

/-- **The scaled profile is invariant under monomial input
transforms with separable-then-transposed relabeling**, the full
monomial coordinate group on the input side. -/
theorem
    scaledFlatteningProfile_diagTransform_right_prodCongr_prodComm
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform
          (composeTransform P
            (permTransform (K := K)
              ((Equiv.prodCongr α β).trans
                (Equiv.prodComm (Fin n) (Fin n)))))
          (diagTransform (K := K) d)) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform_right hd,
    scaledFlatteningProfile_composeTransform_prodCongr_prodComm]

/-- **The scaled profile is invariant under monomial transforms
on both sides at once**: monomial output transform (diagonal after
permutation) together with monomial input transform
(separable-then-transposed relabeling, then diagonal).  This closes
the invariance under the full monomial group on the output side
and the full monomial coordinate group on the input side. -/
theorem
    scaledFlatteningProfile_monomial_both_sides
    {n : ℕ} {K : Type*} [Field K]
    {d₁ d₂ : Fin n × Fin n → K}
    (hd₁ : ∀ x, d₁ x ≠ 0) (hd₂ : ∀ x, d₂ x ≠ 0)
    (σ : Equiv.Perm (Fin n × Fin n)) (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d₁)
          (composeTransform (permTransform (K := K) σ)
            (composeTransform
              (composeTransform P
                (permTransform (K := K)
                  ((Equiv.prodCongr α β).trans
                    (Equiv.prodComm (Fin n) (Fin n)))))
              (diagTransform (K := K) d₂)))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_diagTransform_permTransform hd₁,
    scaledFlatteningProfile_diagTransform_right_prodCongr_prodComm hd₂]

#print axioms scaledFlatteningProfile_diagTransform_right_prodCongr
#print axioms scaledFlatteningProfile_prodCongr_diagTransform_right
#print axioms
  scaledFlatteningProfile_diagTransform_right_prodCongr_prodComm
#print axioms scaledFlatteningProfile_monomial_both_sides

/-! ### Remaining monomial nestings

The transpose-only input relabeling with diagonal rescaling in
either nesting, and monomial transforms on both sides in the
opposite nesting order from `scaledFlatteningProfile_monomial_both_sides`.
Together these exhaust the nesting orders of diagonal rescaling
with coordinate relabeling on each side. -/

/-- **The scaled profile is invariant under monomial input
transforms, diagonal after transposed relabeling.** -/
theorem scaledFlatteningProfile_diagTransform_right_prodComm
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform
          (composeTransform P
            (permTransform (K := K)
              (Equiv.prodComm (Fin n) (Fin n))))
          (diagTransform (K := K) d)) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform_right hd,
    scaledFlatteningProfile_composeTransform_prodComm]

/-- **The scaled profile is invariant under monomial input
transforms, transposed relabeling after diagonal.** -/
theorem scaledFlatteningProfile_prodComm_diagTransform_right
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0)
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform
          (composeTransform P (diagTransform (K := K) d))
          (permTransform (K := K)
            (Equiv.prodComm (Fin n) (Fin n)))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_composeTransform_prodComm,
    scaledFlatteningProfile_composeTransform_diagTransform_right hd]

/-- **The scaled profile is invariant under monomial transforms
on both sides in the opposite nesting**: permutation after
diagonal on the output side, diagonal before
separable-then-transposed relabeling on the input side. -/
theorem
    scaledFlatteningProfile_monomial_both_sides'
    {n : ℕ} {K : Type*} [Field K]
    {d₁ d₂ : Fin n × Fin n → K}
    (hd₁ : ∀ x, d₁ x ≠ 0) (hd₂ : ∀ x, d₂ x ≠ 0)
    (σ : Equiv.Perm (Fin n × Fin n)) (α β : Equiv.Perm (Fin n))
    (P : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (composeTransform (diagTransform (K := K) d₁)
            (composeTransform
              (composeTransform P (diagTransform (K := K) d₂))
              (permTransform (K := K)
                ((Equiv.prodCongr α β).trans
                  (Equiv.prodComm (Fin n) (Fin n))))))) =
      scaledFlatteningProfile P := by
  rw [scaledFlatteningProfile_permTransform_diagTransform hd₁,
    scaledFlatteningProfile_composeTransform_prodCongr_prodComm,
    scaledFlatteningProfile_composeTransform_diagTransform_right hd₂]

#print axioms scaledFlatteningProfile_diagTransform_right_prodComm
#print axioms scaledFlatteningProfile_prodComm_diagTransform_right
#print axioms scaledFlatteningProfile_monomial_both_sides'

/-! ### Scaled profile endpoints

The scaled profile has the same endpoints as the exact profile:
the identity substitution attains the ceiling `n * n`, the zero
substitution certifies nothing, and every monomial substitution
(diagonal with all scales nonzero, composed with a permutation in
either order) attains the ceiling.  Together with
`scaledFlatteningProfile_le_sq` this says the ceiling is sharp
exactly on the substitutions that lose no coordinate information
up to rescaling and relabeling, at least among monomial ones. -/

/-- The identity substitution attains the scaled ceiling. -/
theorem scaledFlatteningProfile_idTransform {n : ℕ} {K : Type*}
    [CommRing K] [Nontrivial K] :
    scaledFlatteningProfile (K := K) (idTransform (n := n)) =
      n * n :=
  le_antisymm (scaledFlatteningProfile_le_sq (K := K) _)
    (flatteningProfile_idTransform (K := K) (n := n) ▸
      flatteningProfile_le_scaledFlatteningProfile (K := K) _)

/-- Killing everything admits no scaled first-flattening probe:
the distinguished entry would have to be both `0` and nonzero. -/
theorem firstScaledFlatteningProbeSet_zero {n : ℕ} {K : Type*}
    [CommRing K] :
    firstScaledFlatteningProbeSet (K := K)
        ((fun _ _ => (0 : K)) :
          (Fin n × Fin n) → (Fin n × Fin n) → K) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro pq hpq
  obtain ⟨t, r', c, hc, h⟩ := mem_firstScaledFlatteningProbeSet.mp hpq
  have h1 := h pq.1 pq.2
  rw [Prod.mk.eta, if_pos rfl] at h1
  exact hc h1.symm

/-- Killing everything admits no scaled second-flattening probe. -/
theorem secondScaledFlatteningProbeSet_zero {n : ℕ} {K : Type*}
    [CommRing K] :
    secondScaledFlatteningProbeSet (K := K)
        ((fun _ _ => (0 : K)) :
          (Fin n × Fin n) → (Fin n × Fin n) → K) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro r₀ hr₀
  obtain ⟨p, q, t, c, hc, h⟩ :=
    mem_secondScaledFlatteningProbeSet.mp hr₀
  have h1 := h r₀
  rw [if_pos rfl] at h1
  exact hc h1.symm

/-- Killing everything admits no scaled third-flattening probe. -/
theorem thirdScaledFlatteningProbeSet_zero {n : ℕ} {K : Type*}
    [CommRing K] :
    thirdScaledFlatteningProbeSet (K := K)
        ((fun _ _ => (0 : K)) :
          (Fin n × Fin n) → (Fin n × Fin n) → K) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro t₀ ht₀
  obtain ⟨p, q, r', c, hc, h⟩ :=
    mem_thirdScaledFlatteningProbeSet.mp ht₀
  have h1 := h t₀
  rw [if_pos rfl] at h1
  exact hc h1.symm

/-- The other scaled endpoint: the zero substitution has scaled
profile `0`. -/
theorem scaledFlatteningProfile_zero {n : ℕ} {K : Type*}
    [CommRing K] :
    scaledFlatteningProfile (K := K)
        ((fun _ _ => (0 : K)) :
          (Fin n × Fin n) → (Fin n × Fin n) → K) = 0 := by
  unfold scaledFlatteningProfile
  rw [firstScaledFlatteningProbeSet_zero,
    secondScaledFlatteningProbeSet_zero,
    thirdScaledFlatteningProbeSet_zero]
  simp

/-- A diagonal substitution with every scale nonzero attains the
scaled ceiling, generalizing the constant case
`scaledFlatteningProfile_diagTransform_const_of_ne_zero`. -/
theorem scaledFlatteningProfile_diagTransform_of_forall_ne_zero
    {n : ℕ} {K : Type*} [CommRing K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) :
    scaledFlatteningProfile (K := K) (diagTransform d) = n * n := by
  classical
  rw [scaledFlatteningProfile_diagTransform,
    Finset.filter_true_of_mem (fun x _ => hd x),
    Finset.filter_true_of_mem
      (fun r₀ _ => ⟨r₀, hd (r₀, r₀)⟩),
    Finset.filter_true_of_mem
      (fun t₀ _ => ⟨t₀, hd (t₀, t₀)⟩)]
  simp [Fintype.card_prod]

/-- A monomial substitution, diagonal after permutation, attains
the scaled ceiling. -/
theorem scaledFlatteningProfile_diagTransform_permTransform_self
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n)) :
    scaledFlatteningProfile
        (composeTransform (diagTransform (K := K) d)
          (permTransform (K := K) σ)) = n * n := by
  rw [scaledFlatteningProfile_composeTransform_diagTransform hd,
    scaledFlatteningProfile_permTransform]

/-- A monomial substitution, permutation after diagonal, attains
the scaled ceiling. -/
theorem scaledFlatteningProfile_permTransform_diagTransform_self
    {n : ℕ} {K : Type*} [Field K] {d : Fin n × Fin n → K}
    (hd : ∀ x, d x ≠ 0) (σ : Equiv.Perm (Fin n × Fin n)) :
    scaledFlatteningProfile
        (composeTransform (permTransform (K := K) σ)
          (diagTransform (K := K) d)) = n * n := by
  rw [scaledFlatteningProfile_composeTransform_permTransform,
    scaledFlatteningProfile_diagTransform_of_forall_ne_zero hd]

#print axioms scaledFlatteningProfile_idTransform
#print axioms scaledFlatteningProfile_zero
#print axioms scaledFlatteningProfile_diagTransform_of_forall_ne_zero
#print axioms
  scaledFlatteningProfile_diagTransform_permTransform_self
#print axioms
  scaledFlatteningProfile_permTransform_diagTransform_self

/-! ### Diagonal scaled profile: the same ladder

For a diagonal substitution the scaled profile formula
`scaledFlatteningProfile_diagTransform` has three terms: the size
of the support `T = {x | d x ≠ 0}`, `n` times the number of columns
meeting `T`, and `n` times the number of rows meeting `T`.  As in
the coordinate case the first term is always dominated: `T` sits
inside the product of the rows and columns meeting it, so
`|T| ≤ #{rows} * #{columns} ≤ n * max(#{columns}, #{rows})`.
Hence a diagonal substitution's scaled profile is exactly
`n * max(#{columns meeting support}, #{rows meeting support})` —
the same ladder `0, n, 2n, …, n²` as coordinate killing, with the
support playing the role of the surviving set.  In particular the
values for `n = 3` are again only `0, 3, 6, 9`, the profile is `0`
iff the scale vanishes everywhere, and it attains the ceiling
`n * n` iff every column or every row meets the support. -/

/-- **Simplified diagonal formula**: the scaled profile of a
diagonal substitution is `n * max(#{columns meeting the support},
#{rows meeting the support})`; the first-flattening term (support
size) is always dominated. -/
theorem scaledFlatteningProfile_diagTransform_eq {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) =
      n * max (Finset.univ.filter
            (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
          (Finset.univ.filter
            (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card := by
  rw [scaledFlatteningProfile_diagTransform]
  set T := Finset.univ.filter (fun x => d x ≠ 0) with hT
  set B := Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0) with hB
  set C := Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0) with hC
  have hsub : T ⊆ C ×ˢ B := by
    intro x hx
    have hdx : d x ≠ 0 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2, hdx⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ x.2, x.1, hdx⟩⟩
  have hcard : T.card ≤ C.card * B.card := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_product] at h
  have hBn : B.card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun r₀ => ∃ t, d (t, r₀) ≠ 0)
        Finset.univ)
    simpa [hB] using h
  have hCn : C.card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun t₀ => ∃ q, d (t₀, q) ≠ 0)
        Finset.univ)
    simpa [hC] using h
  have hdom : T.card ≤ n * max B.card C.card := by
    rcases le_total B.card C.card with h | h
    · rw [max_eq_right h]
      exact le_trans hcard
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hBn)
    · rw [max_eq_left h]
      exact le_trans hcard (Nat.mul_le_mul_right _ hCn)
  apply le_antisymm
  · apply max_le _ (Nat.mul_le_mul_left n (le_max_right _ _))
    exact max_le hdom (Nat.mul_le_mul_left n (le_max_left _ _))
  · rw [mul_max]
    exact max_le
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _)

/-- The scaled profile of a diagonal substitution is always a
multiple of `n`. -/
theorem dvd_scaledFlatteningProfile_diagTransform {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) :
    n ∣ scaledFlatteningProfile (K := K) (diagTransform d) := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  exact Dvd.intro _ rfl

/-- For `⟨3,3,3⟩` a diagonal substitution's scaled profile takes
only the four values `0, 3, 6, 9`. -/
theorem scaledFlatteningProfile_diagTransform_three_mem
    {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin 3 × Fin 3 → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) ∈
      ({0, 3, 6, 9} : Finset ℕ) := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  have hB : (Finset.univ.filter
      (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card ≤ 3 := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun r₀ => ∃ t, d (t, r₀) ≠ 0)
        Finset.univ)
    simpa using h
  have hC : (Finset.univ.filter
      (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤ 3 := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun t₀ => ∃ q, d (t₀, q) ≠ 0)
        Finset.univ)
    simpa using h
  have hmax : max (Finset.univ.filter
        (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
      (Finset.univ.filter
        (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤ 3 :=
    max_le hB hC
  interval_cases h : max (Finset.univ.filter
        (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
      (Finset.univ.filter
        (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card <;> simp [h]

/-- **Bottom rung, diagonal case**: for `n > 0` the scaled profile
of a diagonal substitution is `0` iff the scale vanishes at every
coordinate. -/
theorem scaledFlatteningProfile_diagTransform_eq_zero_iff
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) = 0 ↔
      ∀ x, d x = 0 := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  constructor
  · intro h x
    by_contra hdx
    have hBpos : 0 < (Finset.univ.filter
        (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card := by
      apply Finset.card_pos.mpr
      exact ⟨x.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x.2, x.1, hdx⟩⟩
    have hpos : 0 < n * max (Finset.univ.filter
          (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
        (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card :=
      Nat.mul_pos hn (lt_of_lt_of_le hBpos (le_max_left _ _))
    omega
  · intro h
    have hB : (Finset.univ.filter
        (fun r₀ => ∃ t, d (t, r₀) ≠ 0)) = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro r₀ hr₀
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hr₀).2
      exact ht (h (t, r₀))
    have hC : (Finset.univ.filter
        (fun t₀ => ∃ q, d (t₀, q) ≠ 0)) = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro t₀ ht₀
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp ht₀).2
      exact hq (h (t₀, q))
    rw [hB, hC]
    simp

/-- **Ceiling, diagonal case**: for `n > 0` the scaled profile of a
diagonal substitution attains `n * n` iff every column meets the
support or every row meets the support.  This is strictly weaker
than every scale being nonzero
(`scaledFlatteningProfile_diagTransform_of_forall_ne_zero`): a
single full row of nonzero scales already attains the ceiling. -/
theorem scaledFlatteningProfile_diagTransform_eq_sq_iff
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) = n * n ↔
      (∀ r₀, ∃ t, d (t, r₀) ≠ 0) ∨ (∀ t₀, ∃ q, d (t₀, q) ≠ 0) := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  have hBn : (Finset.univ.filter
      (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun r₀ => ∃ t, d (t, r₀) ≠ 0)
        Finset.univ)
    simpa using h
  have hCn : (Finset.univ.filter
      (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun t₀ => ∃ q, d (t₀, q) ≠ 0)
        Finset.univ)
    simpa using h
  constructor
  · intro h
    have hmax : max (Finset.univ.filter
          (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
        (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card = n :=
      Nat.eq_of_mul_eq_mul_left hn h
    rcases max_choice (Finset.univ.filter
          (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
        (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card with hm | hm
    · left
      intro r₀
      by_contra hcon
      push_neg at hcon
      have hsub : Finset.univ.filter
            (fun r => ∃ t, d (t, r) ≠ 0) ⊆
          Finset.univ.erase r₀ := by
        intro r hr
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ r⟩
        intro he
        subst he
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hr).2
        exact ht (hcon t)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀),
        Finset.card_univ, Fintype.card_fin] at hle
      have hBeq : (Finset.univ.filter
          (fun r => ∃ t, d (t, r) ≠ 0)).card = n := hm.symm.trans hmax
      omega
    · right
      intro t₀
      by_contra hcon
      push_neg at hcon
      have hsub : Finset.univ.filter
            (fun t => ∃ q, d (t, q) ≠ 0) ⊆
          Finset.univ.erase t₀ := by
        intro t ht
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ t⟩
        intro he
        subst he
        obtain ⟨q, hq⟩ := (Finset.mem_filter.mp ht).2
        exact hq (hcon q)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ t₀),
        Finset.card_univ, Fintype.card_fin] at hle
      have hCeq : (Finset.univ.filter
          (fun t => ∃ q, d (t, q) ≠ 0)).card = n := hm.symm.trans hmax
      omega
  · intro h
    have hmax : max (Finset.univ.filter
          (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
        (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card = n := by
      apply le_antisymm (max_le hBn hCn)
      rcases h with h | h
      · have hB : (Finset.univ.filter
            (fun r₀ => ∃ t, d (t, r₀) ≠ 0)) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro r₀
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, h r₀⟩
        rw [hB]
        simp [le_max_left]
      · have hC : (Finset.univ.filter
            (fun t₀ => ∃ q, d (t₀, q) ≠ 0)) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro t₀
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, h t₀⟩
        rw [hC]
        simp [le_max_right]
    rw [hmax]

#print axioms scaledFlatteningProfile_diagTransform_eq
#print axioms dvd_scaledFlatteningProfile_diagTransform
#print axioms scaledFlatteningProfile_diagTransform_three_mem
#print axioms scaledFlatteningProfile_diagTransform_eq_zero_iff
#print axioms scaledFlatteningProfile_diagTransform_eq_sq_iff

/-! ### Diagonal ladder: attainment, transpose, support monotonicity

The diagonal ladder has no empty rung either: coordinate killing is
the `0`/`1` diagonal substitution
(`diagTransform_indicator_eq_coordProj`) and scaled equals exact
there (`scaledFlatteningProfile_coordProj`), so attainment transfers
from `exists_flatteningProfile_coordProj_eq_mul_of_le`.  The
simplified formula is symmetric in rows and columns, so transposing
the scale function does not change the profile, and enlarging the
support can only raise it. -/

/-- **Every diagonal rung is attained**: for every `k ≤ n` there is a
scale function whose diagonal scaled profile is exactly `n * k`. -/
theorem exists_scaledFlatteningProfile_diagTransform_eq_mul_of_le
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    [DecidableEq K] (hk : k ≤ n) :
    ∃ d : Fin n × Fin n → K,
      scaledFlatteningProfile (K := K) (diagTransform d) = n * k := by
  obtain ⟨S, hS⟩ := exists_flatteningProfile_coordProj_eq_mul_of_le
    (K := K) hk
  refine ⟨fun x => if x ∈ S then (0 : K) else 1, ?_⟩
  rw [diagTransform_indicator_eq_coordProj,
    scaledFlatteningProfile_coordProj]
  exact hS

/-- **The exact set of diagonal scaled profiles**: a natural number
is the scaled profile of some diagonal substitution iff it is
`n * k` for some `k ≤ n`.  The forward direction reads the rung off
the simplified formula; attainment is the previous theorem. -/
theorem mem_setOf_scaledFlatteningProfile_diagTransform_iff
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    [DecidableEq K] {v : ℕ} :
    (∃ d : Fin n × Fin n → K,
        scaledFlatteningProfile (K := K) (diagTransform d) = v) ↔
      ∃ k ≤ n, v = n * k := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [scaledFlatteningProfile_diagTransform_eq]
    refine ⟨max (Finset.univ.filter
          (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
        (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card, ?_, rfl⟩
    apply max_le
    · have h := Finset.card_le_card
        (Finset.filter_subset (fun r₀ => ∃ t, d (t, r₀) ≠ 0)
          Finset.univ)
      simpa using h
    · have h := Finset.card_le_card
        (Finset.filter_subset (fun t₀ => ∃ q, d (t₀, q) ≠ 0)
          Finset.univ)
      simpa using h
  · rintro ⟨k, hk, rfl⟩
    exact exists_scaledFlatteningProfile_diagTransform_eq_mul_of_le
      (K := K) hk

/-- **Transpose symmetry, diagonal case**: transposing the scale
function swaps the rows and columns meeting the support, so the
scaled profile is unchanged. -/
theorem scaledFlatteningProfile_diagTransform_swap {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K)
        (diagTransform (fun x => d (x.2, x.1))) =
      scaledFlatteningProfile (K := K) (diagTransform d) := by
  rw [scaledFlatteningProfile_diagTransform_eq,
    scaledFlatteningProfile_diagTransform_eq, max_comm]

/-- **Support monotonicity, diagonal case**: if every nonzero scale
of `d` is also nonzero for `e`, the scaled profile of `diagTransform
d` is at most that of `diagTransform e`.  Only the zero pattern
matters, and a larger support meets at least as many rows and
columns. -/
theorem scaledFlatteningProfile_diagTransform_mono {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K]
    {d e : Fin n × Fin n → K}
    (h : ∀ x, d x ≠ 0 → e x ≠ 0) :
    scaledFlatteningProfile (K := K) (diagTransform d) ≤
      scaledFlatteningProfile (K := K) (diagTransform e) := by
  rw [scaledFlatteningProfile_diagTransform_eq,
    scaledFlatteningProfile_diagTransform_eq]
  apply Nat.mul_le_mul_left
  apply max_le_max
  · apply Finset.card_le_card
    intro r₀ hr₀
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hr₀).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ r₀, t, h (t, r₀) ht⟩
  · apply Finset.card_le_card
    intro t₀ ht₀
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp ht₀).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ t₀, q, h (t₀, q) hq⟩

#print axioms exists_scaledFlatteningProfile_diagTransform_eq_mul_of_le
#print axioms mem_setOf_scaledFlatteningProfile_diagTransform_iff
#print axioms scaledFlatteningProfile_diagTransform_swap
#print axioms scaledFlatteningProfile_diagTransform_mono

/-! ### Diagonal profile below the ceiling: missing rows and columns

The simplified formula reads the drop from the ceiling directly off
the support: the profile is below `n * n` iff some column and some
row both miss the support entirely, it is at most `n * (n - k)` iff
at least `k` columns and at least `k` rows miss the support, and a
profile of at most `n * k` confines the support to a `k × k` box.
This is the diagonal mirror of the coordinate cross condition
(`flatteningProfile_coordProj_lt_sq_iff`): there the killed set had
to contain a cross, here the surviving support has to avoid one. -/

/-- **Below the ceiling, diagonal case**: for `n > 0` the scaled
profile of a diagonal substitution is below `n * n` iff some column
and some row both miss the support entirely. -/
theorem scaledFlatteningProfile_diagTransform_lt_sq_iff {n : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) < n * n ↔
      (∃ r₀, ∀ t, d (t, r₀) = 0) ∧ (∃ t₀, ∀ q, d (t₀, q) = 0) := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  set B := Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0) with hB
  set C := Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0) with hC
  have hBn : B.card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun r₀ => ∃ t, d (t, r₀) ≠ 0)
        Finset.univ)
    simpa [hB] using h
  have hCn : C.card ≤ n := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun t₀ => ∃ q, d (t₀, q) ≠ 0)
        Finset.univ)
    simpa [hC] using h
  constructor
  · intro h
    have hmax : max B.card C.card < n :=
      (Nat.mul_lt_mul_left hn).mp h
    have hBlt : B.card < n := lt_of_le_of_lt (le_max_left _ _) hmax
    have hClt : C.card < n := lt_of_le_of_lt (le_max_right _ _) hmax
    constructor
    · by_contra hcon
      push_neg at hcon
      have hBeq : B = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro r₀
        obtain ⟨t, ht⟩ := hcon r₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, t, ht⟩
      rw [hBeq] at hBlt
      simp at hBlt
    · by_contra hcon
      push_neg at hcon
      have hCeq : C = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro t₀
        obtain ⟨q, hq⟩ := hcon t₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, q, hq⟩
      rw [hCeq] at hClt
      simp at hClt
  · rintro ⟨⟨r₀, hr₀⟩, ⟨t₀, ht₀⟩⟩
    have hBlt : B.card < n := by
      have hsub : B ⊆ Finset.univ.erase r₀ := by
        intro r hr
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ r⟩
        intro he
        subst he
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hr).2
        exact ht (hr₀ t)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hClt : C.card < n := by
      have hsub : C ⊆ Finset.univ.erase t₀ := by
        intro t ht
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ t⟩
        intro he
        subst he
        obtain ⟨q, hq⟩ := (Finset.mem_filter.mp ht).2
        exact hq (ht₀ q)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ t₀),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    exact (Nat.mul_lt_mul_left hn).mpr (max_lt hBlt hClt)

/-- **Each diagonal rung, missing-line form**: for `k ≤ n` the scaled
profile of a diagonal substitution is at most `n * (n - k)` iff at
least `k` columns and at least `k` rows miss the support entirely.
Missing a line is the only way down the ladder, on both sides. -/
theorem scaledFlatteningProfile_diagTransform_le_iff {n k : ℕ}
    {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (hk : k ≤ n) (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) ≤ n * (n - k) ↔
      k ≤ (Finset.univ.filter
            (fun r₀ => ¬ ∃ t, d (t, r₀) ≠ 0)).card ∧
        k ≤ (Finset.univ.filter
            (fun t₀ => ¬ ∃ q, d (t₀, q) ≠ 0)).card := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  have hB := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ) (p := fun r₀ => ∃ t, d (t, r₀) ≠ 0)
  have hC := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ) (p := fun t₀ => ∃ q, d (t₀, q) ≠ 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hB hC
  constructor
  · intro h
    have hmax : max (Finset.univ.filter
          (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
        (Finset.univ.filter
          (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤ n - k :=
      Nat.le_of_mul_le_mul_left h hn
    have h1 := le_trans (le_max_left _ _) hmax
    have h2 := le_trans (le_max_right _ _) hmax
    omega
  · intro h
    apply Nat.mul_le_mul_left
    apply max_le <;> omega

/-- **Small profile confines the support**: if the scaled profile of
a diagonal substitution is at most `n * k` (with `n > 0`), the
support has at most `k * k` points: it lies in the product of the
rows and columns meeting it, each of size at most `k`.  For `n = 3`,
a profile below the ceiling `9` leaves at most `4` nonzero scales. -/
theorem card_support_le_sq_of_scaledFlatteningProfile_diagTransform_le
    {n k : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) {d : Fin n × Fin n → K}
    (h : scaledFlatteningProfile (K := K) (diagTransform d) ≤ n * k) :
    (Finset.univ.filter (fun x => d x ≠ 0)).card ≤ k * k := by
  rw [scaledFlatteningProfile_diagTransform_eq] at h
  have hmax : max (Finset.univ.filter
        (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
      (Finset.univ.filter
        (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤ k :=
    Nat.le_of_mul_le_mul_left h hn
  have hB : (Finset.univ.filter
      (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card ≤ k :=
    le_trans (le_max_left _ _) hmax
  have hC : (Finset.univ.filter
      (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤ k :=
    le_trans (le_max_right _ _) hmax
  have hsub : Finset.univ.filter (fun x => d x ≠ 0) ⊆
      (Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0)) ×ˢ
        (Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0)) := by
    intro x hx
    have hdx : d x ≠ 0 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2, hdx⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ x.2, x.1, hdx⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product] at hcard
  exact le_trans hcard (Nat.mul_le_mul hC hB)

#print axioms scaledFlatteningProfile_diagTransform_lt_sq_iff
#print axioms scaledFlatteningProfile_diagTransform_le_iff
#print axioms card_support_le_sq_of_scaledFlatteningProfile_diagTransform_le

/-- The columns meeting the support are the second coordinates of
support points, so there are at most as many as support points. -/
theorem card_columns_meeting_support_le {n : ℕ} {K : Type*}
    [CommRing K] [DecidableEq K] (d : Fin n × Fin n → K) :
    (Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card ≤
      (Finset.univ.filter (fun x => d x ≠ 0)).card := by
  have himg : Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0) =
      (Finset.univ.filter (fun x => d x ≠ 0)).image Prod.snd := by
    ext r₀
    constructor
    · intro hr
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_image.mpr
        ⟨(t, r₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    · intro hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x.1, (Finset.mem_filter.mp hx).2⟩
  rw [himg]
  exact Finset.card_image_le

/-- The rows meeting the support are the first coordinates of
support points, so there are at most as many as support points. -/
theorem card_rows_meeting_support_le {n : ℕ} {K : Type*}
    [CommRing K] [DecidableEq K] (d : Fin n × Fin n → K) :
    (Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card ≤
      (Finset.univ.filter (fun x => d x ≠ 0)).card := by
  have himg : Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0) =
      (Finset.univ.filter (fun x => d x ≠ 0)).image Prod.fst := by
    ext t₀
    constructor
    · intro ht
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp ht).2
      exact Finset.mem_image.mpr
        ⟨(t₀, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · intro ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩
  rw [himg]
  exact Finset.card_image_le

/-- **Large profile needs a large support**: the scaled profile of a
diagonal substitution is at most `n` times the number of nonzero
scales.  In particular the ceiling `n * n` (for `n = 3`, profile `9`)
needs at least `n` nonzero scales — one full row or column of support
is the cheapest way up, matching the confinement bound
`card_support_le_sq_of_scaledFlatteningProfile_diagTransform_le`
from the other side. -/
theorem scaledFlatteningProfile_diagTransform_le_mul_card_support
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K) (diagTransform d) ≤
      n * (Finset.univ.filter (fun x => d x ≠ 0)).card := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  apply Nat.mul_le_mul_left
  exact max_le (card_columns_meeting_support_le d)
    (card_rows_meeting_support_le d)

/-- **Each rung needs its support**: if the scaled profile of a
diagonal substitution is at least `n * k` (with `n > 0`), at least
`k` scales are nonzero.  For `n = 3`: profile `9` needs `≥ 3`
nonzero scales, profile `6` needs `≥ 2`. -/
theorem le_card_support_of_mul_le_scaledFlatteningProfile_diagTransform
    {n k : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) {d : Fin n × Fin n → K}
    (h : n * k ≤ scaledFlatteningProfile (K := K) (diagTransform d)) :
    k ≤ (Finset.univ.filter (fun x => d x ≠ 0)).card := by
  have hle := scaledFlatteningProfile_diagTransform_le_mul_card_support d
  exact Nat.le_of_mul_le_mul_left (le_trans h hle) hn

#print axioms card_columns_meeting_support_le
#print axioms card_rows_meeting_support_le
#print axioms scaledFlatteningProfile_diagTransform_le_mul_card_support
#print axioms le_card_support_of_mul_le_scaledFlatteningProfile_diagTransform

/-- **Each rung is attained with exactly `k` nonzero scales**: for
`k ≤ n` there is a diagonal substitution whose support has exactly
`k` points and whose scaled profile is exactly `n * k` — take unit
scales on `k` diagonal points.  So the bound
`scaledFlatteningProfile_diagTransform_le_mul_card_support` is sharp
at every rung, and the ceiling `n * n` is attained with exactly `n`
nonzero scales, matching
`le_card_support_of_mul_le_scaledFlatteningProfile_diagTransform`. -/
theorem exists_diagTransform_card_support_eq_and_profile_eq_mul
    {n k : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    [DecidableEq K] (hk : k ≤ n) :
    ∃ d : Fin n × Fin n → K,
      (Finset.univ.filter (fun x => d x ≠ 0)).card = k ∧
        scaledFlatteningProfile (K := K) (diagTransform d) = n * k := by
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k) (by simp [hk])
  refine ⟨fun x => if x.2 = x.1 ∧ x.1 ∈ P then (1 : K) else 0, ?_, ?_⟩
  · have hsupp : Finset.univ.filter
        (fun x : Fin n × Fin n =>
          (if x.2 = x.1 ∧ x.1 ∈ P then (1 : K) else 0) ≠ 0) =
        P.image (fun t => (t, t)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hx
        by_cases h : x.2 = x.1 ∧ x.1 ∈ P
        · exact ⟨x.1, h.2, by ext <;> simp [h.1]⟩
        · simp [h] at hx
      · rintro ⟨t, ht, rfl⟩
        simp [ht]
    rw [hsupp, Finset.card_image_of_injective _ (fun a b h =>
      (Prod.mk.injEq ..).mp h |>.1), hP]
  · rw [scaledFlatteningProfile_diagTransform_eq]
    have hcol : Finset.univ.filter
        (fun r₀ : Fin n => ∃ t,
          (if r₀ = t ∧ t ∈ P then (1 : K) else 0) ≠ 0) = P := by
      ext r₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩
        by_cases h : r₀ = t ∧ t ∈ P
        · rw [h.1]; exact h.2
        · simp [h] at ht
      · intro hr
        exact ⟨r₀, by simp [hr]⟩
    have hrow : Finset.univ.filter
        (fun t₀ : Fin n => ∃ q,
          (if q = t₀ ∧ t₀ ∈ P then (1 : K) else 0) ≠ 0) = P := by
      ext t₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq⟩
        by_cases h : q = t₀ ∧ t₀ ∈ P
        · exact h.2
        · simp [h] at hq
      · intro ht
        exact ⟨t₀, by simp [ht]⟩
    rw [hcol, hrow, hP, max_self]

/-- **The ceiling is attained with exactly `n` nonzero scales**:
some diagonal substitution has scaled profile `n * n` and support
of size exactly `n`, so the lower bound on the support size at the
ceiling cannot be improved. -/
theorem exists_diagTransform_profile_eq_sq_and_card_support_eq
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    [DecidableEq K] :
    ∃ d : Fin n × Fin n → K,
      scaledFlatteningProfile (K := K) (diagTransform d) = n * n ∧
        (Finset.univ.filter (fun x => d x ≠ 0)).card = n := by
  obtain ⟨d, hcard, hprof⟩ :=
    exists_diagTransform_card_support_eq_and_profile_eq_mul
      (K := K) (n := n) (k := n) le_rfl
  exact ⟨d, hprof, hcard⟩

#print axioms exists_diagTransform_card_support_eq_and_profile_eq_mul
#print axioms exists_diagTransform_profile_eq_sq_and_card_support_eq

/-- **One nonzero scale already gives the first rung**: if exactly one
scale is nonzero, exactly one column and one row meet the support, so
the scaled profile of the diagonal substitution is exactly `n`
(for `n = 3`, profile `3`).  Together with
`scaledFlatteningProfile_diagTransform_eq_zero_iff` this pins the
bottom two values of the diagonal ladder by support size alone. -/
theorem scaledFlatteningProfile_diagTransform_eq_of_card_support_eq_one
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    {d : Fin n × Fin n → K}
    (h : (Finset.univ.filter (fun x => d x ≠ 0)).card = 1) :
    scaledFlatteningProfile (K := K) (diagTransform d) = n := by
  rw [scaledFlatteningProfile_diagTransform_eq]
  have hcol : (Finset.univ.filter
      (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card = 1 := by
    apply le_antisymm
    · calc (Finset.univ.filter (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
          ≤ (Finset.univ.filter (fun x => d x ≠ 0)).card :=
            card_columns_meeting_support_le d
        _ = 1 := h
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h]; exact one_pos)
      have hdx : d x ≠ 0 := (Finset.mem_filter.mp hx).2
      apply Finset.card_pos.mpr
      exact ⟨x.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x.1, hdx⟩⟩
  have hrow : (Finset.univ.filter
      (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card = 1 := by
    apply le_antisymm
    · calc (Finset.univ.filter (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card
          ≤ (Finset.univ.filter (fun x => d x ≠ 0)).card :=
            card_rows_meeting_support_le d
        _ = 1 := h
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h]; exact one_pos)
      have hdx : d x ≠ 0 := (Finset.mem_filter.mp hx).2
      apply Finset.card_pos.mpr
      exact ⟨x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x.2, hdx⟩⟩
  rw [hcol, hrow, max_self, Nat.mul_one]

/-- **Small support caps the profile**: at most `k` nonzero scales
give scaled profile at most `n * k` — the contrapositive form of
`le_card_support_of_mul_le_scaledFlatteningProfile_diagTransform`
at the level of an upper bound on the support. -/
theorem scaledFlatteningProfile_diagTransform_le_of_card_support_le
    {n k : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    {d : Fin n × Fin n → K}
    (h : (Finset.univ.filter (fun x => d x ≠ 0)).card ≤ k) :
    scaledFlatteningProfile (K := K) (diagTransform d) ≤ n * k :=
  le_trans (scaledFlatteningProfile_diagTransform_le_mul_card_support d)
    (Nat.mul_le_mul_left n h)

/-- **A single nonzero scale is already visible**: if some scale is
nonzero, the scaled profile is at least `n` — the
diagonal ladder has no values strictly between `0` and `n`, matching
the gap at the ceiling (`n = 3`: no profile `1` or `2`, just as
there is no `7` or `8`). -/
theorem le_scaledFlatteningProfile_diagTransform_of_exists_ne_zero
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    {d : Fin n × Fin n → K} (h : ∃ x, d x ≠ 0) :
    n ≤ scaledFlatteningProfile (K := K) (diagTransform d) := by
  obtain ⟨x, hx⟩ := h
  rw [scaledFlatteningProfile_diagTransform_eq]
  have hcol : 1 ≤ (Finset.univ.filter
      (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card :=
    Finset.card_pos.mpr ⟨x.2, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x.1, hx⟩⟩
  calc n = n * 1 := (Nat.mul_one n).symm
    _ ≤ n * max (Finset.univ.filter
            (fun r₀ => ∃ t, d (t, r₀) ≠ 0)).card
          (Finset.univ.filter
            (fun t₀ => ∃ q, d (t₀, q) ≠ 0)).card :=
        Nat.mul_le_mul_left n (le_trans hcol (le_max_left _ _))

#print axioms scaledFlatteningProfile_diagTransform_eq_of_card_support_eq_one
#print axioms scaledFlatteningProfile_diagTransform_le_of_card_support_le
#print axioms le_scaledFlatteningProfile_diagTransform_of_exists_ne_zero

/-! ### Diagonal profile depends only on the support

The simplified formula reads the diagonal scaled profile off the
support alone, so two scale functions with the same support have the
same profile, rescaling every scale by a fixed nonzero constant
changes nothing, and composing two diagonal substitutions can only
lower (never raise) the profile below either factor's: the support
of the pointwise product is contained in each factor's support, and
over a ring without zero divisors it is exactly the intersection.
In particular a diagonal substitution's profile is already attained
by the 0/1 indicator of its support — the actual scale values are
invisible to the flattening profile, which is exactly why diagonal
substitutions alone cannot beat the ladder `0, n, 2n, …, n²`. -/

/-- **Same support, same profile**: if `d` and `e` vanish at exactly
the same points, their diagonal scaled profiles agree. -/
theorem scaledFlatteningProfile_diagTransform_eq_of_support_eq
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    {d e : Fin n × Fin n → K}
    (h : ∀ x, d x ≠ 0 ↔ e x ≠ 0) :
    scaledFlatteningProfile (K := K) (diagTransform d) =
      scaledFlatteningProfile (K := K) (diagTransform e) :=
  le_antisymm
    (scaledFlatteningProfile_diagTransform_mono
      (fun x hx => (h x).mp hx))
    (scaledFlatteningProfile_diagTransform_mono
      (fun x hx => (h x).mpr hx))

/-- **The indicator attains the profile**: replacing every nonzero
scale by `1` does not change the diagonal scaled profile. -/
theorem scaledFlatteningProfile_diagTransform_indicator
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] [DecidableEq K]
    (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K)
        (diagTransform (fun x => if d x ≠ 0 then (1 : K) else 0)) =
      scaledFlatteningProfile (K := K) (diagTransform d) := by
  apply scaledFlatteningProfile_diagTransform_eq_of_support_eq
  intro x
  by_cases hx : d x ≠ 0 <;> simp [hx]

/-- **Constant rescaling is invisible**: multiplying every scale by a
fixed nonzero constant (over a ring without zero divisors) does not
change the diagonal scaled profile. -/
theorem scaledFlatteningProfile_diagTransform_const_mul
    {n : ℕ} {K : Type*} [CommRing K] [NoZeroDivisors K] [DecidableEq K]
    {c : K} (hc : c ≠ 0) (d : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K)
        (diagTransform (fun x => c * d x)) =
      scaledFlatteningProfile (K := K) (diagTransform d) := by
  apply scaledFlatteningProfile_diagTransform_eq_of_support_eq
  intro x
  exact mul_ne_zero_iff_left hc

/-- **Composing diagonals only lowers the profile**: the scaled
profile of `diagTransform d ∘ diagTransform e` is at most the
minimum of the two factors' profiles, since the support of the
pointwise product is contained in each support. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_le_min
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d e : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform d) (diagTransform e)) ≤
      min (scaledFlatteningProfile (K := K) (diagTransform d))
        (scaledFlatteningProfile (K := K) (diagTransform e)) := by
  rw [composeTransform_diagTransform]
  apply le_min
  · apply scaledFlatteningProfile_diagTransform_mono
    intro x hx
    exact left_ne_zero_of_mul hx
  · apply scaledFlatteningProfile_diagTransform_mono
    intro x hx
    exact right_ne_zero_of_mul hx

/-- **Over a domain, composition is intersection of supports**: the
scaled profile of `diagTransform d ∘ diagTransform e` equals the
profile of the indicator of the common support. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_eq_indicator_inter
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] [NoZeroDivisors K]
    [DecidableEq K] (d e : Fin n × Fin n → K) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform d) (diagTransform e)) =
      scaledFlatteningProfile (K := K)
        (diagTransform
          (fun x => if d x ≠ 0 ∧ e x ≠ 0 then (1 : K) else 0)) := by
  rw [composeTransform_diagTransform]
  apply scaledFlatteningProfile_diagTransform_eq_of_support_eq
  intro x
  constructor
  · intro hmul
    rw [if_pos ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩]
    exact one_ne_zero
  · intro hind
    by_cases h : d x ≠ 0 ∧ e x ≠ 0
    · exact mul_ne_zero h.1 h.2
    · rw [if_neg h] at hind
      exact absurd rfl hind

#print axioms scaledFlatteningProfile_diagTransform_eq_of_support_eq
#print axioms scaledFlatteningProfile_diagTransform_indicator
#print axioms scaledFlatteningProfile_diagTransform_const_mul
#print axioms scaledFlatteningProfile_composeTransform_diagTransform_le_min
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_eq_indicator_inter

/-! ### Diagonal substitution composed with coordinate killing

Coordinate killing is itself the diagonal substitution with the
indicator scale (`diagTransform_indicator_eq_coordProj`), so the
support-intersection picture applies verbatim: scaling and killing
commute, the composite is the diagonal substitution whose scale is
`d` masked to the complement of `S`, and its scaled profile is read
off the masked support — at most the minimum of the two factors'
profiles.  In particular no ordering of "rescale, then kill" versus
"kill, then rescale" can beat the ladder. -/

/-- **Scaling after killing is masked scaling**:
`diagTransform d ∘ coordProj S` is the diagonal substitution with
scale `d` on the complement of `S` and `0` on `S`. -/
theorem composeTransform_diagTransform_coordProj {n : ℕ}
    {K : Type*} [CommRing K] (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    composeTransform (diagTransform (K := K) d) (coordProj (K := K) S) =
      diagTransform (K := K) (fun x => if x ∈ S then 0 else d x) := by
  rw [← diagTransform_indicator_eq_coordProj,
    composeTransform_diagTransform]
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

/-- **Killing after scaling is the same masked scaling**:
`coordProj S ∘ diagTransform d` is the diagonal substitution with
scale `d` on the complement of `S` and `0` on `S`. -/
theorem composeTransform_coordProj_diagTransform {n : ℕ}
    {K : Type*} [CommRing K] (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    composeTransform (coordProj (K := K) S) (diagTransform (K := K) d) =
      diagTransform (K := K) (fun x => if x ∈ S then 0 else d x) := by
  rw [← diagTransform_indicator_eq_coordProj,
    composeTransform_diagTransform]
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

/-- **Scaling and coordinate killing commute.** -/
theorem composeTransform_diagTransform_coordProj_comm {n : ℕ}
    {K : Type*} [CommRing K] (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    composeTransform (diagTransform (K := K) d) (coordProj (K := K) S) =
      composeTransform (coordProj (K := K) S)
        (diagTransform (K := K) d) := by
  rw [composeTransform_diagTransform_coordProj,
    composeTransform_coordProj_diagTransform]

/-- **Profile of scaling composed with killing**: it is the diagonal
profile of the masked scale, i.e. `n` times the larger of the numbers
of columns and rows meeting the support of `d` outside `S`. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) =
      n * max (Finset.univ.filter
            (fun r₀ => ∃ t, (t, r₀) ∉ S ∧ d (t, r₀) ≠ 0)).card
          (Finset.univ.filter
            (fun t₀ => ∃ q, (t₀, q) ∉ S ∧ d (t₀, q) ≠ 0)).card := by
  rw [composeTransform_diagTransform_coordProj,
    scaledFlatteningProfile_diagTransform_eq]
  congr 2 <;> congr 1 <;> ext y <;> simp [and_comm]

/-- **Masking only lowers the profile**: the scaled profile of
scaling composed with coordinate killing (either order) is at most
the minimum of the diagonal profile and the coordinate profile. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_min
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] [DecidableEq K]
    (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) ≤
      min (scaledFlatteningProfile (K := K) (diagTransform d))
        (scaledFlatteningProfile (K := K) (coordProj S)) := by
  rw [composeTransform_diagTransform_coordProj,
    ← diagTransform_indicator_eq_coordProj]
  apply le_min
  · apply scaledFlatteningProfile_diagTransform_mono
    intro x hx
    by_cases hxS : x ∈ S
    · rw [if_pos hxS] at hx
      exact absurd rfl hx
    · rwa [if_neg hxS] at hx
  · apply scaledFlatteningProfile_diagTransform_mono
    intro x hx
    by_cases hxS : x ∈ S
    · rw [if_pos hxS] at hx
      exact absurd rfl hx
    · simp [hxS]

#print axioms composeTransform_diagTransform_coordProj
#print axioms composeTransform_coordProj_diagTransform
#print axioms composeTransform_diagTransform_coordProj_comm
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_min

/-- **Killing more only lowers the masked profile**: if `S ⊆ T`
then scaling masked by `T` has scaled profile at most scaling
masked by `S`. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_antitone
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) {S T : Finset (Fin n × Fin n)}
    (hST : S ⊆ T) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) T)) ≤
      scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) := by
  rw [composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj]
  apply scaledFlatteningProfile_diagTransform_mono
  intro x hx
  by_cases hxT : x ∈ T
  · rw [if_pos hxT] at hx
    exact absurd rfl hx
  · have hxS : x ∉ S := fun h => hxT (hST h)
    rw [if_neg hxS]
    rwa [if_neg hxT] at hx

/-- **Bottom rung, masked case**: for `n > 0` the masked profile
is `0` iff every nonzero scale is killed, i.e. the support of `d`
is contained in `S`. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_eq_zero_iff
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) = 0 ↔
      ∀ x, d x ≠ 0 → x ∈ S := by
  rw [composeTransform_diagTransform_coordProj,
    scaledFlatteningProfile_diagTransform_eq_zero_iff hn]
  constructor
  · intro h x hdx
    by_contra hxS
    exact hdx (by rw [← h x, if_neg hxS])
  · intro h x
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
    · rw [if_neg hxS]
      by_contra hdx
      exact hxS (h x hdx)

/-- **Ladder, masked case**: for `⟨3,3,3⟩` scaling composed with
coordinate killing (either order) still takes only the values
`0, 3, 6, 9`. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_three_mem
    {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin 3 × Fin 3 → K) (S : Finset (Fin 3 × Fin 3)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) ∈
      ({0, 3, 6, 9} : Finset ℕ) := by
  rw [composeTransform_diagTransform_coordProj]
  exact scaledFlatteningProfile_diagTransform_three_mem _

/-- **Ceiling, masked case**: for `n > 0` the masked profile
attains `n * n` iff every column, or every row, contains a
nonzero scale outside the killed set `S`. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_eq_sq_iff
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) = n * n ↔
      (∀ r₀, ∃ t, (t, r₀) ∉ S ∧ d (t, r₀) ≠ 0) ∨
        (∀ t₀, ∃ q, (t₀, q) ∉ S ∧ d (t₀, q) ≠ 0) := by
  rw [composeTransform_diagTransform_coordProj,
    scaledFlatteningProfile_diagTransform_eq_sq_iff hn]
  constructor
  · rintro (h | h)
    · left
      intro r₀
      obtain ⟨t, ht⟩ := h r₀
      by_cases hxS : (t, r₀) ∈ S
      · rw [if_pos hxS] at ht
        exact absurd rfl ht
      · exact ⟨t, hxS, by rwa [if_neg hxS] at ht⟩
    · right
      intro t₀
      obtain ⟨q, hq⟩ := h t₀
      by_cases hxS : (t₀, q) ∈ S
      · rw [if_pos hxS] at hq
        exact absurd rfl hq
      · exact ⟨q, hxS, by rwa [if_neg hxS] at hq⟩
  · rintro (h | h)
    · left
      intro r₀
      obtain ⟨t, hxS, ht⟩ := h r₀
      exact ⟨t, by rwa [if_neg hxS]⟩
    · right
      intro t₀
      obtain ⟨q, hxS, hq⟩ := h t₀
      exact ⟨q, by rwa [if_neg hxS]⟩

#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_antitone
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_eq_zero_iff
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_three_mem
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_eq_sq_iff

/-- **Below the ceiling, masked case**: for `n > 0` the masked
profile is below `n * n` iff some column and some row are both
entirely killed or zero. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_lt_sq_iff
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) < n * n ↔
      (∃ r₀, ∀ t, (t, r₀) ∈ S ∨ d (t, r₀) = 0) ∧
        (∃ t₀, ∀ q, (t₀, q) ∈ S ∨ d (t₀, q) = 0) := by
  have key : ∀ x : Fin n × Fin n,
      (if x ∈ S then (0 : K) else d x) = 0 ↔ x ∈ S ∨ d x = 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [composeTransform_diagTransform_coordProj,
    scaledFlatteningProfile_diagTransform_lt_sq_iff hn]
  constructor
  · rintro ⟨⟨r₀, hr₀⟩, ⟨t₀, ht₀⟩⟩
    exact ⟨⟨r₀, fun t => (key (t, r₀)).mp (hr₀ t)⟩,
      ⟨t₀, fun q => (key (t₀, q)).mp (ht₀ q)⟩⟩
  · rintro ⟨⟨r₀, hr₀⟩, ⟨t₀, ht₀⟩⟩
    exact ⟨⟨r₀, fun t => (key (t, r₀)).mpr (hr₀ t)⟩,
      ⟨t₀, fun q => (key (t₀, q)).mpr (ht₀ q)⟩⟩

/-- **Each masked rung, missing-line form**: for `k ≤ n` the masked
profile is at most `n * (n - k)` iff at least `k` columns and at
least `k` rows contain no surviving nonzero scale. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_iff
    {n k : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) (hk : k ≤ n) (d : Fin n × Fin n → K)
    (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) ≤ n * (n - k) ↔
      k ≤ (Finset.univ.filter
            (fun r₀ => ¬ ∃ t, (t, r₀) ∉ S ∧ d (t, r₀) ≠ 0)).card ∧
        k ≤ (Finset.univ.filter
            (fun t₀ => ¬ ∃ q, (t₀, q) ∉ S ∧ d (t₀, q) ≠ 0)).card := by
  have key : ∀ x : Fin n × Fin n,
      (if x ∈ S then (0 : K) else d x) ≠ 0 ↔ x ∉ S ∧ d x ≠ 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [composeTransform_diagTransform_coordProj,
    scaledFlatteningProfile_diagTransform_le_iff hn hk]
  have h1 : Finset.univ.filter
        (fun r₀ => ¬ ∃ t,
          (if (t, r₀) ∈ S then (0 : K) else d (t, r₀)) ≠ 0) =
      Finset.univ.filter
        (fun r₀ => ¬ ∃ t, (t, r₀) ∉ S ∧ d (t, r₀) ≠ 0) := by
    ext r₀
    simp [key]
  have h2 : Finset.univ.filter
        (fun t₀ => ¬ ∃ q,
          (if (t₀, q) ∈ S then (0 : K) else d (t₀, q)) ≠ 0) =
      Finset.univ.filter
        (fun t₀ => ¬ ∃ q, (t₀, q) ∉ S ∧ d (t₀, q) ≠ 0) := by
    ext t₀
    simp [key]
  rw [h1, h2]

/-- **Small masked profile confines the surviving support**: if the
masked profile is at most `n * k` (with `n > 0`), at most `k * k`
nonzero scales survive outside `S`.  For `n = 3`, a masked profile
below the ceiling `9` leaves at most `4` surviving nonzero scales. -/
theorem card_surviving_support_le_sq_of_scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le
    {n k : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (hn : 0 < n) {d : Fin n × Fin n → K}
    {S : Finset (Fin n × Fin n)}
    (h : scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) ≤ n * k) :
    (Finset.univ.filter (fun x => x ∉ S ∧ d x ≠ 0)).card ≤ k * k := by
  have key : ∀ x : Fin n × Fin n,
      (if x ∈ S then (0 : K) else d x) ≠ 0 ↔ x ∉ S ∧ d x ≠ 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [composeTransform_diagTransform_coordProj] at h
  have h' := card_support_le_sq_of_scaledFlatteningProfile_diagTransform_le
    hn h
  have hfilter : Finset.univ.filter
        (fun x => (if x ∈ S then (0 : K) else d x) ≠ 0) =
      Finset.univ.filter (fun x => x ∉ S ∧ d x ≠ 0) := by
    ext x
    simp [key]
  rwa [hfilter] at h'

/-- **Large masked profile needs a large surviving support**: the
masked profile is at most `n` times the number of nonzero scales
surviving outside `S`.  In particular the ceiling `n * n` needs at
least `n` surviving nonzero scales. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_mul_card_surviving_support
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) ≤
      n * (Finset.univ.filter (fun x => x ∉ S ∧ d x ≠ 0)).card := by
  have key : ∀ x : Fin n × Fin n,
      (if x ∈ S then (0 : K) else d x) ≠ 0 ↔ x ∉ S ∧ d x ≠ 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [composeTransform_diagTransform_coordProj]
  have h' := scaledFlatteningProfile_diagTransform_le_mul_card_support
    (K := K) (fun x => if x ∈ S then 0 else d x)
  have hfilter : Finset.univ.filter
        (fun x => (if x ∈ S then (0 : K) else d x) ≠ 0) =
      Finset.univ.filter (fun x => x ∉ S ∧ d x ≠ 0) := by
    ext x
    simp [key]
  rwa [hfilter] at h'

#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_lt_sq_iff
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_iff
#print axioms
  card_surviving_support_le_sq_of_scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_mul_card_surviving_support

/-! ### Masked diagonal profile: transpose, monotonicity, closure, values

The masked family is closed under the operations already studied for
the diagonal family: transposing both the scale and the killed set,
enlarging the support, and masking twice (which is masking by the
union).  Its value set is the same ladder `n * k`, `k ≤ n`, already
attained with no killing at all. -/

/-- **Transpose symmetry, masked case**: transposing the scale
function and the killed set leaves the masked profile unchanged. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_swap
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K)
            (fun x => d (x.2, x.1)))
          (coordProj (K := K)
            (Finset.univ.filter (fun x => (x.2, x.1) ∈ S)))) =
      scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) := by
  rw [composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj,
    ← scaledFlatteningProfile_diagTransform_swap
      (fun x => if x ∈ S then (0 : K) else d x)]
  congr 2
  funext x
  by_cases hx : (x.2, x.1) ∈ S <;> simp [hx]

/-- **Support monotonicity, masked case**: with the same killed set,
enlarging the support of the scale can only raise the masked
profile. -/
theorem scaledFlatteningProfile_composeTransform_diagTransform_coordProj_mono
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    {d e : Fin n × Fin n → K} (S : Finset (Fin n × Fin n))
    (h : ∀ x, d x ≠ 0 → e x ≠ 0) :
    scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) ≤
      scaledFlatteningProfile (K := K)
        (composeTransform (diagTransform (K := K) e)
          (coordProj (K := K) S)) := by
  rw [composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj]
  apply scaledFlatteningProfile_diagTransform_mono
  intro x hx
  by_cases hxS : x ∈ S
  · rw [if_pos hxS] at hx
    exact absurd rfl hx
  · rw [if_neg hxS]
    exact h x (by rwa [if_neg hxS] at hx)

/-- **Masking twice is masking by the union**: killing `S` and then
`T` (in either grouping) is the single masked scaling with killed
set `S ∪ T`. -/
theorem composeTransform_composeTransform_diagTransform_coordProj_coordProj
    {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n × Fin n → K) (S T : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S))
        (coordProj (K := K) T) =
      composeTransform (diagTransform (K := K) d)
        (coordProj (K := K) (S ∪ T)) := by
  rw [composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj]
  have hfun : (fun x => if x ∈ T then (0 : K)
        else if x ∈ S then 0 else d x) =
      (fun x => if x ∈ S ∪ T then (0 : K) else d x) := by
    funext x
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
      simp [hxS, hxT]
  rw [hfun]

/-- **The exact set of masked diagonal profiles**: a natural number
is the masked profile of some scale and killed set iff it is
`n * k` for some `k ≤ n`.  Attainment needs no killing (`S = ∅`);
the forward direction is the diagonal value set applied to the
masked scale. -/
theorem mem_setOf_scaledFlatteningProfile_composeTransform_diagTransform_coordProj_iff
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    [DecidableEq K] {v : ℕ} :
    (∃ (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)),
        scaledFlatteningProfile (K := K)
          (composeTransform (diagTransform (K := K) d)
            (coordProj (K := K) S)) = v) ↔
      ∃ k ≤ n, v = n * k := by
  constructor
  · rintro ⟨d, S, hv⟩
    rw [composeTransform_diagTransform_coordProj] at hv
    exact mem_setOf_scaledFlatteningProfile_diagTransform_iff.mp
      ⟨fun x => if x ∈ S then (0 : K) else d x, hv⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨d, hd⟩ :=
      exists_scaledFlatteningProfile_diagTransform_eq_mul_of_le
        (K := K) hk
    refine ⟨d, ∅, ?_⟩
    rw [composeTransform_diagTransform_coordProj]
    simpa using hd

#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_swap
#print axioms
  scaledFlatteningProfile_composeTransform_diagTransform_coordProj_mono
#print axioms
  composeTransform_composeTransform_diagTransform_coordProj_coordProj
#print axioms
  mem_setOf_scaledFlatteningProfile_composeTransform_diagTransform_coordProj_iff

/-! ### Two masked diagonal scalings compose inside the family

Masked scalings with different scales and different killed sets
still compose to a single masked scaling: scales multiply pointwise
and killed sets union.  Hence two masked scalings commute, the
composite profile is at most the minimum of the two profiles, and
over a domain it is read off the common surviving support. -/

/-- **Two masked scalings compose to one**: `(d masked by S)` after
`(e masked by T)` is the pointwise product scale masked by
`S ∪ T`. -/
theorem composeTransform_masked_diagTransform_coordProj
    {n : ℕ} {K : Type*} [CommRing K]
    (d e : Fin n × Fin n → K) (S T : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S))
        (composeTransform (diagTransform (K := K) e)
          (coordProj (K := K) T)) =
      composeTransform (diagTransform (K := K) (fun x => d x * e x))
        (coordProj (K := K) (S ∪ T)) := by
  rw [composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform]
  have hfun : (fun x => (if x ∈ S then (0 : K) else d x) *
        (if x ∈ T then 0 else e x)) =
      (fun x => if x ∈ S ∪ T then (0 : K) else d x * e x) := by
    funext x
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
      simp [hxS, hxT]
  rw [hfun]

/-- **Masked scalings commute**: the order of two masked diagonal
scalings does not matter, since pointwise multiplication and union
both commute. -/
theorem composeTransform_masked_diagTransform_coordProj_comm
    {n : ℕ} {K : Type*} [CommRing K]
    (d e : Fin n × Fin n → K) (S T : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S))
        (composeTransform (diagTransform (K := K) e)
          (coordProj (K := K) T)) =
      composeTransform
        (composeTransform (diagTransform (K := K) e)
          (coordProj (K := K) T))
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) := by
  rw [composeTransform_masked_diagTransform_coordProj,
    composeTransform_masked_diagTransform_coordProj,
    Finset.union_comm S T]
  have hfun : (fun x => d x * e x) = (fun x => e x * d x) := by
    funext x
    exact mul_comm (d x) (e x)
  rw [hfun]

/-- **Composing masked scalings only lowers the profile**: the
composite profile is at most the minimum of the two masked
profiles. -/
theorem scaledFlatteningProfile_composeTransform_masked_le_min
    {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (d e : Fin n × Fin n → K) (S T : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform
          (composeTransform (diagTransform (K := K) d)
            (coordProj (K := K) S))
          (composeTransform (diagTransform (K := K) e)
            (coordProj (K := K) T))) ≤
      min (scaledFlatteningProfile (K := K)
            (composeTransform (diagTransform (K := K) d)
              (coordProj (K := K) S)))
          (scaledFlatteningProfile (K := K)
            (composeTransform (diagTransform (K := K) e)
              (coordProj (K := K) T))) := by
  rw [composeTransform_masked_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj]
  apply le_min <;>
    apply scaledFlatteningProfile_diagTransform_mono <;>
    intro x hx
  · by_cases hxU : x ∈ S ∪ T
    · rw [if_pos hxU] at hx
      exact absurd rfl hx
    · rw [if_neg hxU] at hx
      rw [if_neg (fun hS => hxU (Finset.mem_union_left T hS))]
      exact left_ne_zero_of_mul hx
  · by_cases hxU : x ∈ S ∪ T
    · rw [if_pos hxU] at hx
      exact absurd rfl hx
    · rw [if_neg hxU] at hx
      rw [if_neg (fun hT => hxU (Finset.mem_union_right S hT))]
      exact right_ne_zero_of_mul hx

/-- **Over a domain, masked composition is common surviving
support**: the composite profile equals the profile of the
indicator of the coordinates where both scales are nonzero and
neither mask kills. -/
theorem scaledFlatteningProfile_composeTransform_masked_eq_indicator
    {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    [NoZeroDivisors K] [DecidableEq K]
    (d e : Fin n × Fin n → K) (S T : Finset (Fin n × Fin n)) :
    scaledFlatteningProfile (K := K)
        (composeTransform
          (composeTransform (diagTransform (K := K) d)
            (coordProj (K := K) S))
          (composeTransform (diagTransform (K := K) e)
            (coordProj (K := K) T))) =
      scaledFlatteningProfile (K := K)
        (diagTransform
          (fun x => if d x ≠ 0 ∧ e x ≠ 0 ∧ x ∉ S ∧ x ∉ T
            then (1 : K) else 0)) := by
  rw [composeTransform_masked_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj]
  apply scaledFlatteningProfile_diagTransform_eq_of_support_eq
  intro x
  constructor
  · intro hx
    by_cases hxU : x ∈ S ∪ T
    · rw [if_pos hxU] at hx
      exact absurd rfl hx
    · rw [if_neg hxU] at hx
      rw [Finset.mem_union, not_or] at hxU
      rw [if_pos ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx,
        hxU.1, hxU.2⟩]
      exact one_ne_zero
  · intro hx
    by_cases h : d x ≠ 0 ∧ e x ≠ 0 ∧ x ∉ S ∧ x ∉ T
    · rw [if_neg (by simp [h.2.2.1, h.2.2.2])]
      exact mul_ne_zero h.1 h.2.1
    · rw [if_neg h] at hx
      exact absurd rfl hx

#print axioms composeTransform_masked_diagTransform_coordProj
#print axioms composeTransform_masked_diagTransform_coordProj_comm
#print axioms scaledFlatteningProfile_composeTransform_masked_le_min
#print axioms
  scaledFlatteningProfile_composeTransform_masked_eq_indicator

/-! ### The masked diagonal family is a commutative monoid

Closure and commutativity above, plus the identity `(1, ∅)`, the
absorbing zero scale, and the threefold composition formula below,
say the masked diagonal substitutions form a commutative monoid
under `composeTransform`, with parameters multiplying pointwise and
killed sets unioning.  In particular iterating masked substitutions
never leaves the family and never raises the scaled profile. -/

/-- **The masked identity is the identity substitution**: scale `1`
everywhere and kill nothing. -/
theorem masked_diagTransform_one_empty
    {n : ℕ} {K : Type*} [CommRing K] :
    composeTransform (diagTransform (K := K) (fun _ => (1 : K)))
        (coordProj (K := K) (∅ : Finset (Fin n × Fin n))) =
      idTransform (n := n) (K := K) := by
  rw [composeTransform_diagTransform_coordProj]
  simp only [Finset.not_mem_empty, if_false]
  exact diagTransform_const_one

/-- **Masked identity on the left**: composing the masked identity
before a masked scaling changes nothing. -/
theorem composeTransform_masked_id_left
    {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform (diagTransform (K := K) (fun _ => (1 : K)))
          (coordProj (K := K) (∅ : Finset (Fin n × Fin n))))
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S)) =
      composeTransform (diagTransform (K := K) d)
        (coordProj (K := K) S) := by
  rw [composeTransform_masked_diagTransform_coordProj]
  simp only [Finset.empty_union, one_mul]

/-- **Masked identity on the right**: composing the masked identity
after a masked scaling changes nothing. -/
theorem composeTransform_masked_id_right
    {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n × Fin n → K) (S : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform (diagTransform (K := K) d)
          (coordProj (K := K) S))
        (composeTransform (diagTransform (K := K) (fun _ => (1 : K)))
          (coordProj (K := K) (∅ : Finset (Fin n × Fin n)))) =
      composeTransform (diagTransform (K := K) d)
        (coordProj (K := K) S) := by
  rw [composeTransform_masked_diagTransform_coordProj]
  simp only [Finset.union_empty, mul_one]

/-- **Zero scale absorbs**: a masked scaling with scale `0`
everywhere composed with any masked scaling is the zero diagonal
substitution, whatever the killed sets. -/
theorem composeTransform_masked_zero_absorbing
    {n : ℕ} {K : Type*} [CommRing K]
    (e : Fin n × Fin n → K) (S T : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform (diagTransform (K := K) (fun _ => (0 : K)))
          (coordProj (K := K) S))
        (composeTransform (diagTransform (K := K) e)
          (coordProj (K := K) T)) =
      diagTransform (K := K) (fun _ => (0 : K)) := by
  rw [composeTransform_masked_diagTransform_coordProj,
    composeTransform_diagTransform_coordProj]
  simp

/-- **Three masked scalings compose to one**: scales multiply
pointwise and killed sets union, in either association. -/
theorem composeTransform_masked_diagTransform_coordProj_triple
    {n : ℕ} {K : Type*} [CommRing K]
    (d e f : Fin n × Fin n → K)
    (S T U : Finset (Fin n × Fin n)) :
    composeTransform
        (composeTransform
          (composeTransform (diagTransform (K := K) d)
            (coordProj (K := K) S))
          (composeTransform (diagTransform (K := K) e)
            (coordProj (K := K) T)))
        (composeTransform (diagTransform (K := K) f)
          (coordProj (K := K) U)) =
      composeTransform
        (diagTransform (K := K) (fun x => d x * e x * f x))
        (coordProj (K := K) (S ∪ T ∪ U)) := by
  rw [composeTransform_assoc,
    composeTransform_masked_diagTransform_coordProj,
    composeTransform_masked_diagTransform_coordProj,
    Finset.union_assoc]
  simp only [← mul_assoc]

/-! ## One substitution step beyond flattening: the `S-1-rk1` layer

The infrastructure above never exhibits a concrete non-coordinate
substitution adapted to a hypothetical decomposition.  This section
does, for the first layer of the capacity-and-profile stratification
(see `docs/capacity-profile.md`): killing the single first-factor
coordinate `(0, 0)` of `⟨3,3,3⟩` still leaves rank at least `14`
over any field, one substitution step (killing `5` terms) beyond
the flattening bound `9`.  The general form
(`sq_add_card_le_of_rankLE_coordProj_singleton_of_fst_ne`) works for
any `n`, any row `p0`, and any killed coordinate outside that row;
`fourteen_le_rank_S1_rk1` is the `n = 3` case.  The linear-algebra
heart is `exists_finset_card_eq_and_forall_exists_coeff`: an
independent family of coordinate vectors has an invertible
submatrix, so the substitution coefficients can be solved to kill
as many terms as there are coordinates. -/

/-- Choosing columns that see a linearly independent family: if
`v : ι → (Fin r → K)` is linearly independent, some set `J` of
`|ι|` coordinates already determines every vector in the span, in
the sense that any prescribed values on `J` are realised by a
combination of the `v u`.  This is the linear-algebra step of the
substitution method: the `U × J` submatrix is invertible. -/
theorem exists_finset_card_eq_and_forall_exists_coeff {K ι : Type*}
    [Field K] [Fintype ι] {r : ℕ} {v : ι → Fin r → K}
    (hv : LinearIndependent K v) :
    ∃ J : Finset (Fin r), J.card = Fintype.card ι ∧
      ∀ w : Fin r → K, ∃ α : ι → K, ∀ i ∈ J, w i = ∑ u, α u * v u i := by
  classical
  -- Choose `J` minimal such that the restricted family is independent.
  set P : Finset (Fin r) → Prop := fun J =>
    LinearIndependent K (fun u => fun i : J => v u i.1) with hP
  have hPuniv : P Finset.univ := by
    show LinearIndependent K (fun u => fun i : (Finset.univ : Finset (Fin r)) => v u i.1)
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg u
    refine hv g ?_ u
    funext i
    have hi := congrFun hg ⟨i, Finset.mem_univ i⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨J, hJmem, hJmin⟩ := Finset.exists_min_image
    (Finset.univ.filter P) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPuniv⟩⟩
  rw [Finset.mem_filter] at hJmem
  have hJ : P J := hJmem.2
  have hmin : ∀ J' : Finset (Fin r), P J' → J.card ≤ J'.card := by
    intro J' hJ'
    exact hJmin J' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩)
  -- `|ι| ≤ |J|`: the restricted family is independent in `K^J`.
  have hge : Fintype.card ι ≤ J.card := by
    have h := hJ.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  -- `|J| ≤ |ι|`: minimality produces, for each `j ∈ J`, a combination
  -- of the `v u` vanishing on `J \ {j}` but not at `j`; these are
  -- independent in the span.
  have hdep : ∀ j : J, ∃ α : ι → K,
      (∑ u, α u • (fun i : (J.erase j.1) => v u i.1)) = 0 ∧
      ∃ u, α u ≠ 0 := by
    intro j
    have hnot : ¬ P (J.erase j.1) := by
      intro hcon
      have hle := hmin _ hcon
      rw [Finset.card_erase_of_mem j.2] at hle
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j.1, j.2⟩
      omega
    exact Fintype.not_linearIndependent_iff.mp hnot
  choose α hαrel hαne using hdep
  set y : J → (Fin r → K) := fun j => ∑ u, α j u • v u with hy
  have hy_apply : ∀ (j : J) (i : Fin r), y j i = ∑ u, α j u * v u i := by
    intro j i
    simp [hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hy0 : ∀ (j : J) {i : Fin r}, i ∈ J → i ≠ j.1 → y j i = 0 := by
    intro j i hi hne
    rw [hy_apply]
    have h := congrFun (hαrel j) ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hyne : ∀ j : J, y j j.1 ≠ 0 := by
    intro j hj
    obtain ⟨u₀, hu₀⟩ := hαne j
    apply hu₀
    have hrel : (∑ u, α j u • (fun i : J => v u i.1)) = 0 := by
      funext ⟨i, hi⟩
      by_cases hne : i = j.1
      · subst hne
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy_apply] using hj
      · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy_apply]
          using hy0 j hi hne
    exact (Fintype.linearIndependent_iff.mp hJ) (α j) hrel u₀
  set S : Submodule K (Fin r → K) := Submodule.span K (Set.range v) with hS
  have hyS : ∀ j : J, y j ∈ S := by
    intro j
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨u, rfl⟩
  have hxli : LinearIndependent K (fun j : J => (⟨y j, hyS j⟩ : S)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j₀
    have hval : (∑ j, g j * y j j₀.1) = 0 := by
      have h := congrArg Subtype.val hg
      have h2 := congrFun h j₀.1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
    rw [Finset.sum_eq_single j₀] at hval
    · exact (mul_eq_zero.mp hval).resolve_right (hyne j₀)
    · intro j _ hjne
      rw [hy0 j j₀.2 (fun he => hjne (Subtype.ext he.symm)), mul_zero]
    · simp
  have hle : J.card ≤ Fintype.card ι := by
    have h := hxli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_eq_card_basis (Basis.span hv)] at h
    exact h
  have hcard : J.card = Fintype.card ι := le_antisymm hle hge
  refine ⟨J, hcard, ?_⟩
  -- Restriction `S → K^J` is injective between spaces of equal
  -- dimension, hence surjective.
  intro w
  let T : S →ₗ[K] (J → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := fun x z => rfl
      map_smul' := fun c x => rfl }
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    rw [LinearMap.ker_eq_bot']
    intro x hx
    -- Write `x` in the basis `Basis.span hv`.
    have hxeq : x = ∑ u, ((Basis.span hv).repr x u) • (Basis.span hv) u :=
      ((Basis.span hv).sum_repr x).symm
    have hcoeff : ∀ u, (Basis.span hv).repr x u = 0 := by
      have hrel : (∑ u, (Basis.span hv).repr x u •
          (fun i : J => v u i.1)) = 0 := by
        funext ⟨i, hi⟩
        have hxi : x.1 i = 0 := congrFun hx ⟨i, hi⟩
        have hsum : x.1 i = ∑ u, (Basis.span hv).repr x u * v u i := by
          conv_lhs => rw [hxeq]
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Basis.span_apply]
        rw [hxi] at hsum
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum.symm
      exact (Fintype.linearIndependent_iff.mp hJ) _ hrel
    rw [hxeq]
    simp [hcoeff]
  have hTrange : LinearMap.range T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hTinj,
      Module.finrank_eq_card_basis (Basis.span hv),
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
  obtain ⟨x, hx⟩ := by
    have : (fun i : J => w i.1) ∈ LinearMap.range T := by
      rw [hTrange]; exact Submodule.mem_top
    exact this
  refine ⟨fun u => (Basis.span hv).repr x u, ?_⟩
  intro i hi
  have hxi : x.1 i = w i := congrFun hx ⟨i, hi⟩
  rw [← hxi]
  conv_lhs => rw [((Basis.span hv).sum_repr x).symm]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Basis.span_apply]

/-- A first-factor transform, entrywise: only the first index is
summed over. -/
theorem transformTensor_first_factor_apply {n : ℕ} {K : Type*}
    [CommRing K] (P : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (T : Tensor3 n K) (x y z : Fin n × Fin n) :
    transformTensor P idTransform idTransform T x y z =
      ∑ x', P x x' * T x' y z := by
  obtain ⟨p, q⟩ := x
  obtain ⟨r', s⟩ := y
  obtain ⟨t, u⟩ := z
  show (∑ x', ∑ y', ∑ z',
      P (p, q) x' * idTransform (r', s) y' *
        idTransform (t, u) z' * T x' y' z') = _
  apply Finset.sum_congr rfl
  intro x' _
  have hz : ∀ y' : Fin n × Fin n,
      (∑ z', idTransform (t, u) z' * (P (p, q) x' * T x' y' z')) =
        P (p, q) x' * T x' y' (t, u) := by
    intro y'
    rw [Finset.sum_eq_single (t, u)]
    · simp [idTransform]
    · intro z' _ hzz
      have hzz' : (t, u) ≠ z' := fun he => hzz he.symm
      simp [idTransform, hzz']
    · simp
  have reshuffle :
      (∑ y', ∑ z', P (p, q) x' * idTransform (r', s) y' *
          idTransform (t, u) z' * T x' y' z') =
        ∑ y', idTransform (r', s) y' *
          (∑ z', idTransform (t, u) z' * (P (p, q) x' * T x' y' z')) := by
    apply Finset.sum_congr rfl
    intro y' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z' _
    ring
  rw [reshuffle]
  simp_rw [hz]
  rw [Finset.sum_eq_single (r', s)]
  · simp [idTransform]
  · intro y' _ hyy
    have hyy' : (r', s) ≠ y' := fun he => hyy he.symm
    simp [idTransform, hyy']
  · simp

/-- First-factor transforms compose: substituting `Q` and then `P`
is substituting `composeTransform P Q`. -/
theorem transformTensor_compose_first_factor {n : ℕ} {K : Type*}
    [CommRing K] (P Q : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (T : Tensor3 n K) :
    transformTensor P idTransform idTransform
        (transformTensor Q idTransform idTransform T) =
      transformTensor (composeTransform P Q) idTransform idTransform T := by
  funext x y z
  rw [transformTensor_first_factor_apply,
    transformTensor_first_factor_apply]
  simp_rw [transformTensor_first_factor_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x'' _
  rw [composeTransform, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  ring

/-- One substitution step beyond flattening, general form.  Kill a
single first-factor coordinate `x0` outside row `p0`.  The remaining
coordinates outside row `p0` (the set `U` below) have linearly
independent coordinate vectors in any decomposition, so a
substitution `A_u := ∑ q, α u q • A (p0, q)` can be solved to kill
`|U|` terms, while the residual tensor still has second flattening
`n²` (the probe row `p0` is untouched).  Hence
`n² + |U| ≤ r`; for `n = 3` this is `14 ≤ r`
(`fourteen_le_rank_S1_rk1`). -/
theorem sq_add_card_le_of_rankLE_coordProj_singleton_of_fst_ne
    {n r : ℕ} {K : Type*} [Field K] (p0 : Fin n)
    {x0 : Fin n × Fin n} (hx0 : x0.1 ≠ p0)
    (h : RankLE (transformTensor (coordProj {x0}) idTransform
      idTransform (matMulTensor n K)) r) :
    n * n + (Finset.univ.filter
      (fun x : Fin n × Fin n => x.1 ≠ p0 ∧ x ≠ x0)).card ≤ r := by
  classical
  obtain ⟨a, b, c, ha⟩ := h
  set U : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun x : Fin n × Fin n => x.1 ≠ p0 ∧ x ≠ x0) with hU
  have hUmem : ∀ x : Fin n × Fin n, x ∈ U ↔ x.1 ≠ p0 ∧ x ≠ x0 := by
    intro x
    simp [hU]
  -- The `U`-coordinate vectors are linearly independent (first
  -- flattening of the substituted tensor).
  have hv : LinearIndependent K
      (fun u : U => fun i => a i u.1.1 u.1.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨p, q⟩, hu⟩
    have hu' : (p, q) ≠ x0 := ((hUmem (p, q)).mp hu).2
    have hgi : ∀ i, ∑ u : U, g u * a i u.1.1 u.1.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g ⟨(p, q), hu⟩ =
        ∑ u : U, g u * transformTensor (coordProj {x0}) idTransform
          idTransform (matMulTensor n K) u.1 (q, p0) (p, p0) := by
      rw [Finset.sum_eq_single ⟨(p, q), hu⟩]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hu']
      · intro u _ hne
        obtain ⟨⟨p', q'⟩, hu'⟩ := u
        have hux : (p', q') ≠ x0 := ((hUmem (p', q')).mp hu').2
        rw [transformTensor_coordProj_matMulTensor]
        simp only [Finset.mem_singleton, hux, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd (Subtype.ext (show (p', q') = (p, q) from Prod.ext hcond.2.1.symm hcond.1)) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ u : U,
        g u * transformTensor (coordProj {x0}) idTransform
            idTransform (matMulTensor n K) u.1 (q, p0) (p, p0) =
          ∑ i, (g u * a i u.1.1 u.1.2) * (b i q p0 * c i p p0) := by
      intro ⟨⟨p', q'⟩, _⟩
      rw [ha p' q' q p0 p p0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  -- Choose `|U|` terms to kill and solve for the substitution.
  obtain ⟨J, hJcard, hcoeff⟩ :=
    exists_finset_card_eq_and_forall_exists_coeff hv
  have hα : ∀ q : Fin n, ∃ α : U → K, ∀ i ∈ J,
      -a i p0 q = ∑ u, α u * a i u.1.1 u.1.2 :=
    fun q => hcoeff (fun i => -a i p0 q)
  choose α hα using hα
  set P : (Fin n × Fin n) → (Fin n × Fin n) → K := fun x x' =>
    if x.1 = p0 then
      (if x' = x then 1 else 0) +
        (if h : x' ∈ U then α x.2 ⟨x', h⟩ else 0)
    else 0 with hP
  have hJkill : ∀ i ∈ J, ∀ p q,
      ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0 := by
    intro i hi p q
    by_cases hp : p = p0
    · obtain rfl : p0 = p := hp.symm
      have hsum : (∑ x', P (p0, q) x' * a i x'.1 x'.2) =
          a i p0 q + ∑ u : U, α q u * a i u.1.1 u.1.2 := by
        rw [Finset.sum_congr rfl (g := fun x' =>
          (if x' = (p0, q) then (1 : K) else 0) * a i x'.1 x'.2 +
            (if h : x' ∈ U then α q ⟨x', h⟩ else 0) * a i x'.1 x'.2)
          (fun x' _ => by simp [hP, add_mul])]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (p0, q)]
          · simp
          · intro x' _ hx'
            simp [hx']
          · simp
        · rw [← Finset.sum_subset (Finset.subset_univ U)
              (fun x' _ hx' => by simp [hx'])]
          rw [← Finset.sum_attach U
            (fun x' => (if h : x' ∈ U then α q ⟨x', h⟩ else 0) *
              a i x'.1 x'.2)]
          apply Finset.sum_congr rfl
          intro u _
          simp
      rw [hsum, ← hα q i hi]
      ring
    · apply Finset.sum_eq_zero
      intro x' _
      simp [hP, hp]
  -- The residual tensor still has second flattening `n²`.
  have hm : ∀ s, RankLE (transformTensor P idTransform idTransform
      (transformTensor (coordProj {x0}) idTransform idTransform
        (matMulTensor n K))) s → n * n ≤ s := by
    intro s hs
    rw [transformTensor_compose_first_factor] at hs
    apply sq_le_of_rankLE_linProj_of_second_flattening_survives _ hs
    intro r0
    refine ⟨p0, r0, p0, ?_⟩
    intro rr
    have hmem : (p0, rr) ∉ ({x0} : Finset (Fin n × Fin n)) := by
      simp only [Finset.mem_singleton]
      intro he
      exact hx0 (congrArg Prod.fst he).symm
    have hnotU : (p0, rr) ∉ U := by
      simp [hUmem]
    show composeTransform P (coordProj {x0}) (p0, r0) (p0, rr) = _
    rw [composeTransform, Finset.sum_eq_single (p0, rr)]
    · simp [coordProj, hmem, hP, hnotU, Prod.ext_iff]
    · intro x'' _ hx''
      have hne : x'' ≠ (p0, rr) := hx''
      simp [coordProj, hne]
    · simp
  have hle := add_card_le_of_substitution P idTransform idTransform
    ha J hJkill hm
  rwa [hJcard, Fintype.card_coe] at hle

/-- Claim-013: killing the single first-factor coordinate `(0, 0)`
of `⟨3,3,3⟩` still leaves rank at least `14` over any field — one
substitution step (killing `5` terms) beyond the flattening bound
`9`.  Equivalently `m(S) ≤ r - 14` for `S = span(e00)`. -/
theorem fourteen_le_rank_S1_rk1 {K : Type*} [Field K] {r : ℕ}
    (h : RankLE (transformTensor (coordProj {(0, 0)}) idTransform
      idTransform (matMulTensor 3 K)) r) :
    14 ≤ r := by
  have hle := sq_add_card_le_of_rankLE_coordProj_singleton_of_fst_ne
    (K := K) 2 (x0 := (0, 0)) (by decide) h
  have hcard : (Finset.univ.filter
      (fun x : Fin 3 × Fin 3 => x.1 ≠ 2 ∧ x ≠ (0, 0))).card = 5 := by
    decide
  rw [hcard] at hle
  omega


/-! ## One substitution step, `dim S = 2` coordinate layers

The singleton theorem above generalises verbatim to an arbitrary
killed coordinate set `S` disjoint from the probe row `p0`: the
surviving coordinates outside row `p0` still have independent
coordinate vectors, so `|U|` terms can be killed while the residual
keeps second flattening `n²`.  For `n = 3` and `|S| = 2` this is
`13 ≤ r` (`thirteen_le_rank_S2_row`, `thirteen_le_rank_S2_diag`),
the coordinate representatives of the `dim S = 2` layers of the
capacity-and-profile stratification (see
`docs/capacity-profile.md`).  The bound is uniform across those
layers; the fully general `dim S = 2` statement (arbitrary subspace,
adaptively chosen probe row) is formalised in the next section
(`thirteen_le_of_rankLE_quotient_finrank_eq_two`). -/

/-- One substitution step beyond flattening, killed-set form.  Kill
the first-factor coordinates in `S`, none of them in row `p0`.  The
remaining coordinates outside row `p0` (the set `U` below) have
linearly independent coordinate vectors in any decomposition, so a
substitution `A_u := ∑ q, α u q • A (p0, q)` can be solved to kill
`|U|` terms, while the residual tensor still has second flattening
`n²`.  Hence `n² + |U| ≤ r`. -/
theorem sq_add_card_le_of_rankLE_coordProj_of_fst_ne
    {n r : ℕ} {K : Type*} [Field K] (p0 : Fin n)
    {S : Finset (Fin n × Fin n)} (hS : ∀ x ∈ S, x.1 ≠ p0)
    (h : RankLE (transformTensor (coordProj S) idTransform
      idTransform (matMulTensor n K)) r) :
    n * n + (Finset.univ.filter
      (fun x : Fin n × Fin n => x.1 ≠ p0 ∧ x ∉ S)).card ≤ r := by
  classical
  obtain ⟨a, b, c, ha⟩ := h
  set U : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun x : Fin n × Fin n => x.1 ≠ p0 ∧ x ∉ S) with hU
  have hUmem : ∀ x : Fin n × Fin n, x ∈ U ↔ x.1 ≠ p0 ∧ x ∉ S := by
    intro x
    simp [hU]
  -- The `U`-coordinate vectors are linearly independent (first
  -- flattening of the substituted tensor).
  have hv : LinearIndependent K
      (fun u : U => fun i => a i u.1.1 u.1.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨p, q⟩, hu⟩
    have hu' : (p, q) ∉ S := ((hUmem (p, q)).mp hu).2
    have hgi : ∀ i, ∑ u : U, g u * a i u.1.1 u.1.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g ⟨(p, q), hu⟩ =
        ∑ u : U, g u * transformTensor (coordProj S) idTransform
          idTransform (matMulTensor n K) u.1 (q, p0) (p, p0) := by
      rw [Finset.sum_eq_single ⟨(p, q), hu⟩]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hu']
      · intro u _ hne
        obtain ⟨⟨p', q'⟩, hu'⟩ := u
        have hux : (p', q') ∉ S := ((hUmem (p', q')).mp hu').2
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hux, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd (Subtype.ext (show (p', q') = (p, q) from Prod.ext hcond.2.1.symm hcond.1)) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ u : U,
        g u * transformTensor (coordProj S) idTransform
            idTransform (matMulTensor n K) u.1 (q, p0) (p, p0) =
          ∑ i, (g u * a i u.1.1 u.1.2) * (b i q p0 * c i p p0) := by
      intro ⟨⟨p', q'⟩, _⟩
      rw [ha p' q' q p0 p p0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  -- Choose `|U|` terms to kill and solve for the substitution.
  obtain ⟨J, hJcard, hcoeff⟩ :=
    exists_finset_card_eq_and_forall_exists_coeff hv
  have hα : ∀ q : Fin n, ∃ α : U → K, ∀ i ∈ J,
      -a i p0 q = ∑ u, α u * a i u.1.1 u.1.2 :=
    fun q => hcoeff (fun i => -a i p0 q)
  choose α hα using hα
  set P : (Fin n × Fin n) → (Fin n × Fin n) → K := fun x x' =>
    if x.1 = p0 then
      (if x' = x then 1 else 0) +
        (if h : x' ∈ U then α x.2 ⟨x', h⟩ else 0)
    else 0 with hP
  have hJkill : ∀ i ∈ J, ∀ p q,
      ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0 := by
    intro i hi p q
    by_cases hp : p = p0
    · obtain rfl : p0 = p := hp.symm
      have hsum : (∑ x', P (p0, q) x' * a i x'.1 x'.2) =
          a i p0 q + ∑ u : U, α q u * a i u.1.1 u.1.2 := by
        rw [Finset.sum_congr rfl (g := fun x' =>
          (if x' = (p0, q) then (1 : K) else 0) * a i x'.1 x'.2 +
            (if h : x' ∈ U then α q ⟨x', h⟩ else 0) * a i x'.1 x'.2)
          (fun x' _ => by simp [hP, add_mul])]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (p0, q)]
          · simp
          · intro x' _ hx'
            simp [hx']
          · simp
        · rw [← Finset.sum_subset (Finset.subset_univ U)
              (fun x' _ hx' => by simp [hx'])]
          rw [← Finset.sum_attach U
            (fun x' => (if h : x' ∈ U then α q ⟨x', h⟩ else 0) *
              a i x'.1 x'.2)]
          apply Finset.sum_congr rfl
          intro u _
          simp
      rw [hsum, ← hα q i hi]
      ring
    · apply Finset.sum_eq_zero
      intro x' _
      simp [hP, hp]
  -- The residual tensor still has second flattening `n²`.
  have hm : ∀ s, RankLE (transformTensor P idTransform idTransform
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K))) s → n * n ≤ s := by
    intro s hs
    rw [transformTensor_compose_first_factor] at hs
    apply sq_le_of_rankLE_linProj_of_second_flattening_survives _ hs
    intro r0
    refine ⟨p0, r0, p0, ?_⟩
    intro rr
    have hmem : (p0, rr) ∉ S := fun hmem => hS _ hmem rfl
    have hnotU : (p0, rr) ∉ U := by
      simp [hUmem]
    show composeTransform P (coordProj S) (p0, r0) (p0, rr) = _
    rw [composeTransform, Finset.sum_eq_single (p0, rr)]
    · simp [coordProj, hmem, hP, hnotU, Prod.ext_iff]
    · intro x'' _ hx''
      have hne : x'' ≠ (p0, rr) := hx''
      simp [coordProj, hne]
    · simp
  have hle := add_card_le_of_substitution P idTransform idTransform
    ha J hJkill hm
  rwa [hJcard, Fintype.card_coe] at hle

/-- `dim S = 2` row-type coordinate representative: killing the two
first-factor coordinates `(0, 0)` and `(0, 1)` of `⟨3,3,3⟩` still
leaves rank at least `13` over any field — one substitution step
(killing `4` terms) beyond the flattening bound `9`.
Equivalently `m(S) ≤ r - 13` for `S = span(e00, e01)`. -/
theorem thirteen_le_rank_S2_row {K : Type*} [Field K] {r : ℕ}
    (h : RankLE (transformTensor (coordProj {(0, 0), (0, 1)})
      idTransform idTransform (matMulTensor 3 K)) r) :
    13 ≤ r := by
  have hle := sq_add_card_le_of_rankLE_coordProj_of_fst_ne
    (K := K) 2 (S := {(0, 0), (0, 1)}) (by decide) h
  have hcard : (Finset.univ.filter
      (fun x : Fin 3 × Fin 3 =>
        x.1 ≠ 2 ∧ x ∉ ({(0, 0), (0, 1)} :
          Finset (Fin 3 × Fin 3)))).card = 4 := by
    decide
  rw [hcard] at hle
  omega

/-- `dim S = 2` diagonal-type coordinate representative: killing the
two first-factor coordinates `(0, 0)` and `(1, 1)` of `⟨3,3,3⟩`
still leaves rank at least `13` over any field — one substitution
step (killing `4` terms) beyond the flattening bound `9`.
Equivalently `m(S) ≤ r - 13` for `S = span(e00, e11)`. -/
theorem thirteen_le_rank_S2_diag {K : Type*} [Field K] {r : ℕ}
    (h : RankLE (transformTensor (coordProj {(0, 0), (1, 1)})
      idTransform idTransform (matMulTensor 3 K)) r) :
    13 ≤ r := by
  have hle := sq_add_card_le_of_rankLE_coordProj_of_fst_ne
    (K := K) 2 (S := {(0, 0), (1, 1)}) (by decide) h
  have hcard : (Finset.univ.filter
      (fun x : Fin 3 × Fin 3 =>
        x.1 ≠ 2 ∧ x ∉ ({(0, 0), (1, 1)} :
          Finset (Fin 3 × Fin 3)))).card = 4 := by
    decide
  rw [hcard] at hle
  omega

#print axioms sq_add_card_le_of_rankLE_coordProj_of_fst_ne
#print axioms thirteen_le_rank_S2_row
#print axioms thirteen_le_rank_S2_diag

#print axioms exists_finset_card_eq_and_forall_exists_coeff
#print axioms sq_add_card_le_of_rankLE_coordProj_singleton_of_fst_ne
#print axioms fourteen_le_rank_S1_rk1
#print axioms masked_diagTransform_one_empty
#print axioms composeTransform_masked_id_left
#print axioms composeTransform_masked_id_right
#print axioms composeTransform_masked_zero_absorbing
#print axioms composeTransform_masked_diagTransform_coordProj_triple


/-! ## One substitution step, arbitrary subspace `S` (uniform bound)

The coordinate layers above are special cases of a uniform bound
for an arbitrary subspace `S` of the first-factor space
`(Fin 3 × Fin 3) → K` of dimension at most `2`.  The restriction
tensor `T_S` is represented by any linear map `π` congruent to the
identity modulo `S` (e.g. a projection along `S`); the substituted
tensor is `transformTensor (fun x x' => π (Pi.single x' 1) x)`.
The proof chooses a coordinate row block `Z` disjoint from `S`
(possible over any field: nonzero elements supported in distinct
rows are independent, so `dim S ≤ 2` leaves a free row — no
infinitude or projective-direction argument is needed), takes `μ`
a basis of the annihilator of `S ⊔ Z` and `lam` functionals
vanishing on `S` and reading off the probe row, and kills
`dim (S ⊔ Z)^⊥ = 6 - dim S` terms by one substitution step while
the residual keeps second flattening `9`.  Hence
`15 - dim S ≤ r`: `13 ≤ r` for `dim S = 2` uniformly over all
layers (rank-one-only, rank-2- and rank-3-containing), and
`14 ≤ r` for `dim S = 1`, generalising both coordinate
representatives above. -/

/-- A dual vector on a finite product, expanded in the coordinate
basis: `μ a = ∑ x, μ (e_x) * a x`. -/
theorem dual_apply_eq_sum_single {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (μ : Module.Dual K (ι → K)) (a : ι → K) :
    μ a = ∑ x, μ (Pi.single x 1) * a x := by
  have ha : a = ∑ x, a x • (Pi.single x (1 : K) : ι → K) := by
    funext y
    rw [Finset.sum_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
  conv_lhs => rw [ha]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, smul_eq_mul, mul_comm]

/-- One substitution step for a general quotient of the first-factor
space.  `π` is any linear map congruent to the identity modulo `S`
(e.g. a projection along `S`, so `transformTensor (matrix of π)` is
the restriction tensor `T_S`); `μ` is an independent family of
functionals vanishing on `S` and on the probe row block `p0`; `lam`
is a family of functionals vanishing on `S` and reading off the
probe-row coordinates.  Then a decomposition of the substituted
tensor needs at least `9 + m` terms: `m` terms are killed by a
substitution adapted to the decomposition, and the residual keeps
second flattening `9`. -/
theorem nine_add_le_of_rankLE_linProj_quotient {K : Type*} [Field K]
    {r m : ℕ} (p0 : Fin 3)
    (S : Submodule K ((Fin 3 × Fin 3) → K))
    (π : ((Fin 3 × Fin 3) → K) →ₗ[K] ((Fin 3 × Fin 3) → K))
    (hπ : ∀ x, x - π x ∈ S)
    (μ : Fin m → Module.Dual K ((Fin 3 × Fin 3) → K))
    (hμS : ∀ j, ∀ x ∈ S, μ j x = 0)
    (hμZ : ∀ j q, μ j (Pi.single (p0, q) 1) = 0)
    (hμ : LinearIndependent K μ)
    (lam : Fin 3 → Module.Dual K ((Fin 3 × Fin 3) → K))
    (hlamS : ∀ q, ∀ x ∈ S, lam q x = 0)
    (hlamZ : ∀ q r', lam q (Pi.single (p0, r') 1) =
      if r' = q then 1 else 0)
    (h : RankLE (transformTensor (fun x x' => π (Pi.single x' 1) x)
      idTransform idTransform (matMulTensor 3 K)) r) :
    9 + m ≤ r := by
  classical
  obtain ⟨a, b, c, ha⟩ := h
  set a' : Fin r → (Fin 3 × Fin 3) → K :=
    fun i x => a i x.1 x.2 with ha'
  -- A functional vanishing on `S` does not see `π`.
  have hνπ : ∀ ν : Module.Dual K ((Fin 3 × Fin 3) → K),
      (∀ x ∈ S, ν x = 0) → ∀ x, ν (π x) = ν x := by
    intro ν hν x
    have h1 : ν (x - π x) = 0 := hν _ (hπ x)
    rw [map_sub] at h1
    exact (eq_of_sub_eq_zero h1).symm
  -- The `μ`-coordinate vectors are linearly independent.
  have hv : LinearIndependent K (fun j => fun i => μ j (a' i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j₀
    have hgi : ∀ i, ∑ j, g j * μ j (a' i) = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    set ν : Module.Dual K ((Fin 3 × Fin 3) → K) :=
      ∑ j, g j • μ j with hν
    have hνa : ∀ i, ν (a' i) = 0 := by
      intro i
      simp [hν, Finset.sum_apply, hgi i]
    have hνS : ∀ x ∈ S, ν x = 0 := by
      intro x hx
      simp [hν, Finset.sum_apply, hμS _ x hx]
    have hν0 : ν = 0 := by
      apply LinearMap.ext
      intro y
      rw [dual_apply_eq_sum_single]
      apply Finset.sum_eq_zero
      intro x _
      obtain ⟨p, q⟩ := x
      have hprobe : ν (Pi.single (p, q) 1) = 0 := by
        rw [← hνπ ν hνS, dual_apply_eq_sum_single]
        have hentry : ∀ x : Fin 3 × Fin 3,
            (π (Pi.single (p, q) 1)) x =
              transformTensor (fun x x' => π (Pi.single x' 1) x)
                idTransform idTransform (matMulTensor 3 K)
                x (q, p0) (p, p0) := by
          intro x
          obtain ⟨p', q'⟩ := x
          rw [transformTensor_linProj_matMulTensor]
          simp
        simp_rw [hentry]
        have hexp : ∀ x : Fin 3 × Fin 3,
            ν (Pi.single x 1) *
                transformTensor (fun x x' => π (Pi.single x' 1) x)
                  idTransform idTransform (matMulTensor 3 K)
                  x (q, p0) (p, p0) =
              ∑ i, (ν (Pi.single x 1) * a' i x) *
                (b i q p0 * c i p p0) := by
          intro x
          obtain ⟨p', q'⟩ := x
          rw [ha p' q' q p0 p p0, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        have hsum : (∑ x, ν (Pi.single x 1) * a' i x) = 0 := by
          rw [← dual_apply_eq_sum_single]
          exact hνa i
        rw [← Finset.sum_mul, hsum, zero_mul]
      rw [hprobe, zero_mul]
    have hg0 : (∑ j, g j • μ j) = 0 := hν0
    exact (Fintype.linearIndependent_iff.mp hμ) g hg0 j₀
  -- Choose `m` terms to kill and solve for the substitution.
  obtain ⟨J, hJcard, hcoeff⟩ :=
    exists_finset_card_eq_and_forall_exists_coeff hv
  have hα : ∀ q : Fin 3, ∃ α : Fin m → K, ∀ i ∈ J,
      -lam q (a' i) = ∑ j, α j * μ j (a' i) :=
    fun q => hcoeff (fun i => -lam q (a' i))
  choose α hα using hα
  set Ψ : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → K := fun x x' =>
    if x.1 = p0 then
      lam x.2 (Pi.single x' 1) +
        ∑ j, α x.2 j * μ j (Pi.single x' 1)
    else 0 with hΨ
  have hΨapply : ∀ (q : Fin 3) (y : (Fin 3 × Fin 3) → K),
      (∑ x', Ψ (p0, q) x' * y x') =
        lam q y + ∑ j, α q j * μ j y := by
    intro q y
    have hterm : ∀ x' : Fin 3 × Fin 3,
        Ψ (p0, q) x' * y x' =
          lam q (Pi.single x' 1) * y x' +
            ∑ j, (α q j * μ j (Pi.single x' 1)) * y x' := by
      intro x'
      simp [hΨ, add_mul, Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← dual_apply_eq_sum_single]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [dual_apply_eq_sum_single (μ j) y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x' _
    ring
  have hJkill : ∀ i ∈ J, ∀ p q,
      ∑ x', Ψ (p, q) x' * a i x'.1 x'.2 = 0 := by
    intro i hi p q
    by_cases hp : p = p0
    · have hsum : (∑ x', Ψ (p, q) x' * a i x'.1 x'.2) =
          lam q (a' i) + ∑ j, α q j * μ j (a' i) := by
        rw [hp]
        exact hΨapply q (a' i)
      rw [hsum, ← hα q i hi]
      ring
    · apply Finset.sum_eq_zero
      intro x' _
      simp [hΨ, hp]
  -- The residual tensor still has second flattening `9`.
  have hm : ∀ s, RankLE (transformTensor Ψ idTransform idTransform
      (transformTensor (fun x x' => π (Pi.single x' 1) x)
        idTransform idTransform (matMulTensor 3 K))) s → 9 ≤ s := by
    intro s hs
    rw [transformTensor_compose_first_factor] at hs
    have h9 := sq_le_of_rankLE_linProj_of_second_flattening_survives
      (P := composeTransform Ψ (fun x x' => π (Pi.single x' 1) x))
      ?_ hs
    · simpa using h9
    · intro r0
      refine ⟨p0, r0, p0, fun r' => ?_⟩
      show composeTransform Ψ (fun x x' => π (Pi.single x' 1) x)
          (p0, r0) (p0, r') = if r' = r0 then 1 else 0
      rw [composeTransform]
      have hsum := hΨapply r0 (π (Pi.single (p0, r') 1))
      rw [hsum, hνπ (lam r0) (hlamS r0), hlamZ]
      have hμ0 : ∀ j, μ j (π (Pi.single (p0, r') 1)) = 0 := by
        intro j
        rw [hνπ (μ j) (hμS j), hμZ]
      simp [hμ0]
  have hle := add_card_le_of_substitution Ψ idTransform idTransform
    ha J hJkill hm
  rw [hJcard, Fintype.card_fin] at hle
  omega

/-- Uniform capacity bound for an arbitrary subspace `S` of the
first-factor space of dimension at most `2`: any linear map `π`
congruent to the identity modulo `S` (in particular any projection
along `S`, giving the restriction tensor `T_S`) satisfies
`15 - dim S ≤ rank (π-substituted ⟨3,3,3⟩)`.  For `dim S = 2` this
is `13 ≤ r` uniformly over all layers; for `dim S = 1`, `14 ≤ r`.
No infinitude of `K` is needed: a probe row block disjoint from `S`
exists among the three coordinate row blocks, since nonzero elements
supported in distinct rows are linearly independent. -/
theorem fifteen_sub_finrank_le_of_rankLE_quotient {K : Type*}
    [Field K] {r : ℕ}
    (S : Submodule K ((Fin 3 × Fin 3) → K))
    (hd : Module.finrank K S ≤ 2)
    (π : ((Fin 3 × Fin 3) → K) →ₗ[K] ((Fin 3 × Fin 3) → K))
    (hπ : ∀ x, x - π x ∈ S)
    (h : RankLE (transformTensor (fun x x' => π (Pi.single x' 1) x)
      idTransform idTransform (matMulTensor 3 K)) r) :
    15 - Module.finrank K S ≤ r := by
  classical
  -- A coordinate row block disjoint from `S`.
  obtain ⟨p0, hp0⟩ : ∃ p0 : Fin 3, ∀ x ∈ S,
      (∀ p q, p ≠ p0 → x (p, q) = 0) → x = 0 := by
    by_contra hcon
    push_neg at hcon
    choose x hxS hxsupp hxne using hcon
    have hq : ∀ p : Fin 3, ∃ q : Fin 3, x p (p, q) ≠ 0 := by
      intro p
      by_contra hcon'
      push_neg at hcon'
      apply hxne p
      funext ⟨p', q⟩
      by_cases hp' : p' = p
      · subst hp'
        exact hcon' q
      · exact hxsupp p p' q hp'
    choose q hq using hq
    have hind : LinearIndependent K
        (fun p => (⟨x p, hxS p⟩ : S)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg p₀
      have hval : (∑ p, g p * x p (p₀, q p₀)) = 0 := by
        have h1 := congrArg Subtype.val hg
        have h2 := congrFun h1 (p₀, q p₀)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
      rw [Finset.sum_eq_single p₀] at hval
      · exact (mul_eq_zero.mp hval).resolve_right (hq p₀)
      · intro p _ hpne
        rw [hxsupp p p₀ (q p₀) (fun he => hpne he.symm), mul_zero]
      · simp
    have hcard := hind.fintype_card_le_finrank
    simp at hcard
    omega
  -- The probe row block `Z`, packaged opaquely.
  obtain ⟨Z, hZmem, hZsupp, hZrank⟩ :
      ∃ Z : Submodule K ((Fin 3 × Fin 3) → K),
        (∀ q, Pi.single (p0, q) (1 : K) ∈ Z) ∧
        (∀ x ∈ Z, ∀ p q, p ≠ p0 → x (p, q) = 0) ∧
        Module.finrank K ↥Z = 3 := by
    refine ⟨Submodule.span K (Set.range fun q =>
      (Pi.single (p0, q) (1 : K) : (Fin 3 × Fin 3) → K)),
      fun q => Submodule.subset_span ⟨q, rfl⟩, ?_, ?_⟩
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, rfl⟩ := hx
        intro p q' hp
        simp [Pi.single_apply, Prod.ext_iff, hp]
      | zero => simp
      | add x y _ _ ihx ihy =>
        intro p q hp
        simp [ihx p q hp, ihy p q hp]
      | smul r x _ ih =>
        intro p q hp
        simp [ih p q hp]
    · have hindZ : LinearIndependent K
          (fun q => (Pi.single (p0, q) (1 : K) :
            (Fin 3 × Fin 3) → K)) := by
        have h := (Pi.basisFun K (Fin 3 × Fin 3)).linearIndependent.comp
          (fun q => (p0, q))
          (fun a b hab => by simpa using congrArg Prod.snd hab)
        have h2 : (fun q => (Pi.single (p0, q) (1 : K) :
              (Fin 3 × Fin 3) → K)) =
            (Pi.basisFun K (Fin 3 × Fin 3)) ∘ (fun q => (p0, q)) := by
          funext q
          simp
        rw [h2]
        exact h
      rw [finrank_span_eq_card hindZ]
      simp
  have hdisj : Disjoint S Z :=
    Submodule.disjoint_def.mpr fun x hxS hxZ =>
      hp0 x hxS (hZsupp x hxZ)
  have hsuprank : Module.finrank K ↥(S ⊔ Z) =
      Module.finrank K ↥S + 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S Z
    have hinf : S ⊓ Z = ⊥ :=
      le_antisymm (disjoint_iff_inf_le.mp hdisj) bot_le
    rw [hinf, finrank_bot, hZrank] at h
    omega
  -- Functionals `μ`: a basis of the annihilator of `S ⊔ Z`,
  -- packaged with its cardinality.
  obtain ⟨m, μ, hμann, hμind, hmrank⟩ :
      ∃ m : ℕ, ∃ μ : Fin m →
          Module.Dual K ((Fin 3 × Fin 3) → K),
        (∀ j, ∀ x ∈ S ⊔ Z, μ j x = 0) ∧ LinearIndependent K μ ∧
        Module.finrank K ↥(S ⊔ Z) + m = 9 := by
    set A : Submodule K (Module.Dual K ((Fin 3 × Fin 3) → K)) :=
      (S ⊔ Z).dualAnnihilator with hA
    have hArank : Module.finrank K ↥(S ⊔ Z) +
        Module.finrank K ↥A = 9 := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ Z)
      have hV : Module.finrank K ((Fin 3 × Fin 3) → K) = 9 := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp
      rw [hV] at h
      exact h
    haveI := Module.Free.of_divisionRing K A
    refine ⟨Module.finrank K ↥A,
      fun j => ((Module.finBasisOfFinrankEq K A rfl) j : A),
      fun j => (Submodule.mem_dualAnnihilator _).mp
        ((Module.finBasisOfFinrankEq K A rfl) j).2, ?_, hArank⟩
    exact (Module.finBasisOfFinrankEq K A rfl).linearIndependent.map'
      A.subtype (Submodule.ker_subtype A)
  -- Functionals `lam`: read off the probe row, vanish on `S`.
  obtain ⟨W, hW⟩ := (S ⊔ Z).exists_isCompl
  have hcompl : IsCompl Z (S ⊔ W) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzZ hzSW
      obtain ⟨s, hsS, w, hwW, hsw⟩ := Submodule.mem_sup.mp hzSW
      have hw : w ∈ S ⊔ Z := by
        have h1 : w = z - s := by rw [← hsw]; abel
        rw [h1]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right hzZ) (Submodule.mem_sup_left hsS)
      have hw0 : w = 0 :=
        Submodule.disjoint_def.mp hW.disjoint w hw hwW
      have hz : z = s := by rw [← hsw, hw0, add_zero]
      exact Submodule.disjoint_def.mp hdisj z (hz ▸ hsS) hzZ
    · rw [codisjoint_iff, ← sup_assoc, sup_comm Z S]
      exact codisjoint_iff.mp hW.codisjoint
  obtain ⟨lam, hlamS, hlamZ⟩ : ∃ lam : Fin 3 →
        Module.Dual K ((Fin 3 × Fin 3) → K),
      (∀ q, ∀ x ∈ S, lam q x = 0) ∧
      (∀ q r', lam q (Pi.single (p0, r') 1) =
        if r' = q then 1 else 0) := by
    refine ⟨fun q => (LinearMap.proj (p0, q)) ∘ₗ Z.subtype ∘ₗ
      Z.linearProjOfIsCompl (S ⊔ W) hcompl, ?_, ?_⟩
    · intro q x hx
      have h1 : Z.linearProjOfIsCompl (S ⊔ W) hcompl x = 0 :=
        Z.linearProjOfIsCompl_apply_right' hcompl x
          (Submodule.mem_sup_left hx)
      simp [h1]
    · intro q r'
      have h1 : Z.linearProjOfIsCompl (S ⊔ W) hcompl
            (Pi.single (p0, r') (1 : K) : (Fin 3 × Fin 3) → K) =
          (⟨(Pi.single (p0, r') (1 : K) : (Fin 3 × Fin 3) → K),
            hZmem r'⟩ : Z) :=
        Z.linearProjOfIsCompl_apply_left hcompl
          ⟨(Pi.single (p0, r') (1 : K) : (Fin 3 × Fin 3) → K),
            hZmem r'⟩
      simp only [LinearMap.comp_apply, LinearMap.proj_apply,
        Submodule.subtype_apply, h1]
      by_cases hrq : r' = q
      · subst hrq
        simp
      · have hne : (p0, q) ≠ (p0, r') := by
          intro he
          exact hrq (Prod.ext_iff.mp he).2.symm
        simp [Pi.single_apply, hne, hrq]
  have hle := nine_add_le_of_rankLE_linProj_quotient p0 S π hπ μ
    (fun j x hx => hμann j x (Submodule.mem_sup_left hx))
    (fun j q => hμann j _ (Submodule.mem_sup_right (hZmem q)))
    hμind lam hlamS hlamZ h
  omega

/-- Claim-015 (dim `S = 2`): the uniform bound `L(S) ≥ 13` for an
arbitrary 2-dimensional subspace `S` of the first-factor space,
over any field — all layers of the capacity-and-profile
stratification at once.  Equivalently `m(S) ≤ r - 13`. -/
theorem thirteen_le_of_rankLE_quotient_finrank_eq_two {K : Type*}
    [Field K] {r : ℕ}
    (S : Submodule K ((Fin 3 × Fin 3) → K))
    (hd : Module.finrank K S = 2)
    (π : ((Fin 3 × Fin 3) → K) →ₗ[K] ((Fin 3 × Fin 3) → K))
    (hπ : ∀ x, x - π x ∈ S)
    (h : RankLE (transformTensor (fun x x' => π (Pi.single x' 1) x)
      idTransform idTransform (matMulTensor 3 K)) r) :
    13 ≤ r := by
  have hle := fifteen_sub_finrank_le_of_rankLE_quotient S
    (by omega) π hπ h
  omega

/-- The `dim S = 1` case: `L(S) ≥ 14` for an arbitrary
1-dimensional subspace `S`, over any field, generalising the
coordinate representative `fourteen_le_rank_S1_rk1`. -/
theorem fourteen_le_of_rankLE_quotient_finrank_eq_one {K : Type*}
    [Field K] {r : ℕ}
    (S : Submodule K ((Fin 3 × Fin 3) → K))
    (hd : Module.finrank K S = 1)
    (π : ((Fin 3 × Fin 3) → K) →ₗ[K] ((Fin 3 × Fin 3) → K))
    (hπ : ∀ x, x - π x ∈ S)
    (h : RankLE (transformTensor (fun x x' => π (Pi.single x' 1) x)
      idTransform idTransform (matMulTensor 3 K)) r) :
    14 ≤ r := by
  have hle := fifteen_sub_finrank_le_of_rankLE_quotient S
    (by omega) π hπ h
  omega

#print axioms nine_add_le_of_rankLE_linProj_quotient
#print axioms fifteen_sub_finrank_le_of_rankLE_quotient
#print axioms thirteen_le_of_rankLE_quotient_finrank_eq_two
#print axioms fourteen_le_of_rankLE_quotient_finrank_eq_one

/-! ## One substitution step, `dim S = 3` layers

In dimension `3` a subspace `S` can meet every coordinate row block
(the diagonal subspace does), so the disjoint-probe-row argument
behind `fifteen_sub_finrank_le_of_rankLE_quotient` no longer applies
uniformly.  Two formalised pieces: a partial-probe killed-set form
giving `12 - 2k ≤ r` for a probe row meeting the killed set in `k`
coordinates (in particular `10 ≤ r` for the diagonal killed set),
and `12 ≤ r` for an arbitrary 3-dimensional `S` disjoint from some
row block.  See `docs/capacity-profile.md` for the layer analysis,
including the uniform `10` bound for arbitrary `dim S = 3`
(proved informally there; the partial-probe quotient form is not
formalised yet). -/

/-- One substitution step beyond flattening, killed-set form with a
partial probe row.  Kill the first-factor coordinates in `S` (now
allowed to meet the probe row `p0`).  The surviving coordinates
outside row `p0` (the set `U` below) have linearly independent
coordinate vectors in any decomposition, so a substitution
`A_u := ∑ q, α u q • A (p0, q)` can be solved to kill `|U|` terms,
while the residual tensor keeps second flattening `n * |Q|`, where
`Q` is the set of surviving probe-row columns.  Hence
`n * |Q| + |U| ≤ r`.  For `n = 3`, `|S| = 3` and a probe row meeting
`S` in `k` coordinates this is `12 - 2k ≤ r`: `12` if some row is
disjoint from `S`, and `10` for the diagonal killed set
`{(0,0), (1,1), (2,2)}`, which meets every row once. -/
theorem mul_card_add_card_le_of_rankLE_coordProj_partial
    {n r : ℕ} {K : Type*} [Field K] (p0 : Fin n)
    {S : Finset (Fin n × Fin n)}
    (h : RankLE (transformTensor (coordProj S) idTransform
      idTransform (matMulTensor n K)) r) :
    n * (Finset.univ.filter
      (fun q : Fin n => (p0, q) ∉ S)).card +
      (Finset.univ.filter
      (fun x : Fin n × Fin n => x.1 ≠ p0 ∧ x ∉ S)).card ≤ r := by
  classical
  obtain ⟨a, b, c, ha⟩ := h
  set U : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun x : Fin n × Fin n => x.1 ≠ p0 ∧ x ∉ S) with hU
  have hUmem : ∀ x : Fin n × Fin n, x ∈ U ↔ x.1 ≠ p0 ∧ x ∉ S := by
    intro x
    simp [hU]
  -- The `U`-coordinate vectors are linearly independent (first
  -- flattening of the substituted tensor).
  have hv : LinearIndependent K
      (fun u : U => fun i => a i u.1.1 u.1.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨p, q⟩, hu⟩
    have hu' : (p, q) ∉ S := ((hUmem (p, q)).mp hu).2
    have hgi : ∀ i, ∑ u : U, g u * a i u.1.1 u.1.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g ⟨(p, q), hu⟩ =
        ∑ u : U, g u * transformTensor (coordProj S) idTransform
          idTransform (matMulTensor n K) u.1 (q, p0) (p, p0) := by
      rw [Finset.sum_eq_single ⟨(p, q), hu⟩]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hu']
      · intro u _ hne
        obtain ⟨⟨p', q'⟩, hu'⟩ := u
        have hux : (p', q') ∉ S := ((hUmem (p', q')).mp hu').2
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hux, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd (Subtype.ext (show (p', q') = (p, q) from Prod.ext hcond.2.1.symm hcond.1)) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ u : U,
        g u * transformTensor (coordProj S) idTransform
            idTransform (matMulTensor n K) u.1 (q, p0) (p, p0) =
          ∑ i, (g u * a i u.1.1 u.1.2) * (b i q p0 * c i p p0) := by
      intro ⟨⟨p', q'⟩, _⟩
      rw [ha p' q' q p0 p p0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  -- Choose `|U|` terms to kill and solve for the substitution.
  obtain ⟨J, hJcard, hcoeff⟩ :=
    exists_finset_card_eq_and_forall_exists_coeff hv
  have hα : ∀ q : Fin n, ∃ α : U → K, ∀ i ∈ J,
      -a i p0 q = ∑ u, α u * a i u.1.1 u.1.2 :=
    fun q => hcoeff (fun i => -a i p0 q)
  choose α hα using hα
  set P : (Fin n × Fin n) → (Fin n × Fin n) → K := fun x x' =>
    if x.1 = p0 then
      (if x' = x then 1 else 0) +
        (if h : x' ∈ U then α x.2 ⟨x', h⟩ else 0)
    else 0 with hP
  have hJkill : ∀ i ∈ J, ∀ p q,
      ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0 := by
    intro i hi p q
    by_cases hp : p = p0
    · obtain rfl : p0 = p := hp.symm
      have hsum : (∑ x', P (p0, q) x' * a i x'.1 x'.2) =
          a i p0 q + ∑ u : U, α q u * a i u.1.1 u.1.2 := by
        rw [Finset.sum_congr rfl (g := fun x' =>
          (if x' = (p0, q) then (1 : K) else 0) * a i x'.1 x'.2 +
            (if h : x' ∈ U then α q ⟨x', h⟩ else 0) * a i x'.1 x'.2)
          (fun x' _ => by simp [hP, add_mul])]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (p0, q)]
          · simp
          · intro x' _ hx'
            simp [hx']
          · simp
        · rw [← Finset.sum_subset (Finset.subset_univ U)
              (fun x' _ hx' => by simp [hx'])]
          rw [← Finset.sum_attach U
            (fun x' => (if h : x' ∈ U then α q ⟨x', h⟩ else 0) *
              a i x'.1 x'.2)]
          apply Finset.sum_congr rfl
          intro u _
          simp
      rw [hsum, ← hα q i hi]
      ring
    · apply Finset.sum_eq_zero
      intro x' _
      simp [hP, hp]
  -- The residual tensor keeps second flattening `n * |Q|`.
  have hm : ∀ s, RankLE (transformTensor P idTransform idTransform
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K))) s →
      n * (Finset.univ.filter
        (fun q : Fin n => (p0, q) ∉ S)).card ≤ s := by
    intro s hs
    rw [transformTensor_compose_first_factor] at hs
    apply mul_card_le_of_rankLE_linProj_second_flattening_partial
      _ _ hs
    intro r0 hr0
    have hr0S : (p0, r0) ∉ S := by
      simpa using hr0
    refine ⟨p0, r0, p0, ?_⟩
    intro rr
    have hnotU : (p0, rr) ∉ U := by
      simp [hUmem]
    show composeTransform P (coordProj S) (p0, r0) (p0, rr) = _
    rw [composeTransform, Finset.sum_eq_single (p0, rr)]
    · by_cases hmem : (p0, rr) ∈ S
      · have hne : rr ≠ r0 := fun he =>
          hr0S (he ▸ hmem)
        simp [coordProj, hmem, hne]
      · simp [coordProj, hmem, hP, hnotU, Prod.ext_iff]
    · intro x'' _ hx''
      have hne : x'' ≠ (p0, rr) := hx''
      simp [coordProj, hne]
    · simp
  have hle := add_card_le_of_substitution P idTransform idTransform
    ha J hJkill hm
  rwa [hJcard, Fintype.card_coe] at hle

/-- `dim S = 3` diagonal coordinate representative: killing the
three diagonal first-factor coordinates of `⟨3,3,3⟩` leaves rank at
least `10` over any field.  Every probe row meets the killed set
once, so the partial-probe bound is `3 * 2 + 4 = 10`, below the
`12` available when a disjoint probe row exists. -/
theorem ten_le_rank_S3_diag {K : Type*} [Field K] {r : ℕ}
    (h : RankLE (transformTensor (coordProj {(0, 0), (1, 1), (2, 2)})
      idTransform idTransform (matMulTensor 3 K)) r) :
    10 ≤ r := by
  have hle := mul_card_add_card_le_of_rankLE_coordProj_partial
    (K := K) 2 (S := {(0, 0), (1, 1), (2, 2)}) h
  have hQ : (Finset.univ.filter
      (fun q : Fin 3 => (2, q) ∉
        ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)))).card
      = 2 := by
    decide
  have hU : (Finset.univ.filter
      (fun x : Fin 3 × Fin 3 =>
        x.1 ≠ 2 ∧ x ∉ ({(0, 0), (1, 1), (2, 2)} :
          Finset (Fin 3 × Fin 3)))).card = 4 := by
    decide
  rw [hQ, hU] at hle
  omega

/-- `dim S = 3` row coordinate representative: killing the whole
first row of `⟨3,3,3⟩` leaves rank at least `12` over any field
(the restriction is `⟨2,3,3⟩`, whose known exact rank `15` is
stronger and known-theorem-dependent, not formalised here). -/
theorem twelve_le_rank_S3_row {K : Type*} [Field K] {r : ℕ}
    (h : RankLE (transformTensor (coordProj {(0, 0), (0, 1), (0, 2)})
      idTransform idTransform (matMulTensor 3 K)) r) :
    12 ≤ r := by
  have hle := mul_card_add_card_le_of_rankLE_coordProj_partial
    (K := K) 1 (S := {(0, 0), (0, 1), (0, 2)}) h
  have hQ : (Finset.univ.filter
      (fun q : Fin 3 => (1, q) ∉
        ({(0, 0), (0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)))).card
      = 3 := by
    decide
  have hU : (Finset.univ.filter
      (fun x : Fin 3 × Fin 3 =>
        x.1 ≠ 1 ∧ x ∉ ({(0, 0), (0, 1), (0, 2)} :
          Finset (Fin 3 × Fin 3)))).card = 3 := by
    decide
  rw [hQ, hU] at hle
  omega

/-- Capacity bound for a 3-dimensional subspace `S` disjoint from
some coordinate row block: `12 ≤ r` for the restriction tensor,
over any field.  This is the `dim S = 3` analogue of
`fifteen_sub_finrank_le_of_rankLE_quotient`; the disjointness
hypothesis is exactly what can fail in dimension `3` (e.g. the
diagonal subspace meets every row block), and it holds on the open
locus of the Grassmannian where some row block is disjoint from
`S`.  The hypothesis is stated as: no nonzero element of `S` is
supported in row `p0`. -/
theorem twelve_le_of_rankLE_quotient_finrank_eq_three_of_disjoint
    {K : Type*} [Field K] {r : ℕ}
    (S : Submodule K ((Fin 3 × Fin 3) → K))
    (hd : Module.finrank K S = 3)
    (p0 : Fin 3)
    (hp0 : ∀ x ∈ S, (∀ p q, p ≠ p0 → x (p, q) = 0) → x = 0)
    (π : ((Fin 3 × Fin 3) → K) →ₗ[K] ((Fin 3 × Fin 3) → K))
    (hπ : ∀ x, x - π x ∈ S)
    (h : RankLE (transformTensor (fun x x' => π (Pi.single x' 1) x)
      idTransform idTransform (matMulTensor 3 K)) r) :
    12 ≤ r := by
  classical
  -- The probe row block `Z`, packaged opaquely.
  obtain ⟨Z, hZmem, hZsupp, hZrank⟩ :
      ∃ Z : Submodule K ((Fin 3 × Fin 3) → K),
        (∀ q, Pi.single (p0, q) (1 : K) ∈ Z) ∧
        (∀ x ∈ Z, ∀ p q, p ≠ p0 → x (p, q) = 0) ∧
        Module.finrank K ↥Z = 3 := by
    refine ⟨Submodule.span K (Set.range fun q =>
      (Pi.single (p0, q) (1 : K) : (Fin 3 × Fin 3) → K)),
      fun q => Submodule.subset_span ⟨q, rfl⟩, ?_, ?_⟩
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, rfl⟩ := hx
        intro p q' hp
        simp [Pi.single_apply, Prod.ext_iff, hp]
      | zero => simp
      | add x y _ _ ihx ihy =>
        intro p q hp
        simp [ihx p q hp, ihy p q hp]
      | smul r x _ ih =>
        intro p q hp
        simp [ih p q hp]
    · have hindZ : LinearIndependent K
          (fun q => (Pi.single (p0, q) (1 : K) :
            (Fin 3 × Fin 3) → K)) := by
        have h := (Pi.basisFun K (Fin 3 × Fin 3)).linearIndependent.comp
          (fun q => (p0, q))
          (fun a b hab => by simpa using congrArg Prod.snd hab)
        have h2 : (fun q => (Pi.single (p0, q) (1 : K) :
              (Fin 3 × Fin 3) → K)) =
            (Pi.basisFun K (Fin 3 × Fin 3)) ∘ (fun q => (p0, q)) := by
          funext q
          simp
        rw [h2]
        exact h
      rw [finrank_span_eq_card hindZ]
      simp
  have hdisj : Disjoint S Z :=
    Submodule.disjoint_def.mpr fun x hxS hxZ =>
      hp0 x hxS (hZsupp x hxZ)
  have hsuprank : Module.finrank K ↥(S ⊔ Z) =
      Module.finrank K ↥S + 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S Z
    have hinf : S ⊓ Z = ⊥ :=
      le_antisymm (disjoint_iff_inf_le.mp hdisj) bot_le
    rw [hinf, finrank_bot, hZrank] at h
    omega
  -- Functionals `μ`: a basis of the annihilator of `S ⊔ Z`,
  -- packaged with its cardinality.
  obtain ⟨m, μ, hμann, hμind, hmrank⟩ :
      ∃ m : ℕ, ∃ μ : Fin m →
          Module.Dual K ((Fin 3 × Fin 3) → K),
        (∀ j, ∀ x ∈ S ⊔ Z, μ j x = 0) ∧ LinearIndependent K μ ∧
        Module.finrank K ↥(S ⊔ Z) + m = 9 := by
    set A : Submodule K (Module.Dual K ((Fin 3 × Fin 3) → K)) :=
      (S ⊔ Z).dualAnnihilator with hA
    have hArank : Module.finrank K ↥(S ⊔ Z) +
        Module.finrank K ↥A = 9 := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ Z)
      have hV : Module.finrank K ((Fin 3 × Fin 3) → K) = 9 := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp
      rw [hV] at h
      exact h
    haveI := Module.Free.of_divisionRing K A
    refine ⟨Module.finrank K ↥A,
      fun j => ((Module.finBasisOfFinrankEq K A rfl) j : A),
      fun j => (Submodule.mem_dualAnnihilator _).mp
        ((Module.finBasisOfFinrankEq K A rfl) j).2, ?_, hArank⟩
    exact (Module.finBasisOfFinrankEq K A rfl).linearIndependent.map'
      A.subtype (Submodule.ker_subtype A)
  -- Functionals `lam`: read off the probe row, vanish on `S`.
  obtain ⟨W, hW⟩ := (S ⊔ Z).exists_isCompl
  have hcompl : IsCompl Z (S ⊔ W) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzZ hzSW
      obtain ⟨s, hsS, w, hwW, hsw⟩ := Submodule.mem_sup.mp hzSW
      have hw : w ∈ S ⊔ Z := by
        have h1 : w = z - s := by rw [← hsw]; abel
        rw [h1]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right hzZ) (Submodule.mem_sup_left hsS)
      have hw0 : w = 0 :=
        Submodule.disjoint_def.mp hW.disjoint w hw hwW
      have hz : z = s := by rw [← hsw, hw0, add_zero]
      exact Submodule.disjoint_def.mp hdisj z (hz ▸ hsS) hzZ
    · rw [codisjoint_iff, ← sup_assoc, sup_comm Z S]
      exact codisjoint_iff.mp hW.codisjoint
  obtain ⟨lam, hlamS, hlamZ⟩ : ∃ lam : Fin 3 →
        Module.Dual K ((Fin 3 × Fin 3) → K),
      (∀ q, ∀ x ∈ S, lam q x = 0) ∧
      (∀ q r', lam q (Pi.single (p0, r') 1) =
        if r' = q then 1 else 0) := by
    refine ⟨fun q => (LinearMap.proj (p0, q)) ∘ₗ Z.subtype ∘ₗ
      Z.linearProjOfIsCompl (S ⊔ W) hcompl, ?_, ?_⟩
    · intro q x hx
      have h1 : Z.linearProjOfIsCompl (S ⊔ W) hcompl x = 0 :=
        Z.linearProjOfIsCompl_apply_right' hcompl x
          (Submodule.mem_sup_left hx)
      simp [h1]
    · intro q r'
      have h1 : Z.linearProjOfIsCompl (S ⊔ W) hcompl
            (Pi.single (p0, r') (1 : K) : (Fin 3 × Fin 3) → K) =
          (⟨(Pi.single (p0, r') (1 : K) : (Fin 3 × Fin 3) → K),
            hZmem r'⟩ : Z) :=
        Z.linearProjOfIsCompl_apply_left hcompl
          ⟨(Pi.single (p0, r') (1 : K) : (Fin 3 × Fin 3) → K),
            hZmem r'⟩
      simp only [LinearMap.comp_apply, LinearMap.proj_apply,
        Submodule.subtype_apply, h1]
      by_cases hrq : r' = q
      · subst hrq
        simp
      · have hne : (p0, q) ≠ (p0, r') := by
          intro he
          exact hrq (Prod.ext_iff.mp he).2.symm
        simp [Pi.single_apply, hne, hrq]
  have hle := nine_add_le_of_rankLE_linProj_quotient p0 S π hπ μ
    (fun j x hx => hμann j x (Submodule.mem_sup_left hx))
    (fun j q => hμann j _ (Submodule.mem_sup_right (hZmem q)))
    hμind lam hlamS hlamZ h
  omega

#print axioms mul_card_add_card_le_of_rankLE_coordProj_partial
#print axioms ten_le_rank_S3_diag
#print axioms twelve_le_rank_S3_row
#print axioms twelve_le_of_rankLE_quotient_finrank_eq_three_of_disjoint
