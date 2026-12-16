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
