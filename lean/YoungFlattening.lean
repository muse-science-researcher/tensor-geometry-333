import TensorGeometry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Young (Koszul) flattening lower bound 15 for `⟨3,3,3⟩`

Landsberg–Ottaviani, *New lower bounds for the border rank of matrix
multiplication*, Theory of Computing 11 (2015), 285–298: the border rank
of `⟨n,n,n⟩` is at least `2n² - n`, hence at least `15` for `n = 3`.
Border rank lower bounds are in particular rank lower bounds; here we
formalise the rank statement directly, which is all the certificate
needs.

## The certificate used here

Project the first factor `A = Mat 3 K` (dimension 9) onto a
5-dimensional quotient `V` by

    π(e_{p,q}) = f_{p+q}        (p, q ∈ {0,1,2})

This is the polynomial-multiplication projection
`S²W* ⊗ S²W* → S⁴W*` of Landsberg–Ottaviani §3 specialised to
`m = n = 3` (so `A₀ = S⁴W*` has dimension `n + m - 1 = 5` and
`p = n - 1 = 2`), written in monomial bases.

The Koszul flattening is the linear map

    B* ⊗ Λ²V → Λ³V ⊗ C,      dim domain = 9 · 10 = 90 = dim codomain.

For the projected matrix-multiplication tensor this map is an
isomorphism: its matrix (in the bases below) has determinant `1`, and
we exhibit its inverse explicitly.  For a rank-one tensor the Koszul
map has rank at most `C(4,2) = 6` (the image lies in
`span{a ∧ e_i ∧ e_j} ⊗ c`, and `a ∧ Λ²V` is spanned by the six wedges
avoiding one coordinate where `a` is nonzero).  Hence a decomposition
of length `r` gives `90 ≤ 6r`, i.e. `15 ≤ r`.

Axiom note: the two `30 × 30` block-inverse identities
(`koszulBlock_mul_inv`, `koszulBlockInv_mul`) are checked by
`native_decide`, so the main theorems depend on `Lean.ofReduceBool`
in addition to the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).  Kernel `decide` replacements were attempted
(2026-12-18) and did not finish in reasonable time / hit the
recursion-depth limit; replacing this certificate check is an open
cleanup task.  There is no `sorry`.
-/

open Finset Matrix

namespace YoungFlattening

/-- Index type for basis wedges `e_i ∧ e_j` of `Λ²V`, `V = K⁵`. -/
abbrev PairIdx := {x : Fin 5 × Fin 5 // x.1 < x.2}

/-- Index type for basis wedges `e_i ∧ e_j ∧ e_k` of `Λ³V`, `V = K⁵`. -/
abbrev TripIdx := {x : Fin 5 × Fin 5 × Fin 5 // x.1 < x.2.1 ∧ x.2.1 < x.2.2}

/-- The alternating trilinear wedge `a ∧ b ∧ c ∈ Λ³V`, in coordinates:
the component at the triple `t` is the determinant of the `3 × 3` matrix
with columns `a, b, c` and rows `t.1, t.2.1, t.2.2`. -/
def wedge3 {K : Type*} [CommRing K] (a b c : Fin 5 → K) : TripIdx → K
  | ⟨⟨x, y, z⟩, _⟩ =>
      a x * (b y * c z - c y * b z)
      - a y * (b x * c z - c x * b z)
      + a z * (b x * c y - c x * b y)

theorem wedge3_apply {K : Type*} [CommRing K] (a b c : Fin 5 → K)
    (t : TripIdx) :
    wedge3 a b c t =
      a t.1.1 * (b t.1.2.1 * c t.1.2.2 - c t.1.2.1 * b t.1.2.2)
      - a t.1.2.1 * (b t.1.1 * c t.1.2.2 - c t.1.1 * b t.1.2.2)
      + a t.1.2.2 * (b t.1.1 * c t.1.2.1 - c t.1.1 * b t.1.2.1) := by
  obtain ⟨⟨x, y, z⟩, _⟩ := t
  rfl

/-- The wedge `a ∧ e_i ∧ e_j ∈ Λ³V`. -/
def wedgeVec {K : Type*} [CommRing K] (a : Fin 5 → K) (i j : Fin 5) :
    TripIdx → K :=
  wedge3 a (Pi.single i 1) (Pi.single j 1)

/-- `wedge3` as a linear map in its first argument. -/
def wedge3LeftLin {K : Type*} [CommRing K] (b c : Fin 5 → K) :
    (Fin 5 → K) →ₗ[K] (TripIdx → K) where
  toFun a := wedge3 a b c
  map_add' a a' := by
    funext t
    simp only [wedge3_apply, Pi.add_apply]
    ring
  map_smul' s a := by
    funext t
    simp only [wedge3_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `wedge3` as a linear map in its middle argument. -/
def wedge3MidLin {K : Type*} [CommRing K] (a c : Fin 5 → K) :
    (Fin 5 → K) →ₗ[K] (TripIdx → K) where
  toFun b := wedge3 a b c
  map_add' b b' := by
    funext t
    simp only [wedge3_apply, Pi.add_apply]
    ring
  map_smul' s b := by
    funext t
    simp only [wedge3_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem wedge3LeftLin_apply {K : Type*} [CommRing K] (a b c : Fin 5 → K) :
    wedge3LeftLin b c a = wedge3 a b c := rfl

theorem wedge3MidLin_apply {K : Type*} [CommRing K] (a b c : Fin 5 → K) :
    wedge3MidLin a c b = wedge3 a b c := rfl

/-- Two equal columns kill the determinant. -/
theorem wedge3_self_left_mid {K : Type*} [CommRing K] (a c : Fin 5 → K) :
    wedge3 a a c = 0 := by
  funext t
  simp only [wedge3_apply, Pi.zero_apply]
  ring

/-- Swapping the last two columns negates the determinant. -/
theorem wedge3_swap_mid_right {K : Type*} [CommRing K] (a b c : Fin 5 → K) :
    wedge3 a c b = -wedge3 a b c := by
  funext t
  simp only [wedge3_apply, Pi.neg_apply]
  ring

theorem wedgeVec_zero_left {K : Type*} [CommRing K] (i j : Fin 5) :
    wedgeVec (0 : Fin 5 → K) i j = 0 := by
  funext t
  simp [wedgeVec, wedge3_apply]

/-- Swapping the two basis vectors negates the wedge. -/
theorem wedgeVec_swap {K : Type*} [CommRing K] (a : Fin 5 → K) (i j : Fin 5) :
    wedgeVec a j i = -wedgeVec a i j :=
  wedge3_swap_mid_right a _ _

/-- A repeated basis vector kills the wedge. -/
theorem wedgeVec_self {K : Type*} [CommRing K] (a : Fin 5 → K) (i : Fin 5) :
    wedgeVec a i i = 0 := by
  funext t
  simp only [wedgeVec, wedge3_apply, Pi.single_apply, Pi.zero_apply]
  by_cases h1 : i = t.1.1 <;> by_cases h2 : i = t.1.2.1 <;>
    by_cases h3 : i = t.1.2.2 <;> simp [h1, h2, h3]

/-- Expansion of a vector in the standard basis. -/
theorem sum_smul_single {K : Type*} [CommRing K] (a : Fin 5 → K) :
    ∑ v, a v • (Pi.single v (1 : K) : Fin 5 → K) = a := by
  funext w
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Finset.sum_ite_eq', eq_comm]

/-- Expansion of `a` in the standard basis, inside the wedge. -/
theorem wedgeVec_eq_sum_single {K : Type*} [CommRing K] (a : Fin 5 → K)
    (i j : Fin 5) :
    wedgeVec a i j = ∑ v, a v • wedgeVec (Pi.single v 1) i j := by
  have h := congrArg (wedge3LeftLin (Pi.single i (1:K)) (Pi.single j 1))
    (sum_smul_single a)
  simp only [map_sum, _root_.map_smul, wedge3LeftLin_apply] at h
  exact h.symm

/-- Key alternating identity: `∑ m, a m • (a ∧ e_m ∧ e_j) = 0`, since
this is `a ∧ a ∧ e_j`. -/
theorem sum_smul_wedgeVec_self {K : Type*} [CommRing K] (a : Fin 5 → K)
    (j : Fin 5) :
    ∑ m, a m • wedgeVec a m j = 0 := by
  have h := congrArg (wedge3MidLin a (Pi.single j (1:K))) (sum_smul_single a)
  simp only [map_sum, _root_.map_smul, wedge3MidLin_apply] at h
  exact h.trans (wedge3_self_left_mid a _)

/-- The six generating wedges `a ∧ e_i ∧ e_j` with `i < j`, `i, j ≠ k`. -/
abbrev wedgeGens {K : Type*} [CommRing K] (a : Fin 5 → K) (k : Fin 5) :
    {p : PairIdx // p.1.1 ≠ k ∧ p.1.2 ≠ k} → (TripIdx → K) :=
  fun p => wedgeVec a p.1.1.1 p.1.1.2

/-- Every wedge `a ∧ e_i ∧ e_j` lies in the span of the six generating
wedges avoiding a coordinate `k` where `a` is nonzero.  This is the
rank-one bound `C(4,2) = 6` for the Koszul flattening. -/
theorem wedgeVec_mem_span_gens {K : Type*} [Field K] {a : Fin 5 → K}
    {k : Fin 5} (ha : a k ≠ 0) (i j : Fin 5) :
    wedgeVec a i j ∈ Submodule.span K (Set.range (wedgeGens a k)) := by
  have gen : ∀ i j : Fin 5, i ≠ k → j ≠ k →
      wedgeVec a i j ∈ Submodule.span K (Set.range (wedgeGens a k)) := by
    intro i j hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact Submodule.subset_span
        (⟨⟨⟨(i, j), h⟩, hi, hj⟩, rfl⟩ :
          wedgeVec a i j ∈ Set.range (wedgeGens a k))
    · subst h
      rw [wedgeVec_self]
      exact Submodule.zero_mem _
    · have hgen : wedgeVec a j i ∈
          Submodule.span K (Set.range (wedgeGens a k)) :=
        Submodule.subset_span
          (⟨⟨⟨(j, i), h⟩, hj, hi⟩, rfl⟩ :
            wedgeVec a j i ∈ Set.range (wedgeGens a k))
      rw [wedgeVec_swap a j i]
      exact Submodule.neg_mem _ hgen
  by_cases hi : i = k
  · rw [hi]
    by_cases hj : j = k
    · rw [hj]
      rw [wedgeVec_self]
      exact Submodule.zero_mem _
    · -- `a k • (a ∧ e_k ∧ e_j) = -∑_{m ≠ k} a m • (a ∧ e_m ∧ e_j)`
      have hsum := sum_smul_wedgeVec_self a j
      rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ k)] at hsum
      have hmem : (∑ m ∈ Finset.univ \ {k}, a m • wedgeVec a m j) ∈
          Submodule.span K (Set.range (wedgeGens a k)) := by
        apply Submodule.sum_mem
        intro m hm
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
          true_and] at hm
        exact Submodule.smul_mem _ _ (gen m j hm hj)
      have hak : a k • wedgeVec a k j ∈
          Submodule.span K (Set.range (wedgeGens a k)) := by
        have : a k • wedgeVec a k j =
            -(∑ m ∈ Finset.univ \ {k}, a m • wedgeVec a m j) := by
          rw [eq_neg_iff_add_eq_zero]
          exact hsum
        rw [this]
        exact Submodule.neg_mem _ hmem
      have := Submodule.smul_mem _ (a k)⁻¹ hak
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  · by_cases hj : j = k
    · rw [hj, wedgeVec_swap a k i]
      -- now the previous case with roles exchanged; redo via negation
      have hsum := sum_smul_wedgeVec_self a i
      rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ k)] at hsum
      have hmem : (∑ m ∈ Finset.univ \ {k}, a m • wedgeVec a m i) ∈
          Submodule.span K (Set.range (wedgeGens a k)) := by
        apply Submodule.sum_mem
        intro m hm
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
          true_and] at hm
        exact Submodule.smul_mem _ _ (gen m i hm hi)
      have hak : a k • wedgeVec a k i ∈
          Submodule.span K (Set.range (wedgeGens a k)) := by
        have h2 : a k • wedgeVec a k i =
            -(∑ m ∈ Finset.univ \ {k}, a m • wedgeVec a m i) := by
          rw [eq_neg_iff_add_eq_zero]
          exact hsum
        rw [h2]
        exact Submodule.neg_mem _ hmem
      have h3 := Submodule.smul_mem _ (a k)⁻¹ hak
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h3
      exact Submodule.neg_mem _ h3
    · exact gen i j hi hj

/-- The span of the six generating wedges has dimension at most `6`. -/
theorem finrank_span_wedgeGens_le {K : Type*} [Field K] (a : Fin 5 → K)
    (k : Fin 5) :
    Module.finrank K (Submodule.span K (Set.range (wedgeGens a k))) ≤ 6 := by
  refine (finrank_range_le_card (wedgeGens a k)).trans ?_
  have : Fintype.card {p : PairIdx // p.1.1 ≠ k ∧ p.1.2 ≠ k} = 6 := by
    fin_cases k <;> decide
  rw [this]


/-- Domain index type of the Koszul flattening: `B*` index `(q, s)`
together with a basis pair of `Λ²V`.  Cardinality `9 · 10 = 90`. -/
abbrev DomIdx := (Fin 3 × Fin 3) × PairIdx

/-- Codomain index type: a basis triple of `Λ³V` together with the `C`
index `(p, s)`.  Cardinality `10 · 9 = 90`. -/
abbrev CodIdx := TripIdx × (Fin 3 × Fin 3)

/-- `p + q` for `p q : Fin 3`, landing in `Fin 5`: the projection
`π(e_{p,q}) = f_{p+q}` on indices. -/
def addFin35 (p q : Fin 3) : Fin 5 :=
  ⟨p.val + q.val, by have h1 := p.isLt; have h2 := q.isLt; omega⟩

/-- The Koszul flattening matrix of the projected tensor
`π⟨3,3,3⟩`, `π(e_{p,q}) = f_{p+q}`, over `ℤ`.  Entry at
`((t, (p, s)), ((q, s'), (i, j)))` is the `t`-component of
`f_{p+q} ∧ e_i ∧ e_j` if `s = s'`, else `0`.  In particular the matrix
is block-diagonal in `s`, with three identical `30 × 30` blocks. -/
def koszulMat : Matrix CodIdx DomIdx ℤ :=
  fun c d =>
    if c.2.2 = d.1.2 then
      wedgeVec (Pi.single (addFin35 c.2.1 d.1.1) 1) d.2.1.1 d.2.1.2 c.1
    else 0

/-- The ten basis pairs `i < j` of `Λ²V`, in lexicographic order. -/
def pairList : Fin 10 → PairIdx :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(0, 4), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩,
    ⟨(1, 4), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩,
    ⟨(3, 4), by decide⟩]

/-- The ten basis triples `i < j < k` of `Λ³V`, in lexicographic order. -/
def tripList : Fin 10 → TripIdx :=
  ![⟨(0, 1, 2), by decide⟩, ⟨(0, 1, 3), by decide⟩, ⟨(0, 1, 4), by decide⟩,
    ⟨(0, 2, 3), by decide⟩, ⟨(0, 2, 4), by decide⟩, ⟨(0, 3, 4), by decide⟩,
    ⟨(1, 2, 3), by decide⟩, ⟨(1, 2, 4), by decide⟩, ⟨(1, 3, 4), by decide⟩,
    ⟨(2, 3, 4), by decide⟩]

/-- Position of a basis pair in `pairList`. -/
def pairNum (p : PairIdx) : Fin 10 :=
  if p.1 = (0, 1) then 0 else if p.1 = (0, 2) then 1
  else if p.1 = (0, 3) then 2 else if p.1 = (0, 4) then 3
  else if p.1 = (1, 2) then 4 else if p.1 = (1, 3) then 5
  else if p.1 = (1, 4) then 6 else if p.1 = (2, 3) then 7
  else if p.1 = (2, 4) then 8 else 9

/-- Position of a basis triple in `tripList`. -/
def tripNum (t : TripIdx) : Fin 10 :=
  if t.1 = (0, 1, 2) then 0 else if t.1 = (0, 1, 3) then 1
  else if t.1 = (0, 1, 4) then 2 else if t.1 = (0, 2, 3) then 3
  else if t.1 = (0, 2, 4) then 4 else if t.1 = (0, 3, 4) then 5
  else if t.1 = (1, 2, 3) then 6 else if t.1 = (1, 2, 4) then 7
  else if t.1 = (1, 3, 4) then 8 else 9

theorem pairList_pairNum (p : PairIdx) : pairList (pairNum p) = p := by
  revert p
  decide

theorem pairNum_pairList (n : Fin 10) : pairNum (pairList n) = n := by
  revert n
  decide

theorem tripList_tripNum (t : TripIdx) : tripList (tripNum t) = t := by
  revert t
  decide

theorem tripNum_tripList (n : Fin 10) : tripNum (tripList n) = n := by
  revert n
  decide

theorem pairNum_injective : Function.Injective pairNum := by
  intro p p' h
  have := congrArg pairList h
  rwa [pairList_pairNum, pairList_pairNum] at this

theorem tripNum_injective : Function.Injective tripNum := by
  intro t t' h
  have := congrArg tripList h
  rwa [tripList_tripNum, tripList_tripNum] at this

/-- `PairIdx ≃ Fin 10` via `pairNum` (computable). -/
def pairEquiv : PairIdx ≃ Fin 10 where
  toFun := pairNum
  invFun := pairList
  left_inv := pairList_pairNum
  right_inv := pairNum_pairList

/-- `TripIdx ≃ Fin 10` via `tripNum` (computable). -/
def tripEquiv : TripIdx ≃ Fin 10 where
  toFun := tripNum
  invFun := tripList
  left_inv := tripList_tripNum
  right_inv := tripNum_tripList

/-- `(trip, p) ↦ tripNum trip * 3 + p` as an equivalence onto `Fin 30`. -/
def blockRowEquiv : (TripIdx × Fin 3) ≃ Fin 30 :=
  (Equiv.prodCongr tripEquiv (Equiv.refl (Fin 3))).trans finProdFinEquiv

/-- `(q, pair) ↦ q * 10 + pairNum pair` as an equivalence onto `Fin 30`. -/
def blockColEquiv : (Fin 3 × PairIdx) ≃ Fin 30 :=
  (Equiv.prodCongr (Equiv.refl (Fin 3)) pairEquiv).trans finProdFinEquiv

/-- Row index in the `30 × 30` block for `(trip, p)`. -/
def blockRow (t : TripIdx) (p : Fin 3) : Fin 30 := blockRowEquiv (t, p)

/-- Column index in the `30 × 30` block for `(q, pair)`. -/
def blockCol (q : Fin 3) (pr : PairIdx) : Fin 30 := blockColEquiv (q, pr)

theorem blockColEquiv_apply (q : Fin 3) (pr : PairIdx) :
    blockColEquiv (q, pr) = blockCol q pr := rfl

/-- One `30 × 30` block of `koszulMat` (fixed `s`), as a matrix over
`Fin 30`: row index `tripNum trip * 3 + p`, column index
`q * 10 + pairNum pair`. -/
def koszulBlock : Matrix (Fin 30) (Fin 30) ℤ :=
  fun c d =>
    wedgeVec (Pi.single (addFin35 (blockRowEquiv.symm c).2
      (blockColEquiv.symm d).1) 1)
      (blockColEquiv.symm d).2.1.1 (blockColEquiv.symm d).2.1.2
      (blockRowEquiv.symm c).1

theorem koszulBlock_apply (t : TripIdx) (p q : Fin 3) (pr : PairIdx) :
    koszulBlock (blockRow t p) (blockCol q pr) =
      wedgeVec (Pi.single (addFin35 p q) 1) pr.1.1 pr.1.2 t := by
  simp [koszulBlock, blockRow, blockCol]

/-- Entries of the inverse of `koszulBlock`, row-major. -/
def koszulBlockInvEntries : Array ℤ :=
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Explicit inverse of `koszulBlock` (integer entries;
`det koszulBlock = -1`). -/
def koszulBlockInv : Matrix (Fin 30) (Fin 30) ℤ :=
  fun i j => koszulBlockInvEntries.getD (i.val * 30 + j.val) 0

/-- The block is invertible over `ℤ`, hence over every field. -/
theorem koszulBlock_mul_inv : koszulBlock * koszulBlockInv = 1 := by
  native_decide

theorem koszulBlockInv_mul : koszulBlockInv * koszulBlock = 1 := by
  native_decide

theorem blockRow_val (t : TripIdx) (p : Fin 3) :
    (blockRow t p).val = (tripNum t).val * 3 + p.val := by
  simp [blockRow, blockRowEquiv, finProdFinEquiv, tripEquiv]
  ring

/-- The inverse of the full Koszul matrix, block-diagonal in `s`. -/
def koszulMatInv : Matrix DomIdx CodIdx ℤ :=
  fun d c =>
    if d.1.2 = c.2.2 then
      koszulBlockInv (blockCol d.1.1 d.2) (blockRow c.1 c.2.1)
    else 0

/-- `koszulMat * koszulMatInv = 1` over `ℤ`, entrywise from the block
identity. -/
theorem koszulMat_mul_inv : koszulMat * koszulMatInv = 1 := by
  ext ⟨t, p, s⟩ ⟨t', p', s'⟩
  rw [Matrix.mul_apply]
  by_cases hs : s = s'
  · subst hs
    have hsum : (∑ d : DomIdx, koszulMat (t, p, s) d * koszulMatInv d (t', p', s))
        = ∑ q : Fin 3, ∑ pr : PairIdx,
            koszulBlock (blockRow t p) (blockCol q pr) *
              koszulBlockInv (blockCol q pr) (blockRow t' p') := by
      have hsplit : (∑ d : DomIdx, koszulMat (t, p, s) d *
            koszulMatInv d (t', p', s))
          = ∑ q : Fin 3, ∑ s'' : Fin 3, ∑ pr : PairIdx,
              koszulMat (t, p, s) ((q, s''), pr) *
                koszulMatInv ((q, s''), pr) (t', p', s) := by
        rw [Fintype.sum_prod_type]
        exact Fintype.sum_prod_type _
      rw [hsplit]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_eq_single s]
      · apply Finset.sum_congr rfl
        intro pr _
        simp [koszulMat, koszulMatInv, koszulBlock_apply]
      · intro s'' _ hs''
        rw [Finset.sum_eq_zero]
        intro pr _
        simp [koszulMat, koszulMatInv, hs'', Ne.symm hs'']
      · simp
    rw [hsum]
    have hblock := congrFun (congrFun koszulBlock_mul_inv (blockRow t p))
      (blockRow t' p')
    rw [Matrix.mul_apply] at hblock
    have hsum2 : (∑ q : Fin 3, ∑ pr : PairIdx,
          koszulBlock (blockRow t p) (blockCol q pr) *
            koszulBlockInv (blockCol q pr) (blockRow t' p'))
        = ∑ e : Fin 30, koszulBlock (blockRow t p) e *
            koszulBlockInv e (blockRow t' p') := by
      rw [← blockColEquiv.sum_comp
        (fun e => koszulBlock (blockRow t p) e *
          koszulBlockInv e (blockRow t' p'))]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro pr _
      rw [blockColEquiv_apply]
    rw [hsum2, hblock]
    by_cases ht : t = t'
    · subst ht
      by_cases hp : p = p'
      · subst hp
        simp
      · have hne : blockRow t p ≠ blockRow t p' := by
          intro h
          apply hp
          have hval := congrArg Fin.val h
          rw [blockRow_val, blockRow_val] at hval
          have h1 := (tripNum t).isLt
          have h2 := p.isLt
          have h3 := p'.isLt
          omega
        simp [Matrix.one_apply, hne, hp]
    · have hne : blockRow t p ≠ blockRow t' p' := by
        intro h
        apply ht
        apply tripNum_injective
        have hval := congrArg Fin.val h
        rw [blockRow_val, blockRow_val] at hval
        have h1 := (tripNum t).isLt
        have h2 := (tripNum t').isLt
        have h3 := p.isLt
        have h4 := p'.isLt
        have : (tripNum t).val = (tripNum t').val := by omega
        exact Fin.ext this
      simp [Matrix.one_apply, hne, ht]
  · have hzero : (∑ d : DomIdx, koszulMat (t, p, s) d *
        koszulMatInv d (t', p', s')) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨⟨q, s''⟩, pr⟩ _
      by_cases hs'' : s'' = s
      · have : koszulMatInv ((q, s''), pr) (t', p', s') = 0 := by
          simp [koszulMatInv, hs'', hs]
        rw [this, mul_zero]
      · have : koszulMat (t, p, s) ((q, s''), pr) = 0 := by
          simp [koszulMat, Ne.symm hs'']
        rw [this, zero_mul]
    rw [hzero]
    simp [Matrix.one_apply, hs]

/-- The Koszul flattening map over a field `K`. -/
def koszulMap (K : Type*) [Field K] : (DomIdx → K) →ₗ[K] (CodIdx → K) :=
  Matrix.toLin' (koszulMat.map (Int.castRingHom K))

/-- Its inverse, from the explicit integer inverse matrix. -/
def koszulInvMap (K : Type*) [Field K] : (CodIdx → K) →ₗ[K] (DomIdx → K) :=
  Matrix.toLin' (koszulMatInv.map (Int.castRingHom K))

theorem koszulMap_comp_inv (K : Type*) [Field K] (y : CodIdx → K) :
    koszulMap K (koszulInvMap K y) = y := by
  have hmat : (koszulMat.map (Int.castRingHom K)) *
      (koszulMatInv.map (Int.castRingHom K)) = 1 := by
    rw [← Matrix.map_mul, koszulMat_mul_inv]
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  simp only [koszulMap, koszulInvMap, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]

theorem koszulMap_surjective (K : Type*) [Field K] :
    Function.Surjective (koszulMap K) :=
  fun y => ⟨koszulInvMap K y, koszulMap_comp_inv K y⟩

/-- The Koszul flattening of `π⟨3,3,3⟩` has rank `90`: it is an
isomorphism. -/
theorem finrank_range_koszulMap (K : Type*) [Field K] :
    Module.finrank K (LinearMap.range (koszulMap K)) = 90 := by
  rw [LinearMap.range_eq_top.mpr (koszulMap_surjective K)]
  have h1 : Module.finrank K (CodIdx → K) = Fintype.card CodIdx :=
    Module.finrank_fintype_fun_eq_card K
  have h2 : Fintype.card CodIdx = 90 := by
    have hT : Fintype.card TripIdx = 10 := Fintype.card_congr tripEquiv
    simp [CodIdx, Fintype.card_prod, hT]
  rw [finrank_top, h1, h2]

/-- Casting a wedge of a basis vector from `ℤ` to `K`. -/
theorem wedgeVec_cast_single {K : Type*} [Field K] (v i j : Fin 5)
    (t : TripIdx) :
    ((wedgeVec (Pi.single v (1 : ℤ)) i j t : ℤ) : K) =
      wedgeVec (Pi.single v (1 : K)) i j t := by
  simp only [wedgeVec, wedge3_apply, Pi.single_apply]
  by_cases h1 : t.1.1 = v <;> by_cases h2 : t.1.2.1 = v <;>
    by_cases h3 : t.1.2.2 = v <;> simp [h1, h2, h3]

/-- Tensoring a wedge with a fixed third factor `C`:
`w ↦ w ⊗ C` as a linear map `(TripIdx → K) →ₗ (CodIdx → K)`. -/
def tensorC {K : Type*} [Field K] (C : Fin 3 → Fin 3 → K) :
    (TripIdx → K) →ₗ[K] (CodIdx → K) where
  toFun w c := w c.1 * C c.2.1 c.2.2
  map_add' w w' := by
    funext c
    simp [Pi.add_apply, add_mul]
  map_smul' s w := by
    funext c
    simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem card_pairIdx_avoid (k : Fin 5) :
    Fintype.card {p : PairIdx // p.1.1 ≠ k ∧ p.1.2 ≠ k} = 6 := by
  fin_cases k <;> decide

/-- **Young flattening lower bound 15** (Landsberg–Ottaviani): over any
field, `15 ≤ R(⟨3,3,3⟩)`.  In fact the same certificate bounds the
border rank, but we only formalise the rank statement. -/
theorem fifteen_le_of_rankLE {K : Type*} [Field K] {r : ℕ}
    (h : RankLE (matMulTensor 3 K) r) : 15 ≤ r := by
  obtain ⟨A, B, C, ha⟩ := h
  -- Projected first factors `a' i = π (A i) ∈ V = K⁵`.
  set a' : Fin r → (Fin 5 → K) := fun i v =>
    ∑ p : Fin 3, ∑ q : Fin 3, if p.val + q.val = v.val then A i p q else 0
    with ha'
  -- Decomposition equations in the form we need.
  have haeq : ∀ p' q' q s' p s : Fin 3,
      (∑ i, A i p' q' * B i q s' * C i p s) =
        if q' = q ∧ p = p' ∧ s = s' then 1 else 0 := by
    intro p' q' q s' p s
    have h1 := ha p' q' q s' p s
    simp only [matMulTensor] at h1
    exact h1.symm
  -- The projected tensor's entries.
  have hT0 : ∀ (v : Fin 5) (q s' p s : Fin 3),
      (∑ i, a' i v * B i q s' * C i p s) =
        if s = s' ∧ v.val = p.val + q.val then 1 else 0 := by
    intro v q s' p s
    have step1 : (∑ i, a' i v * B i q s' * C i p s)
        = ∑ p' : Fin 3, ∑ q' : Fin 3,
            (if p'.val + q'.val = v.val then
              (∑ i, A i p' q' * B i q s' * C i p s) else 0) := by
      have expand : ∀ i : Fin r, a' i v * B i q s' * C i p s
          = ∑ p' : Fin 3, ∑ q' : Fin 3,
              (if p'.val + q'.val = v.val then A i p' q' else 0) *
                B i q s' * C i p s := by
        intro i
        simp only [ha']
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p' _
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun i _ => expand i)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p' _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q' _
      by_cases hcond : p'.val + q'.val = v.val
      · rw [if_pos hcond]
        apply Finset.sum_congr rfl
        intro i _
        rw [if_pos hcond]
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg hcond]
        ring
    rw [step1]
    simp only [haeq]
    by_cases hs : s = s'
    · subst hs
      by_cases hv : v.val = p.val + q.val
      · rw [if_pos ⟨rfl, hv⟩]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · rw [if_pos (by omega : p.val + q.val = v.val),
              if_pos ⟨rfl, rfl, rfl⟩]
          · intro q' _ hq'
            by_cases hc : p.val + q'.val = v.val
            · rw [if_pos hc, if_neg]
              rintro ⟨h1, -, -⟩
              exact hq' h1
            · rw [if_neg hc]
          · simp
        · intro p' _ hp'
          apply Finset.sum_eq_zero
          intro q' _
          by_cases hc : p'.val + q'.val = v.val
          · rw [if_pos hc, if_neg]
            rintro ⟨-, h2, -⟩
            exact hp' h2.symm
          · rw [if_neg hc]
        · simp
      · rw [if_neg (by tauto : ¬(s = s ∧ v.val = p.val + q.val))]
        apply Finset.sum_eq_zero
        intro p' _
        apply Finset.sum_eq_zero
        intro q' _
        by_cases hc : p'.val + q'.val = v.val
        · rw [if_pos hc, if_neg]
          rintro ⟨h1, h2, -⟩
          apply hv
          omega
        · rw [if_neg hc]
    · rw [if_neg (by tauto : ¬(s = s' ∧ v.val = p.val + q.val))]
      apply Finset.sum_eq_zero
      intro p' _
      apply Finset.sum_eq_zero
      intro q' _
      by_cases hc : p'.val + q'.val = v.val
      · rw [if_pos hc, if_neg]
        rintro ⟨-, -, h3⟩
        exact hs h3
      · rw [if_neg hc]
  -- Choose, for each term, a coordinate where `a' i` is nonzero
  -- (or record that `a' i = 0`).
  have hchoice : ∀ i : Fin r, ∃ k : Fin 5, a' i = 0 ∨ a' i k ≠ 0 := by
    intro i
    by_cases hi : a' i = 0
    · exact ⟨0, Or.inl hi⟩
    · have : ∃ k, a' i k ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hi (funext hcon)
      obtain ⟨k, hk⟩ := this
      exact ⟨k, Or.inr hk⟩
  choose k hk using hchoice
  -- The `6r` generators: six wedges per term, tensored with `C i`.
  set G : (Σ i : Fin r, {p : PairIdx // p.1.1 ≠ k i ∧ p.1.2 ≠ k i}) →
      (CodIdx → K) :=
    fun ⟨i, p⟩ c => wedgeVec (a' i) p.1.1.1 p.1.1.2 c.1 * C i c.2.1 c.2.2
    with hG
  -- Each `wedgeC i pr` lies in the span of the generators.
  have hwedgeC : ∀ (i : Fin r) (pr : PairIdx),
      (fun c : CodIdx => wedgeVec (a' i) pr.1.1 pr.1.2 c.1 *
        C i c.2.1 c.2.2) ∈ Submodule.span K (Set.range G) := by
    intro i pr
    rcases hk i with hi | hi
    · have : (fun c : CodIdx => wedgeVec (a' i) pr.1.1 pr.1.2 c.1 *
          C i c.2.1 c.2.2) = 0 := by
        funext c
        rw [hi, wedgeVec_zero_left]
        simp
      rw [this]
      exact Submodule.zero_mem _
    · have hmem := wedgeVec_mem_span_gens hi pr.1.1 pr.1.2
      have hmap : tensorC (C i) (wedgeVec (a' i) pr.1.1 pr.1.2) ∈
          Submodule.map (tensorC (C i))
            (Submodule.span K (Set.range (wedgeGens (a' i) (k i)))) :=
        Submodule.mem_map.mpr ⟨_, hmem, rfl⟩
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨w, ⟨p, rfl⟩, rfl⟩
      exact ⟨⟨i, p⟩, rfl⟩
  -- Columns of the Koszul map lie in the span.
  have hcol : ∀ d : DomIdx, koszulMap K (Pi.single d 1) ∈
      Submodule.span K (Set.range G) := by
    intro d
    have hcolEq : koszulMap K (Pi.single d 1)
        = ∑ i, B i d.1.1 d.1.2 •
            (fun c : CodIdx => wedgeVec (a' i) d.2.1.1 d.2.1.2 c.1 *
              C i c.2.1 c.2.2) := by
      funext ⟨t, p, s⟩
      have hLHS : koszulMap K (Pi.single d 1) (t, p, s)
          = if s = d.1.2 then
              wedgeVec (Pi.single (addFin35 p d.1.1) (1 : K))
                d.2.1.1 d.2.1.2 t
            else 0 := by
        have hentry : koszulMap K (Pi.single d 1) (t, p, s)
            = ((koszulMat (t, p, s) d : ℤ) : K) := by
          simp [koszulMap, Matrix.toLin'_apply, Matrix.mulVec_single_one,
            Matrix.transpose_apply, Matrix.map_apply]
        rw [hentry]
        by_cases hs : s = d.1.2
        · rw [if_pos hs]
          simp only [koszulMat, if_pos hs]
          exact wedgeVec_cast_single _ _ _ _
        · rw [if_neg hs]
          simp [koszulMat, hs]
      rw [hLHS]
      have hwedge : ∀ i : Fin r, wedgeVec (a' i) d.2.1.1 d.2.1.2 t
          = ∑ v : Fin 5, a' i v *
              wedgeVec (Pi.single v (1 : K)) d.2.1.1 d.2.1.2 t := by
        intro i
        have h1 := congrFun (wedgeVec_eq_sum_single (a' i) d.2.1.1 d.2.1.2) t
        rw [h1, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro v _
        simp [Pi.smul_apply, smul_eq_mul]
      have hRHS : (∑ i, B i d.1.1 d.1.2 •
            (fun c : CodIdx => wedgeVec (a' i) d.2.1.1 d.2.1.2 c.1 *
              C i c.2.1 c.2.2)) (t, p, s)
          = ∑ v : Fin 5, wedgeVec (Pi.single v (1 : K)) d.2.1.1 d.2.1.2 t *
              (if s = d.1.2 ∧ v.val = p.val + d.1.1.val then 1 else 0) := by
        rw [Finset.sum_apply]
        have step1 : (∑ i, (B i d.1.1 d.1.2 •
              (fun c : CodIdx => wedgeVec (a' i) d.2.1.1 d.2.1.2 c.1 *
                C i c.2.1 c.2.2)) (t, p, s))
            = ∑ i, ∑ v : Fin 5,
                wedgeVec (Pi.single v (1 : K)) d.2.1.1 d.2.1.2 t *
                  (a' i v * B i d.1.1 d.1.2 * C i p s) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hwedge i, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          ring
        rw [step1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.mul_sum, hT0 v d.1.1 d.1.2 p s]
      rw [hRHS]
      by_cases hs : s = d.1.2
      · rw [if_pos hs]
        rw [Finset.sum_eq_single (addFin35 p d.1.1)]
        · rw [if_pos ⟨hs, rfl⟩, mul_one]
        · intro v _ hv
          rw [if_neg, mul_zero]
          rintro ⟨-, hval⟩
          apply hv
          apply Fin.ext
          exact hval
        · simp
      · rw [if_neg hs]
        symm
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg, mul_zero]
        rintro ⟨h1, -⟩
        exact hs h1
    rw [hcolEq]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (hwedgeC i d.2)
  -- Hence the whole range lies in the span of the `6r` generators.
  have hrange : LinearMap.range (koszulMap K) ≤
      Submodule.span K (Set.range G) := by
    rintro y ⟨x, rfl⟩
    have hx : x = ∑ d : DomIdx, x d • (Pi.single d (1 : K) : DomIdx → K) := by
      funext e
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Finset.sum_ite_eq', eq_comm]
    rw [hx, map_sum]
    apply Submodule.sum_mem
    intro d _
    rw [_root_.map_smul]
    exact Submodule.smul_mem _ _ (hcol d)
  -- Count dimensions: `90 ≤ 6r`.
  have h90 := finrank_range_koszulMap K
  have hle : Module.finrank K (LinearMap.range (koszulMap K)) ≤
      Module.finrank K (Submodule.span K (Set.range G)) :=
    Submodule.finrank_mono hrange
  have hcard : Module.finrank K (Submodule.span K (Set.range G)) ≤ 6 * r := by
    have h1 := finrank_range_le_card (R := K) G
    have h2 : Fintype.card (Σ i : Fin r,
        {p : PairIdx // p.1.1 ≠ k i ∧ p.1.2 ≠ k i}) = 6 * r := by
      rw [Fintype.card_sigma]
      simp [card_pairIdx_avoid, Finset.sum_const, Finset.card_univ, mul_comm]
    rw [h2] at h1
    exact h1
  omega

/-- Corollary: the machine-checked lower bound for `⟨3,3,3⟩` over `ℚ`
improves from flattening's `9` to `15`. -/
theorem fifteen_le_tensorRank_three :
    15 ≤ tensorRank (matMulTensor 3 ℚ) :=
  le_tensorRank ⟨23, rankLE_matMulTensor_three⟩
    (fun _ hr => fifteen_le_of_rankLE hr)

end YoungFlattening
