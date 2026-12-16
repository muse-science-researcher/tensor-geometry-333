import Mathlib

/-!
# Tensor rank skeleton for the matrix multiplication tensor

Status: compiles with Lean v4.15.0 + Mathlib v4.15.0
(see `README.md` in this directory for setup and build instructions).

Contents:
* entrywise definition of a 3-tensor on `n × n` matrices,
* `RankLE T r`: rank at most `r`, defined as existence of a decomposition,
* the matrix multiplication tensor `matMulTensor n K`, in particular
  `⟨3,3,3⟩` is `matMulTensor 3 K`,
* Strassen's rank-7 decomposition of `⟨2,2,2⟩`, proved entrywise over
  `ℤ` by `decide` and transported to `ℚ` along the ring hom `ℤ → ℚ`
  (`decide` does not reduce rational arithmetic in the kernel, and a
  `fin_cases` + `simp`/`norm_num` proof timed out; the statement over
  `ℚ` is unchanged).

* Laderman's 23-term decomposition of `⟨3,3,3⟩`, likewise proved
  entrywise over `ℤ` and transported to `ℚ`. The coefficients are
  generated mechanically from `../laderman_coefficients.json` by
  `../gen_laderman_lean.py` (transcribed from Courtois–Bard–Hulme,
  arXiv:1108.2830, §2.4; all 729 entries verified externally by
  `../verify_laderman_coefficients.py`). Do not edit them by hand.
-/

/-- An `n × n` matrix over `K`, as a function of its two indices. -/
abbrev Mat (n : ℕ) (K : Type*) := Fin n → Fin n → K

/-- A 3-tensor on `n × n` matrices, given entrywise:
`T (p,q) (r,s) (t,u)` is the coefficient of `e_{pq} ⊗ e_{rs} ⊗ e_{tu}`. -/
def Tensor3 (n : ℕ) (K : Type*) :=
  (Fin n × Fin n) → (Fin n × Fin n) → (Fin n × Fin n) → K

/-- `RankLE T r` means `T` is a sum of `r` rank-one tensors
`a i ⊗ b i ⊗ c i`, checked entrywise. -/
def RankLE {n : ℕ} {K : Type*} [CommRing K] (T : Tensor3 n K) (r : ℕ) : Prop :=
  ∃ a b c : Fin r → Mat n K,
    ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u

/-- The matrix multiplication tensor `⟨n,n,n⟩`:
the coefficient of `e_{pq} ⊗ e_{rs} ⊗ e_{tu}` is `1` iff
`q = r`, `t = p` and `u = s` (the term `A_{pq} B_{rs}` contributes to
the output entry `C_{tu}` exactly in that case), and `0` otherwise. -/
def matMulTensor (n : ℕ) (K : Type*) [Zero K] [One K] : Tensor3 n K :=
  fun (p, q) (r, s) (t, u) => if q = r ∧ t = p ∧ u = s then 1 else 0

/-- `⟨3,3,3⟩` over a field `K`. Its rank is open in characteristic zero
(known range `19 ≤ R ≤ 23`) and over `𝔽₃`; over `𝔽₂` the rank is `23`
(2026, Lean-verified certificate; reference to be inserted). -/
def tensor333 (K : Type*) [Zero K] [One K] : Tensor3 3 K :=
  matMulTensor 3 K

/-- Rank bounds transport along ring homs: apply `f` to every
coefficient of a decomposition. -/
theorem RankLE.map {n r : ℕ} {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) {T : Tensor3 n K} (h : RankLE T r) :
    RankLE (fun x y z => f (T x y z)) r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun i p q => f (a i p q), fun i p q => f (b i p q),
    fun i p q => f (c i p q), ?_⟩
  intro p q r' s t u
  show f (T (p, q) (r', s) (t, u)) =
    ∑ i, f (a i p q) * f (b i r' s) * f (c i t u)
  rw [h p q r' s t u, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]

/-- The matrix multiplication tensor is defined over `ℤ` and maps to
itself under any ring hom, since its entries are `0` and `1`. -/
theorem matMulTensor_map {n : ℕ} {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) :
    (fun x y z => f (matMulTensor n K x y z)) = matMulTensor n L := by
  funext ⟨p, q⟩ ⟨r, s⟩ ⟨t, u⟩
  by_cases h : q = r ∧ t = p ∧ u = s <;> simp [matMulTensor, h]

/-! ## Strassen's decomposition of `⟨2,2,2⟩`

With `A = [[a,b],[c,d]]`, `B = [[e,f],[g,h]]`, the seven products are
`M₁=(a+d)(e+h)`, `M₂=(c+d)e`, `M₃=a(f-h)`, `M₄=d(g-e)`, `M₅=(a+b)h`,
`M₆=(c-a)(e+f)`, `M₇=(b-d)(g+h)`, and the output entries are
`C₁₁=M₁+M₄-M₅+M₇`, `C₁₂=M₃+M₅`, `C₂₁=M₂+M₄`, `C₂₂=M₁-M₂+M₃+M₆`
(Strassen 1969). The three lists below are the coefficient matrices of
the `A`-forms, the `B`-forms and the output combinations, in the order
`M₁, …, M₇`. These coefficients were checked entrywise by an external
script before being written here. -/

def strassenA : Fin 7 → Mat 2 ℤ :=
  ![!![1, 0; 0, 1],   -- M₁: a + d
    !![0, 0; 1, 1],   -- M₂: c + d
    !![1, 0; 0, 0],   -- M₃: a
    !![0, 0; 0, 1],   -- M₄: d
    !![1, 1; 0, 0],   -- M₅: a + b
    !![-1, 0; 1, 0],  -- M₆: c - a
    !![0, 1; 0, -1]]  -- M₇: b - d

def strassenB : Fin 7 → Mat 2 ℤ :=
  ![!![1, 0; 0, 1],   -- M₁: e + h
    !![1, 0; 0, 0],   -- M₂: e
    !![0, 1; 0, -1],  -- M₃: f - h
    !![-1, 0; 1, 0],  -- M₄: g - e
    !![0, 0; 0, 1],   -- M₅: h
    !![1, 1; 0, 0],   -- M₆: e + f
    !![0, 0; 1, 1]]   -- M₇: g + h

def strassenC : Fin 7 → Mat 2 ℤ :=
  ![!![1, 0; 0, 1],   -- M₁ → C₁₁ + C₂₂
    !![0, 0; 1, -1],  -- M₂ → C₂₁ - C₂₂
    !![0, 1; 0, 1],   -- M₃ → C₁₂ + C₂₂
    !![1, 0; 1, 0],   -- M₄ → C₁₁ + C₂₁
    !![-1, 1; 0, 0],  -- M₅ → -C₁₁ + C₁₂
    !![0, 0; 0, 1],   -- M₆ → C₂₂
    !![1, 0; 0, 0]]   -- M₇ → C₁₁

/-- Strassen: `⟨2,2,2⟩` has rank at most `7` over `ℤ`, checked
entrywise (all 64 entries) by kernel computation. -/
theorem rankLE_matMulTensor_two_int : RankLE (matMulTensor 2 ℤ) 7 :=
  ⟨strassenA, strassenB, strassenC, by decide⟩

/-- Strassen: `⟨2,2,2⟩` has rank at most `7` over `ℚ`.
(Equality, i.e. the matching lower bound, is not formalised here.) -/
theorem rankLE_matMulTensor_two : RankLE (matMulTensor 2 ℚ) 7 := by
  have h := rankLE_matMulTensor_two_int.map (Int.castRingHom ℚ)
  rwa [matMulTensor_map] at h

/-! ## Laderman's decomposition of `⟨3,3,3⟩`

Laderman (1976) gave a decomposition of `⟨3,3,3⟩` into 23 rank-one
terms with coefficients in `{-1, 0, 1}`, so it works over any ring.
The three lists below are the coefficient matrices `U_α`, `V_α`,
`W_α` (`α = 1, …, 23`) in the convention

  `C[t][u] = ∑_α W_α[t][u] * (∑_{p,q} U_α[p][q] A[p][q])
                          * (∑_{r,s} V_α[r][s] B[r][s])`,

i.e. `∑_α U_α[p][q] * V_α[r][s] * W_α[t][u]` is `1` iff `q = r`,
`t = p` and `u = s`, matching `matMulTensor` above (the tensor
`∑_{i,j,k} e_{ij} ⊗ e_{jk} ⊗ e_{ik}`).

The coefficients were transcribed from Courtois–Bard–Hulme
(arXiv:1108.2830, §2.4), verified on all 729 entries by
`../verify_laderman_coefficients.py`, and generated into Lean
mechanically by `../gen_laderman_lean.py` from
`../laderman_coefficients.json`. Do not edit them by hand;
regenerate instead. -/

/-- Laderman `A`-form coefficient matrices `U_α`. -/
def ladermanA : Fin 23 → Mat 3 ℤ :=
  ![!![1, -1, -1; 1, -1, 0; 0, -1, -1],
    !![1, 0, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 1, 0; 0, 0, 0],
    !![-1, 0, 0; -1, 1, 0; 0, 0, 0],
    !![0, 0, 0; -1, 1, 0; 0, 0, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, 0],
    !![1, 0, 0; 0, 0, 0; 1, 1, 0],
    !![1, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 0; 1, 1, 0],
    !![1, 1, -1; 0, -1, 1; 1, 1, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 1; 0, 0, 0; 0, 1, 1],
    !![0, 0, 1; 0, 0, 0; 0, 0, 1],
    !![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, -1, -1],
    !![0, 0, 1; 0, 1, -1; 0, 0, 0],
    !![0, 0, -1; 0, 0, 1; 0, 0, 0],
    !![0, 0, 0; 0, 1, -1; 0, 0, 0],
    !![0, 1, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 1]]

/-- Laderman `B`-form coefficient matrices `V_α`. -/
def ladermanB : Fin 23 → Mat 3 ℤ :=
  ![!![0, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 1, 0; 0, 1, 0; 0, 0, 0],
    !![1, -1, 0; 1, -1, -1; 1, 0, -1],
    !![-1, 1, 0; 0, 1, 0; 0, 0, 0],
    !![-1, 1, 0; 0, 0, 0; 0, 0, 0],
    !![-1, 0, 0; 0, 0, 0; 0, 0, 0],
    !![1, 0, -1; 0, 0, 1; 0, 0, 0],
    !![0, 0, -1; 0, 0, 1; 0, 0, 0],
    !![1, 0, -1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![-1, 0, 1; 1, -1, -1; -1, 1, 0],
    !![0, 0, 0; 0, 1, 0; 1, -1, 0],
    !![0, 0, 0; 0, -1, 0; 0, 1, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 0; -1, 1, 0],
    !![0, 0, 0; 0, 0, 1; -1, 0, 1],
    !![0, 0, 0; 0, 0, 1; 0, 0, 1],
    !![0, 0, 0; 0, 0, 0; 1, 0, -1],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 1, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 1]]

/-- Laderman output coefficient matrices `W_α`. -/
def ladermanC : Fin 23 → Mat 3 ℤ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 1, 1, 0; 0, 0, 0],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0],
    !![0, -1, 0; 1, 1, 0; 0, 0, 0],
    !![0, 1, 0; 0, -1, 0; 0, 0, 0],
    !![-1, -1, -1; 1, 1, 0; 1, 0, 1],
    !![0, 0, -1; 0, 0, 0; 1, 0, 1],
    !![0, 0, 0; 0, 0, 0; -1, 0, -1],
    !![0, 0, 1; 0, 0, 0; 0, 0, -1],
    !![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, -1, 0; 0, 0, 0; 1, 1, 0],
    !![0, 0, 0; 0, 0, 0; 1, 1, 0],
    !![1, 1, 1; 1, 0, 1; -1, -1, 0],
    !![0, 1, 0; 0, 0, 0; 0, -1, 0],
    !![0, 0, 1; 1, 0, 1; 0, 0, 0],
    !![0, 0, 0; 1, 0, 1; 0, 0, 0],
    !![0, 0, 1; 0, 0, 1; 0, 0, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 1]]

/-- Laderman: `⟨3,3,3⟩` has rank at most `23` over `ℤ`, checked
entrywise (all 729 entries) by kernel computation. -/
theorem rankLE_matMulTensor_three_int : RankLE (matMulTensor 3 ℤ) 23 :=
  ⟨ladermanA, ladermanB, ladermanC, by decide⟩

/-- Laderman: `⟨3,3,3⟩` has rank at most `23` over `ℚ`.
(Whether `22` or fewer suffice in characteristic zero is open;
the known lower bound is `19`.) -/
theorem rankLE_matMulTensor_three : RankLE (matMulTensor 3 ℚ) 23 := by
  have h := rankLE_matMulTensor_three_int.map (Int.castRingHom ℚ)
  rwa [matMulTensor_map] at h

/-! ## Flattening lower bound

The first flattening of `⟨n,n,n⟩` has rank `n^2`: in any decomposition
with `r` terms, the `n^2` vectors `(a i p q)_i` (one for each entry
`(p,q)` of the first factor) are linearly independent in `K^r`.
Indeed, a relation `∑_{p,q} g_{pq} a_i(p,q) = 0` for all `i`, fed into
the decomposition equation at `(r',s) = (q₀,q₀)`, `(t,u) = (p₀,q₀)`,
leaves only the `(p₀,q₀)` term, so `g_{p₀q₀} = 0`. Hence `n^2 ≤ r`
over any field. For `n = 3` this is the trivial bound `9 ≤ R`; it is
the first rung of the flattening ladder (Young flattenings and
apolarity give `15`, `16`, `17`, and Bläser's substitution argument
gives `19`), and it fixes the shape a Lean-checkable lower-bound
certificate takes: exhibit linearly independent vectors forced by the
decomposition equations. -/

theorem sq_le_of_rankLE_matMulTensor {n r : ℕ} {K : Type*} [Field K]
    (h : RankLE (matMulTensor n K) r) : n * n ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun pq : Fin n × Fin n => fun i => a i pq.1 pq.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨p₀, q₀⟩
    have hgi : ∀ i, ∑ pq, g pq * a i pq.1 pq.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (p₀, q₀) =
        ∑ pq, g pq * matMulTensor n K pq (q₀, q₀) (p₀, q₀) := by
      rw [Finset.sum_eq_single (p₀, q₀)]
      · simp [matMulTensor]
      · intro pq _ hne
        obtain ⟨p, q⟩ := pq
        simp only [matMulTensor]
        split_ifs with hcond
        · exact absurd (Prod.ext hcond.2.1.symm hcond.1) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ pq : Fin n × Fin n,
        g pq * matMulTensor n K pq (q₀, q₀) (p₀, q₀) =
          ∑ i, (g pq * a i pq.1 pq.2) * (b i q₀ q₀ * c i p₀ q₀) := by
      intro ⟨p, q⟩
      rw [ha p q q₀ q₀ p₀ q₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Flattening bound for `⟨3,3,3⟩` over `ℚ`: any decomposition has at
least `9` terms. (The known lower bound is `19`; this is the first,
machine-checked rung.) -/
theorem nine_le_of_rankLE_matMulTensor_three {r : ℕ}
    (h : RankLE (matMulTensor 3 ℚ) r) : 9 ≤ r :=
  sq_le_of_rankLE_matMulTensor h

/-! ## Rank itself

`tensorRank T` is the least `r` with `RankLE T r` (junk value `0` if
no decomposition exists, which cannot happen for the tensors treated
here: Laderman gives existence for `⟨3,3,3⟩`). The lemmas below are
the interface every later bound should use: a decomposition bounds
the rank above, a forced lower bound for every decomposition bounds
it below, and `RankLE T r ↔ tensorRank T ≤ r` once existence is
known. -/

/-- Padding a decomposition with a zero term: rank at most `r`
implies rank at most `r + 1`. -/
theorem RankLE.succ {n r : ℕ} {K : Type*} [CommRing K] {T : Tensor3 n K}
    (h : RankLE T r) : RankLE T (r + 1) := by
  obtain ⟨a, b, c, ha⟩ := h
  refine ⟨Fin.snoc a 0, Fin.snoc b 0, Fin.snoc c 0, fun p q r' s t u => ?_⟩
  rw [ha p q r' s t u, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc]

/-- Monotonicity: rank at most `r` implies rank at most any `s ≥ r`. -/
theorem RankLE.mono {n r s : ℕ} {K : Type*} [CommRing K] {T : Tensor3 n K}
    (h : RankLE T r) (hrs : r ≤ s) : RankLE T s := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hrs
  induction k with
  | zero => simpa using h
  | succ k ih => exact (ih (Nat.le_add_right r k)).succ

/-- The rank of `T`: the least number of rank-one terms in a
decomposition, as `sInf` of the set of feasible lengths. -/
noncomputable def tensorRank {n : ℕ} {K : Type*} [CommRing K]
    (T : Tensor3 n K) : ℕ :=
  sInf {r | RankLE T r}

theorem tensorRank_le_of_rankLE {n r : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} (h : RankLE T r) : tensorRank T ≤ r :=
  Nat.sInf_le h

/-- The rank is attained, provided some decomposition exists. -/
theorem rankLE_tensorRank {n : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} (h : ∃ r, RankLE T r) :
    RankLE T (tensorRank T) :=
  Nat.sInf_mem h

/-- A bound forced on every decomposition bounds the rank below. -/
theorem le_tensorRank {n m : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} (h : ∃ r, RankLE T r)
    (hm : ∀ r, RankLE T r → m ≤ r) : m ≤ tensorRank T :=
  hm _ (rankLE_tensorRank h)

/-- With existence known, `RankLE T r` is exactly `tensorRank T ≤ r`. -/
theorem rankLE_iff_tensorRank_le {n r : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} (h : ∃ r, RankLE T r) :
    RankLE T r ↔ tensorRank T ≤ r :=
  ⟨tensorRank_le_of_rankLE, fun hr => (rankLE_tensorRank h).mono hr⟩

/-- The zero tensor has rank `0`. -/
theorem tensorRank_zero {n : ℕ} {K : Type*} [CommRing K] :
    tensorRank (fun _ _ _ => (0 : K) : Tensor3 n K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply tensorRank_le_of_rankLE
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun p q r' s t u => by simp⟩

/-- Machine-checked range for `⟨3,3,3⟩` over `ℚ` in this file:
`9 ≤ R ≤ 23` (flattening below, Laderman above). The known range is
`19 ≤ R ≤ 23`; closing the gap is the open problem. -/
theorem tensorRank_matMulTensor_three_mem :
    9 ≤ tensorRank (matMulTensor 3 ℚ) ∧
      tensorRank (matMulTensor 3 ℚ) ≤ 23 :=
  ⟨le_tensorRank ⟨23, rankLE_matMulTensor_three⟩
      fun _ hr => nine_le_of_rankLE_matMulTensor_three hr,
   tensorRank_le_of_rankLE rankLE_matMulTensor_three⟩

/-! ## Restriction / substitution monotonicity

The substitution method (Bläser's `19` for `⟨3,3,3⟩` is of this
family) rests on one elementary fact: applying a linear map to each
factor of a tensor cannot increase its rank.  Concretely, if
`T = ∑ᵢ aᵢ ⊗ bᵢ ⊗ cᵢ` and `P, Q, R` are matrices acting on the three
factors (entrywise, on the `Fin n × Fin n` index), then the
transformed tensor `∑ᵢ (P aᵢ) ⊗ (Q bᵢ) ⊗ (R cᵢ)` has a decomposition
with the same number of terms.  Hence any lower bound proved for a
restriction / substitution of `T` is a lower bound for `T` itself:
this is the certificate shape a substitution argument must be
reduced to before it can be checked here.  (It does not by itself
give `19`: the work in Bläser's argument is choosing substitutions
adapted to a hypothetical decomposition and counting the terms that
survive, which is not formalised yet.) -/

/-- Apply matrices `P, Q, R` (acting on the `Fin n × Fin n` index) to
the three factors of `T`. -/
def transformTensor {n : ℕ} {K : Type*} [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (T : Tensor3 n K) : Tensor3 n K :=
  fun x y z => ∑ x', ∑ y', ∑ z',
    P x x' * Q y y' * R z z' * T x' y' z'

/-- The transformed tensor, entrywise, in terms of a decomposition of
`T`: each factor is transformed separately.  Exposed (rather than
hidden inside `RankLE.transform`) because the substitution counting
argument below needs to know *which* terms of the transformed
decomposition vanish. -/
theorem transformTensor_eq_sum {n r : ℕ} {K : Type*} [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (p q r' s t u : Fin n) :
    transformTensor P Q R T (p, q) (r', s) (t, u) =
      ∑ i, (∑ x', P (p, q) x' * a i x'.1 x'.2) *
        (∑ y', Q (r', s) y' * b i y'.1 y'.2) *
        (∑ z', R (t, u) z' * c i z'.1 z'.2) := by
  show (∑ x', ∑ y', ∑ z',
      P (p, q) x' * Q (r', s) y' * R (t, u) z' * T x' y' z') =
    ∑ i, (∑ x', P (p, q) x' * a i x'.1 x'.2) *
      (∑ y', Q (r', s) y' * b i y'.1 y'.2) *
      (∑ z', R (t, u) z' * c i z'.1 z'.2)
  have hT : ∀ x' y' z' : Fin n × Fin n,
      T x' y' z' = ∑ i, a i x'.1 x'.2 * b i y'.1 y'.2 * c i z'.1 z'.2 := by
    intro ⟨p₁, q₁⟩ ⟨r₁, s₁⟩ ⟨t₁, u₁⟩
    exact ha p₁ q₁ r₁ s₁ t₁ u₁
  have reorder : ∀ F : (Fin n × Fin n) → (Fin n × Fin n) →
        (Fin n × Fin n) → Fin r → K,
      (∑ x', ∑ y', ∑ z', ∑ i, F x' y' z' i) =
        ∑ i, ∑ z', ∑ y', ∑ x', F x' y' z' i := by
    intro F
    calc (∑ x', ∑ y', ∑ z', ∑ i, F x' y' z' i)
        = ∑ x', ∑ y', ∑ i, ∑ z', F x' y' z' i := by
          apply Finset.sum_congr rfl; intro x' _
          apply Finset.sum_congr rfl; intro y' _
          exact Finset.sum_comm
      _ = ∑ x', ∑ i, ∑ y', ∑ z', F x' y' z' i := by
          apply Finset.sum_congr rfl; intro x' _
          exact Finset.sum_comm
      _ = ∑ i, ∑ x', ∑ y', ∑ z', F x' y' z' i := Finset.sum_comm
      _ = ∑ i, ∑ x', ∑ z', ∑ y', F x' y' z' i := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro x' _
          exact Finset.sum_comm
      _ = ∑ i, ∑ z', ∑ x', ∑ y', F x' y' z' i := by
          apply Finset.sum_congr rfl; intro i _
          exact Finset.sum_comm
      _ = ∑ i, ∑ z', ∑ y', ∑ x', F x' y' z' i := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro z' _
          exact Finset.sum_comm
  simp_rw [hT, Finset.mul_sum, Finset.sum_mul]
  rw [reorder]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro z' _
  apply Finset.sum_congr rfl; intro y' _
  apply Finset.sum_congr rfl; intro x' _
  ring

/-- Restriction monotonicity: transforming each factor linearly does
not increase the number of rank-one terms needed. -/
theorem RankLE.transform {n r : ℕ} {K : Type*} [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K} (h : RankLE T r) :
    RankLE (transformTensor P Q R T) r := by
  obtain ⟨a, b, c, ha⟩ := h
  exact ⟨fun i p q => ∑ x', P (p, q) x' * a i x'.1 x'.2,
    fun i p q => ∑ y', Q (p, q) y' * b i y'.1 y'.2,
    fun i p q => ∑ z', R (p, q) z' * c i z'.1 z'.2,
    fun p q r' s t u => transformTensor_eq_sum P Q R ha p q r' s t u⟩

/-- Deleting vanishing terms: if the first factor of every term in
`J` is zero, those terms contribute nothing and `T` already has a
decomposition with `r - |J|` terms. -/
theorem rankLE_of_zero_first_factor {n r : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r)) (hJ : ∀ i ∈ J, ∀ p q, a i p q = 0) :
    RankLE T (r - J.card) := by
  have hcard : Jᶜ.card = r - J.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e := Jᶜ.orderIsoOfFin hcard
  refine ⟨fun i => a (e i).1, fun i => b (e i).1, fun i => c (e i).1,
    fun p q r' s t u => ?_⟩
  rw [ha p q r' s t u]
  have hsum : (∑ i, a (e i).1 p q * b (e i).1 r' s * c (e i).1 t u) =
      ∑ i ∈ Jᶜ, a i p q * b i r' s * c i t u := by
    exact (Equiv.sum_comp e.toEquiv
      (fun i : ↥Jᶜ => a i.1 p q * b i.1 r' s * c i.1 t u)).trans
      (Finset.sum_coe_sort Jᶜ
        (fun i => a i p q * b i r' s * c i t u))
  rw [hsum]
  exact (Finset.sum_subset (Finset.subset_univ Jᶜ) (fun i _ hi => by
    have hiJ : i ∈ J := by
      by_contra hcon
      exact hi (Finset.mem_compl.mpr hcon)
    rw [hJ i hiJ p q, zero_mul, zero_mul])).symm

/-- Substitution counting, the skeleton of Bläser's argument: given a
decomposition of `T` with `r` terms and a substitution `P, Q, R`
that kills the first factor of every term in `J`, if every
decomposition of the substituted tensor needs at least `m` terms,
then `m + |J| ≤ r` — the surviving terms alone must already realise
the substituted tensor, and the killed terms are extra.  What
remains for a concrete bound such as `19` is choosing, for a
hypothetical decomposition of `⟨3,3,3⟩`, a substitution killing many
terms while keeping the substituted tensor's rank provably large. -/
theorem add_card_le_of_substitution {n r m : ℕ} {K : Type*} [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ x', P (p, q) x' * a i x'.1 x'.2 = 0)
    (hm : ∀ s, RankLE (transformTensor P Q R T) s → m ≤ s) :
    m + J.card ≤ r := by
  have hsurv : RankLE (transformTensor P Q R T) (r - J.card) :=
    rankLE_of_zero_first_factor
      (fun p q r' s t u => transformTensor_eq_sum P Q R ha p q r' s t u)
      J hJ
  have hle := hm _ hsurv
  have hJr : J.card ≤ r := by
    calc J.card ≤ Fintype.card (Fin r) := Finset.card_le_univ J
      _ = r := Fintype.card_fin r
  omega

/-- Lower-bound transfer: if every decomposition of a transform of
`T` needs at least `m` terms, so does every decomposition of `T`.
This is the form in which a substitution lower bound for
`⟨3,3,3⟩` would be consumed. -/
theorem le_of_transform {n m : ℕ} {K : Type*} [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K}
    (hm : ∀ r, RankLE (transformTensor P Q R T) r → m ≤ r)
    {r : ℕ} (h : RankLE T r) : m ≤ r :=
  hm r (h.transform P Q R)

/-! ## Substitution counting on the second and third factors

The counting skeleton above was stated for the first factor, but a
substitution argument may kill terms through any of the three
factors (the classical arguments use whichever factor the chosen
projection acts on).  The two variants below record that the same
`m + |J| ≤ r` conclusion holds when the substitution kills the
second, resp. third, factor of every term in `J`.  The proofs are
the first-factor proof with the zero factor moved. -/

/-- Deleting terms whose second factor is zero. -/
theorem rankLE_of_zero_second_factor {n r : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r)) (hJ : ∀ i ∈ J, ∀ p q, b i p q = 0) :
    RankLE T (r - J.card) := by
  have hcard : Jᶜ.card = r - J.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e := Jᶜ.orderIsoOfFin hcard
  refine ⟨fun i => a (e i).1, fun i => b (e i).1, fun i => c (e i).1,
    fun p q r' s t u => ?_⟩
  rw [ha p q r' s t u]
  have hsum : (∑ i, a (e i).1 p q * b (e i).1 r' s * c (e i).1 t u) =
      ∑ i ∈ Jᶜ, a i p q * b i r' s * c i t u := by
    exact (Equiv.sum_comp e.toEquiv
      (fun i : ↥Jᶜ => a i.1 p q * b i.1 r' s * c i.1 t u)).trans
      (Finset.sum_coe_sort Jᶜ
        (fun i => a i p q * b i r' s * c i t u))
  rw [hsum]
  exact (Finset.sum_subset (Finset.subset_univ Jᶜ) (fun i _ hi => by
    have hiJ : i ∈ J := by
      by_contra hcon
      exact hi (Finset.mem_compl.mpr hcon)
    rw [hJ i hiJ r' s, mul_zero, zero_mul])).symm

/-- Deleting terms whose third factor is zero. -/
theorem rankLE_of_zero_third_factor {n r : ℕ} {K : Type*} [CommRing K]
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r)) (hJ : ∀ i ∈ J, ∀ p q, c i p q = 0) :
    RankLE T (r - J.card) := by
  have hcard : Jᶜ.card = r - J.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e := Jᶜ.orderIsoOfFin hcard
  refine ⟨fun i => a (e i).1, fun i => b (e i).1, fun i => c (e i).1,
    fun p q r' s t u => ?_⟩
  rw [ha p q r' s t u]
  have hsum : (∑ i, a (e i).1 p q * b (e i).1 r' s * c (e i).1 t u) =
      ∑ i ∈ Jᶜ, a i p q * b i r' s * c i t u := by
    exact (Equiv.sum_comp e.toEquiv
      (fun i : ↥Jᶜ => a i.1 p q * b i.1 r' s * c i.1 t u)).trans
      (Finset.sum_coe_sort Jᶜ
        (fun i => a i p q * b i r' s * c i t u))
  rw [hsum]
  exact (Finset.sum_subset (Finset.subset_univ Jᶜ) (fun i _ hi => by
    have hiJ : i ∈ J := by
      by_contra hcon
      exact hi (Finset.mem_compl.mpr hcon)
    rw [hJ i hiJ t u, mul_zero])).symm

/-- Substitution counting, second-factor form: if the substitution
kills the second factor of every term in `J` and the substituted
tensor needs at least `m` terms, then `m + |J| ≤ r`. -/
theorem add_card_le_of_substitution_second {n r m : ℕ} {K : Type*}
    [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ y', Q (p, q) y' * b i y'.1 y'.2 = 0)
    (hm : ∀ s, RankLE (transformTensor P Q R T) s → m ≤ s) :
    m + J.card ≤ r := by
  have hsurv : RankLE (transformTensor P Q R T) (r - J.card) :=
    rankLE_of_zero_second_factor
      (fun p q r' s t u => transformTensor_eq_sum P Q R ha p q r' s t u)
      J hJ
  have hle := hm _ hsurv
  have hJr : J.card ≤ r := by
    calc J.card ≤ Fintype.card (Fin r) := Finset.card_le_univ J
      _ = r := Fintype.card_fin r
  omega

/-- Substitution counting, third-factor form: if the substitution
kills the third factor of every term in `J` and the substituted
tensor needs at least `m` terms, then `m + |J| ≤ r`.  This is the
form consumed when the projection in a commutator-type argument
acts on the output (third) factor. -/
theorem add_card_le_of_substitution_third {n r m : ℕ} {K : Type*}
    [CommRing K]
    (P Q R : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, ∑ z', R (p, q) z' * c i z'.1 z'.2 = 0)
    (hm : ∀ s, RankLE (transformTensor P Q R T) s → m ≤ s) :
    m + J.card ≤ r := by
  have hsurv : RankLE (transformTensor P Q R T) (r - J.card) :=
    rankLE_of_zero_third_factor
      (fun p q r' s t u => transformTensor_eq_sum P Q R ha p q r' s t u)
      J hJ
  have hle := hm _ hsurv
  have hJr : J.card ≤ r := by
    calc J.card ≤ Fintype.card (Fin r) := Finset.card_le_univ J
      _ = r := Fintype.card_fin r
  omega

/-! ## Coordinate substitution: setting variables to zero

The substitution method, concretely, sets some of the first-factor
variables (entries of `A`) to zero.  In the `transformTensor`
language that is the diagonal projection `coordProj S` below, which
keeps the coordinates outside `S` and kills those in `S`.  A term
whose first factor is *supported on `S`* (zero at every coordinate
outside `S`) is then killed outright, which is exactly the
hypothesis `add_card_le_of_substitution` consumes.  What this does
not do: choose `S` adapted to a hypothetical decomposition, or bound
the rank of the substituted tensor from below — those are the
mathematical content of Bläser's `19`. -/

/-- The identity transform on one factor. -/
def idTransform {n : ℕ} {K : Type*} [CommRing K] :
    (Fin n × Fin n) → (Fin n × Fin n) → K :=
  fun x x' => if x = x' then 1 else 0

/-- Coordinate projection killing the coordinates in `S`:
the substitution "set the `A`-entries in `S` to zero". -/
def coordProj {n : ℕ} {K : Type*} [CommRing K]
    (S : Finset (Fin n × Fin n)) :
    (Fin n × Fin n) → (Fin n × Fin n) → K :=
  fun x x' => if x = x' ∧ x ∉ S then 1 else 0

/-- Applying `coordProj S` to a first factor zeroes its `S`-entries
and leaves the others untouched. -/
theorem coordProj_apply {n : ℕ} {K : Type*} [CommRing K]
    (S : Finset (Fin n × Fin n)) (a : Mat n K) (p q : Fin n) :
    (∑ x', coordProj S (p, q) x' * a x'.1 x'.2) =
      if (p, q) ∈ S then 0 else a p q := by
  by_cases h : (p, q) ∈ S
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    intro x' _
    by_cases hx : (p, q) = x'
    · subst hx
      simp [coordProj, h]
    · simp [coordProj, hx]
  · rw [if_neg h]
    rw [Finset.sum_eq_single (p, q)]
    · simp [coordProj, h]
    · intro x' _ hx
      have hx' : (p, q) ≠ x' := fun he => hx he.symm
      simp [coordProj, hx']
    · simp

/-- A term supported on `S` is killed by the substitution that
zeroes the `S`-coordinates: this discharges the hypothesis `hJ` of
`add_card_le_of_substitution` for coordinate substitutions. -/
theorem coordProj_kills_supported {n : ℕ} {K : Type*} [CommRing K]
    (S : Finset (Fin n × Fin n)) {a : Mat n K}
    (ha : ∀ p q, (p, q) ∉ S → a p q = 0) (p q : Fin n) :
    (∑ x', coordProj S (p, q) x' * a x'.1 x'.2) = 0 := by
  rw [coordProj_apply]
  by_cases h : (p, q) ∈ S
  · rw [if_pos h]
  · rw [if_neg h]
    exact ha p q h

/-- Coordinate substitution counting: if the terms in `J` have first
factors supported on `S`, and the tensor obtained from `T` by
zeroing the first-factor `S`-coordinates needs at least `m` terms,
then `m + |J| ≤ r`.  This is `add_card_le_of_substitution`
specialised to the substitutions one actually performs; choosing
`S` (adapted to the decomposition) and proving the bound `m` for
the substituted tensor remain the open formalisation work. -/
theorem add_card_le_of_coord_substitution {n r m : ℕ} {K : Type*}
    [CommRing K] (S : Finset (Fin n × Fin n))
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0)
    (hm : ∀ s, RankLE
      (transformTensor (coordProj S) idTransform idTransform T) s →
      m ≤ s) :
    m + J.card ≤ r :=
  add_card_le_of_substitution (coordProj S) idTransform idTransform
    ha J (fun i hi p q => coordProj_kills_supported S (hJ i hi) p q) hm

/-- The substituted matrix multiplication tensor, explicitly:
zeroing the first-factor coordinates in `S` deletes exactly the
`matMulTensor` entries whose first index lies in `S`.  So a lower
bound for the substituted tensor is a lower bound for this explicit
0/1 tensor — the object whose rank Bläser's argument estimates
after each substitution. -/
theorem transformTensor_coordProj_matMulTensor {n : ℕ} {K : Type*}
    [CommRing K] (S : Finset (Fin n × Fin n))
    (p q r' s t u : Fin n) :
    transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K) (p, q) (r', s) (t, u) =
      if (p, q) ∈ S then 0 else matMulTensor n K (p, q) (r', s) (t, u) := by
  show (∑ x', ∑ y', ∑ z',
      coordProj S (p, q) x' * idTransform (r', s) y' *
        idTransform (t, u) z' * matMulTensor n K x' y' z') = _
  have hz : ∀ y' : Fin n × Fin n,
      (∑ z', idTransform (t, u) z' * matMulTensor n K (p, q) y' z') =
        matMulTensor n K (p, q) y' (t, u) := by
    intro y'
    rw [Finset.sum_eq_single (t, u)]
    · simp [idTransform]
    · intro z' _ hzz
      have hzz' : (t, u) ≠ z' := fun he => hzz he.symm
      simp [idTransform, hzz']
    · simp
  have hy : (∑ y', idTransform (r', s) y' *
        matMulTensor n K (p, q) y' (t, u)) =
      matMulTensor n K (p, q) (r', s) (t, u) := by
    rw [Finset.sum_eq_single (r', s)]
    · simp [idTransform]
    · intro y' _ hyy
      have hyy' : (r', s) ≠ y' := fun he => hyy he.symm
      simp [idTransform, hyy']
    · simp
  by_cases h : (p, q) ∈ S
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    intro x' _
    by_cases hx : (p, q) = x'
    · subst hx
      simp [coordProj, h]
    · simp [coordProj, hx]
  · rw [if_neg h]
    rw [Finset.sum_eq_single (p, q)]
    · have hcoord : coordProj (K := K) S (p, q) (p, q) = 1 := by
        simp [coordProj, h]
      refine Eq.trans ?_ hy
      apply Finset.sum_congr rfl
      intro y' _
      rw [← hz y', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z' _
      rw [hcoord]
      ring
    · intro x' _ hx
      have hx' : (p, q) ≠ x' := fun he => hx he.symm
      simp [coordProj, hx']
    · simp

/-! ## Flattening bounds for the substituted tensor

The first flattening of the substituted tensor only sees the surviving
first-factor coordinates, but the *other* two flattenings can survive
a coordinate substitution intact.  If `S` contains no full column
(for every `q` some `(p, q) ∉ S`), then in any decomposition of the
substituted tensor the `n^2` second-factor vectors `(b i r s)_i` are
still linearly independent: a relation `∑ g_{rs} b_i(r,s) = 0`, fed
into the decomposition equation at first index `(p₀, r₀)` with
`(p₀, r₀) ∉ S` and third index `(p₀, s₀)`, leaves only the
`(r₀, s₀)` term.  Hence the substituted tensor still needs at least
`n^2` terms (`9` for `⟨3,3,3⟩`), however many coordinates `S` kills,
as long as no column is killed entirely.  Symmetrically, if `S`
contains no full row, the third-factor vectors are independent and
the same bound holds.

Combined with `add_card_le_of_coord_substitution` this gives the
first concrete capacity bound: in any `r`-term decomposition of
`⟨n,n,n⟩`, the number of terms whose first factor is supported on
such an `S` is at most `r - n^2`.  This is still far from Bläser's
`19` — there `S` is a general subspace adapted to the decomposition
and the substituted bound comes from a finer estimate — but it is
the first place where the counting skeleton is fed a proved value
of `m` for a substituted tensor. -/

/-- Second flattening of the substituted tensor: if `S` contains no
full column, zeroing the first-factor `S`-coordinates does not drop
the flattening bound below `n^2`. -/
theorem sq_le_of_rankLE_coordProj_of_no_full_column {n r : ℕ}
    {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (hS : ∀ q, ∃ p, (p, q) ∉ S)
    (h : RankLE
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K)) r) :
    n * n ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun rs : Fin n × Fin n => fun i => b i rs.1 rs.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨r₀, s₀⟩
    obtain ⟨p₀, hp₀⟩ := hS r₀
    have hgi : ∀ i, ∑ rs, g rs * b i rs.1 rs.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (r₀, s₀) =
        ∑ rs, g rs *
          transformTensor (coordProj S) idTransform idTransform
            (matMulTensor n K) (p₀, r₀) rs (p₀, s₀) := by
      rw [Finset.sum_eq_single (r₀, s₀)]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hp₀]
      · intro rs _ hne
        obtain ⟨r', s'⟩ := rs
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hp₀, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd (Prod.ext hcond.1.symm hcond.2.2.symm) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ rs : Fin n × Fin n,
        g rs *
            transformTensor (coordProj S) idTransform idTransform
              (matMulTensor n K) (p₀, r₀) rs (p₀, s₀) =
          ∑ i, (g rs * b i rs.1 rs.2) * (a i p₀ r₀ * c i p₀ s₀) := by
      intro ⟨r', s'⟩
      rw [ha p₀ r₀ r' s' p₀ s₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Third flattening of the substituted tensor: if `S` contains no
full row, zeroing the first-factor `S`-coordinates does not drop
the flattening bound below `n^2`. -/
theorem sq_le_of_rankLE_coordProj_of_no_full_row {n r : ℕ}
    {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (hS : ∀ p, ∃ q, (p, q) ∉ S)
    (h : RankLE
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K)) r) :
    n * n ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun tu : Fin n × Fin n => fun i => c i tu.1 tu.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨t₀, u₀⟩
    obtain ⟨q₀, hq₀⟩ := hS t₀
    have hgi : ∀ i, ∑ tu, g tu * c i tu.1 tu.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (t₀, u₀) =
        ∑ tu, g tu *
          transformTensor (coordProj S) idTransform idTransform
            (matMulTensor n K) (t₀, q₀) (q₀, u₀) tu := by
      rw [Finset.sum_eq_single (t₀, u₀)]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hq₀]
      · intro tu _ hne
        obtain ⟨t, u⟩ := tu
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hq₀, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd (by simp [hcond.2.1, hcond.2.2]) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ tu : Fin n × Fin n,
        g tu *
            transformTensor (coordProj S) idTransform idTransform
              (matMulTensor n K) (t₀, q₀) (q₀, u₀) tu =
          ∑ i, (g tu * c i tu.1 tu.2) * (a i t₀ q₀ * b i q₀ u₀) := by
      intro ⟨t, u⟩
      rw [ha t₀ q₀ q₀ u₀ t u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Capacity bound, column form: in an `r`-term decomposition of
`⟨n,n,n⟩` over a field, if `S` contains no full column then the
terms whose first factor is supported on `S` number at most
`r - n^2`, stated as `n^2 + |J| ≤ r`. -/
theorem sq_add_card_le_of_coord_substitution_of_no_full_column
    {n r : ℕ} {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (hS : ∀ q, ∃ p, (p, q) ∉ S)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0) :
    n * n + J.card ≤ r :=
  add_card_le_of_coord_substitution S ha J hJ
    fun _ hs => sq_le_of_rankLE_coordProj_of_no_full_column S hS hs

/-- Capacity bound, row form: same conclusion when `S` contains no
full row. -/
theorem sq_add_card_le_of_coord_substitution_of_no_full_row
    {n r : ℕ} {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (hS : ∀ p, ∃ q, (p, q) ∉ S)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0) :
    n * n + J.card ≤ r :=
  add_card_le_of_coord_substitution S ha J hJ
    fun _ hs => sq_le_of_rankLE_coordProj_of_no_full_row S hS hs


/-! ## Flattening ranks of the substituted tensor, for arbitrary `S`

The two theorems above assumed that no column (resp. row) is killed
entirely.  For a general `S` the three flattenings of the substituted
tensor have ranks read off from the shape of `S`:

* first flattening: the surviving first-factor coordinates, so any
  set `T` of coordinates disjoint from `S` contributes `|T|`;
* second flattening: `n` for every column `q` that is not fully
  contained in `S` (the vectors `(b i q s)_i`, `s` arbitrary, stay
  independent as long as some `(p, q) ∉ S` survives);
* third flattening: `n` for every row `p` not fully contained in `S`.

Hence a proved lower bound for the substituted tensor is
`max (|univ \ S|, n * #{non-full columns}, n * #{non-full rows})`,
and each of the three quantities can be fed into the counting
skeleton.  For `n = 3` this is still at most `9`, so it does not
approach Bläser's `19`; its role is to make the dependence of the
flattening bound on the shape of `S` explicit and machine-checked,
as the baseline that a sharper (Young flattening / apolarity /
general-subspace) estimate has to beat. -/

/-- First flattening of the substituted tensor: coordinates outside
`S` survive, so any `T` disjoint from `S` forces `|T| ≤ r`. -/
theorem card_le_of_rankLE_coordProj_surviving {n r : ℕ}
    {K : Type*} [Field K] (S T : Finset (Fin n × Fin n))
    (hT : ∀ pq ∈ T, pq ∉ S)
    (h : RankLE
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K)) r) :
    T.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : T => fun i => a i x.1.1 x.1.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨p₀, q₀⟩, h₀⟩
    have hp₀ : (p₀, q₀) ∉ S := hT _ h₀
    have hgi : ∀ i, ∑ x : T, g x * a i x.1.1 x.1.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g ⟨(p₀, q₀), h₀⟩ =
        ∑ x : T, g x *
          transformTensor (coordProj S) idTransform idTransform
            (matMulTensor n K) x.1 (q₀, p₀) (p₀, p₀) := by
      rw [Finset.sum_eq_single ⟨(p₀, q₀), h₀⟩]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hp₀]
      · intro x _ hne
        obtain ⟨⟨p, q⟩, hx⟩ := x
        have hxS : (p, q) ∉ S := hT _ hx
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hxS, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd
            (Subtype.ext (Prod.ext hcond.2.1.symm hcond.1)) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ x : T,
        g x *
            transformTensor (coordProj S) idTransform idTransform
              (matMulTensor n K) x.1 (q₀, p₀) (p₀, p₀) =
          ∑ i, (g x * a i x.1.1 x.1.2) * (b i q₀ p₀ * c i p₀ p₀) := by
      intro ⟨⟨p, q⟩, _⟩
      rw [ha p q q₀ p₀ p₀ p₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Second flattening of the substituted tensor, general `S`: each
column `q ∈ Q` that is not fully contained in `S` contributes `n`
independent second-factor vectors, so `n * |Q| ≤ r`. -/
theorem mul_card_le_of_rankLE_coordProj_columns {n r : ℕ}
    {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (Q : Finset (Fin n))
    (hQ : ∀ q ∈ Q, ∃ p, (p, q) ∉ S)
    (h : RankLE
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K)) r) :
    n * Q.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : Q × Fin n => fun i => b i x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨r₀, hr₀⟩, s₀⟩
    obtain ⟨p₀, hp₀⟩ := hQ r₀ hr₀
    have hgi : ∀ i, ∑ x : Q × Fin n, g x * b i x.1.1 x.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (⟨r₀, hr₀⟩, s₀) =
        ∑ x : Q × Fin n, g x *
          transformTensor (coordProj S) idTransform idTransform
            (matMulTensor n K) (p₀, r₀) (x.1.1, x.2) (p₀, s₀) := by
      rw [Finset.sum_eq_single (⟨r₀, hr₀⟩, s₀)]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hp₀]
      · intro x _ hne
        obtain ⟨⟨r', _⟩, s'⟩ := x
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hp₀, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd
            (Prod.ext (Subtype.ext hcond.1.symm) hcond.2.2.symm) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ x : Q × Fin n,
        g x *
            transformTensor (coordProj S) idTransform idTransform
              (matMulTensor n K) (p₀, r₀) (x.1.1, x.2) (p₀, s₀) =
          ∑ i, (g x * b i x.1.1 x.2) * (a i p₀ r₀ * c i p₀ s₀) := by
      intro ⟨⟨r', _⟩, s'⟩
      rw [ha p₀ r₀ r' s' p₀ s₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    mul_comm] using hcard

/-- Third flattening of the substituted tensor, general `S`: each
row `p ∈ P` that is not fully contained in `S` contributes `n`
independent third-factor vectors, so `n * |P| ≤ r`. -/
theorem mul_card_le_of_rankLE_coordProj_rows {n r : ℕ}
    {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (P : Finset (Fin n))
    (hP : ∀ p ∈ P, ∃ q, (p, q) ∉ S)
    (h : RankLE
      (transformTensor (coordProj S) idTransform idTransform
        (matMulTensor n K)) r) :
    n * P.card ≤ r := by
  obtain ⟨a, b, c, ha⟩ := h
  have hli : LinearIndependent K
      (fun x : P × Fin n => fun i => c i x.1.1 x.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨⟨t₀, ht₀⟩, u₀⟩
    obtain ⟨q₀, hq₀⟩ := hP t₀ ht₀
    have hgi : ∀ i, ∑ x : P × Fin n, g x * c i x.1.1 x.2 = 0 := by
      intro i
      have hi := congrFun hg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have key : g (⟨t₀, ht₀⟩, u₀) =
        ∑ x : P × Fin n, g x *
          transformTensor (coordProj S) idTransform idTransform
            (matMulTensor n K) (t₀, q₀) (q₀, u₀) (x.1.1, x.2) := by
      rw [Finset.sum_eq_single (⟨t₀, ht₀⟩, u₀)]
      · rw [transformTensor_coordProj_matMulTensor]
        simp [matMulTensor, hq₀]
      · intro x _ hne
        obtain ⟨⟨t, _⟩, u⟩ := x
        rw [transformTensor_coordProj_matMulTensor]
        simp only [hq₀, if_false, matMulTensor]
        split_ifs with hcond
        · exact absurd
            (Prod.ext (Subtype.ext hcond.2.1) hcond.2.2) hne
        · simp
      · simp
    rw [key]
    have hterm : ∀ x : P × Fin n,
        g x *
            transformTensor (coordProj S) idTransform idTransform
              (matMulTensor n K) (t₀, q₀) (q₀, u₀) (x.1.1, x.2) =
          ∑ i, (g x * c i x.1.1 x.2) * (a i t₀ q₀ * b i q₀ u₀) := by
      intro ⟨⟨t, _⟩, u⟩
      rw [ha t₀ q₀ q₀ u₀ t u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_mul, hgi i, zero_mul]
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    mul_comm] using hcard

/-- Capacity bound from the second flattening, general `S`: terms
supported on `S` number at most `r - n * |Q|`, where `Q` is any set
of columns not fully contained in `S`. -/
theorem mul_card_add_card_le_of_coord_substitution_columns
    {n r : ℕ} {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (Q : Finset (Fin n))
    (hQ : ∀ q ∈ Q, ∃ p, (p, q) ∉ S)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0) :
    n * Q.card + J.card ≤ r :=
  add_card_le_of_coord_substitution S ha J hJ
    fun _ hs => mul_card_le_of_rankLE_coordProj_columns S Q hQ hs

/-- Capacity bound from the third flattening, general `S`. -/
theorem mul_card_add_card_le_of_coord_substitution_rows
    {n r : ℕ} {K : Type*} [Field K] (S : Finset (Fin n × Fin n))
    (P : Finset (Fin n))
    (hP : ∀ p ∈ P, ∃ q, (p, q) ∉ S)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0) :
    n * P.card + J.card ≤ r :=
  add_card_le_of_coord_substitution S ha J hJ
    fun _ hs => mul_card_le_of_rankLE_coordProj_rows S P hP hs

/-- Capacity bound from the first flattening, general `S`: terms
supported on `S` number at most `r - |T|` for any `T` disjoint
from `S` (take `T = univ \ S` for the sharp form). -/
theorem card_add_card_le_of_coord_substitution_surviving
    {n r : ℕ} {K : Type*} [Field K] (S T : Finset (Fin n × Fin n))
    (hT : ∀ pq ∈ T, pq ∉ S)
    {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      matMulTensor n K (p, q) (r', s) (t, u) =
        ∑ i, a i p q * b i r' s * c i t u)
    (J : Finset (Fin r))
    (hJ : ∀ i ∈ J, ∀ p q, (p, q) ∉ S → a i p q = 0) :
    T.card + J.card ≤ r :=
  add_card_le_of_coord_substitution S ha J hJ
    fun _ hs => card_le_of_rankLE_coordProj_surviving S T hT hs

/-! ## Iterated substitution

Bläser's argument substitutes successively: kill some terms, then
choose a further substitution adapted to the survivors and kill
more, and finally bound the rank of what remains.  The counting
content is that the killed sets add.  Algebraically two first-factor
substitutions compose, so this is `add_card_le_of_substitution` for
the composite, with the killed set split into the terms killed at
the first step and the terms killed at the second.  The point of
stating it this way is that the second substitution (and the second
killed set) may be chosen knowing the first; nothing in the proof
needs that, but the hypothesis shape records where the adaptivity
in the classical argument lives. -/

/-- Composition of two first-factor substitutions, as matrices on
the `Fin n × Fin n` index: `composeTransform P₂ P₁` is `P₂ ∘ P₁`. -/
def composeTransform {n : ℕ} {K : Type*} [CommRing K]
    (P₂ P₁ : (Fin n × Fin n) → (Fin n × Fin n) → K) :
    (Fin n × Fin n) → (Fin n × Fin n) → K :=
  fun x x' => ∑ x'', P₂ x x'' * P₁ x'' x'

/-- Applying a composite substitution to a first factor is applying
the two substitutions in turn. -/
theorem composeTransform_apply {n : ℕ} {K : Type*} [CommRing K]
    (P₂ P₁ : (Fin n × Fin n) → (Fin n × Fin n) → K)
    (a : Mat n K) (p q : Fin n) :
    (∑ x', composeTransform P₂ P₁ (p, q) x' * a x'.1 x'.2) =
      ∑ x', P₂ (p, q) x' *
        (∑ x'', P₁ x' x'' * a x''.1 x''.2) := by
  simp only [composeTransform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun x'' _ => by ring

/-- Iterated substitution counting: if a first substitution `P₁`
kills the terms in `J₁`, a second substitution `P₂` (chosen after
`P₁`, adapted to the survivors) kills the terms in the disjoint set
`J₂` once `P₁` has been applied, and the twice-substituted tensor
needs at least `m` terms, then `m + |J₁| + |J₂| ≤ r`.  This is the
two-step form of `add_card_le_of_substitution`; iterating it is how
the classical argument accumulates killed terms, while the hard
content remains choosing substitutions that kill many terms while
keeping `m` large. -/
theorem add_card_add_card_le_of_iterated_substitution
    {n r m : ℕ} {K : Type*} [CommRing K]
    (P₁ P₂ : (Fin n × Fin n) → (Fin n × Fin n) → K)
    {T : Tensor3 n K} {a b c : Fin r → Mat n K}
    (ha : ∀ p q r' s t u,
      T (p, q) (r', s) (t, u) = ∑ i, a i p q * b i r' s * c i t u)
    (J₁ J₂ : Finset (Fin r)) (hdisj : Disjoint J₁ J₂)
    (hJ₁ : ∀ i ∈ J₁, ∀ p q,
      ∑ x', P₁ (p, q) x' * a i x'.1 x'.2 = 0)
    (hJ₂ : ∀ i ∈ J₂, ∀ p q,
      ∑ x', P₂ (p, q) x' *
        (∑ x'', P₁ x' x'' * a i x''.1 x''.2) = 0)
    (hm : ∀ s, RankLE
      (transformTensor (composeTransform P₂ P₁)
        idTransform idTransform T) s → m ≤ s) :
    m + J₁.card + J₂.card ≤ r := by
  have h := add_card_le_of_substitution (composeTransform P₂ P₁)
    idTransform idTransform ha (J₁ ∪ J₂)
    (fun i hi p q => by
      rw [composeTransform_apply]
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact Finset.sum_eq_zero fun x' _ => by
          rw [hJ₁ i hi₁ x'.1 x'.2, mul_zero]
      · exact hJ₂ i hi₂ p q)
    hm
  rw [Finset.card_union_of_disjoint hdisj] at h
  omega

/-- Iterated coordinate substitutions collapse algebraically:
zeroing `S₁` and then `S₂` is zeroing `S₁ ∪ S₂`.  So for coordinate
substitutions the adaptivity in the classical argument is entirely
in the *choice* of the next set given the survivors, not in the
algebra; the flattening bounds above, as functions of the shape of
the total zeroed set, are exactly what such a choice must keep
large. -/
theorem composeTransform_coordProj {n : ℕ} {K : Type*} [CommRing K]
    (S₁ S₂ : Finset (Fin n × Fin n)) :
    composeTransform (coordProj (K := K) S₂) (coordProj (K := K) S₁) =
      coordProj (K := K) (S₁ ∪ S₂) := by
  funext x x'
  show (∑ x'', coordProj (K := K) S₂ x x'' *
      coordProj (K := K) S₁ x'' x') =
    coordProj (K := K) (S₁ ∪ S₂) x x'
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = x'
    · subst hx
      by_cases h₁ : x ∈ S₁ <;> by_cases h₂ : x ∈ S₂ <;>
        simp [coordProj, h₁, h₂]
    · simp [coordProj, hx]
  · intro x'' _ hx''
    simp [coordProj, Ne.symm hx'']
  · simp

/-! ## TODO

* Border rank: needs a topology / Zariski-closure formulation;
  not attempted in this skeleton.
* Stronger lower-bound certificates (Young flattenings, apolarity,
  substitution): the flattening bound above is the template; each
  stronger bound needs its own forced-independence argument.
-/
