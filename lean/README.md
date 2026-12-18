# TensorGeometry (Lean)

Lean 4 formalisation skeleton for the matrix multiplication tensor
rank problem: entrywise 3-tensors, `RankLE T r` (rank at most `r`,
as existence of a decomposition), `matMulTensor n K` (in particular
`tensor333 K = ⟨3,3,3⟩`), Strassen's rank-7 decomposition of
`⟨2,2,2⟩` over `ℚ`, and Laderman's rank-23 decomposition of
`⟨3,3,3⟩` over `ℚ`, and the flattening lower bound
`sq_le_of_rankLE_matMulTensor` (`n^2 ≤ r` over any field, hence
`9 ≤ R` for `⟨3,3,3⟩`), and rank itself: `tensorRank T` (least `r`
with `RankLE T r`), monotonicity `RankLE.mono`, attainment
`rankLE_tensorRank`, `rankLE_iff_tensorRank_le`, and the
machine-checked range `tensorRank_matMulTensor_three_mem`
(`9 ≤ R(⟨3,3,3⟩/ℚ) ≤ 23`, flattening only; raised to `15 ≤ R ≤ 23`
by `YoungFlattening.lean`, see below), and restriction monotonicity:
`transformTensor` (a linear map on each factor), `RankLE.transform`
(transforming cannot increase the number of terms), and
`le_of_transform` (a lower bound for a transform is a lower bound
for the original), and the substitution counting skeleton:
`transformTensor_eq_sum` (the transformed decomposition, explicitly),
`rankLE_of_zero_first_factor` (terms with vanishing first factor can
be deleted), and `add_card_le_of_substitution` (if a substitution
kills the terms in `J` and the substituted tensor needs at least `m`
terms, then `m + |J| ≤ r`) — the elementary base of the substitution
method, not Bläser's `19` itself.
Coordinate substitution is now concrete as well: `coordProj S`
(zero the first-factor coordinates in `S`), `coordProj_apply`,
`coordProj_kills_supported` (a term supported on `S` is killed),
`add_card_le_of_coord_substitution` (the counting bound for
coordinate substitutions), and
`transformTensor_coordProj_matMulTensor` (the substituted matrix
multiplication tensor is the explicit 0/1 tensor with exactly the
entries whose first index lies in `S` deleted).  This is the
coordinate-subspace special case of the capacity/profile form of
the method.  The substituted tensor now has a proved flattening
bound as well: if `S` contains no full column (resp. no full row),
the second (resp. third) flattening still gives `n^2 ≤ r`
(`sq_le_of_rankLE_coordProj_of_no_full_column` /
`sq_le_of_rankLE_coordProj_of_no_full_row`), and combined with the
counting bound at most `r - n^2` terms of an `r`-term decomposition
can have first factor supported on such an `S`
(`sq_add_card_le_of_coord_substitution_of_no_full_column` and its
row analogue).  For arbitrary `S` all three flattenings of the
substituted tensor are formalised as well
(`card_le_of_rankLE_coordProj_surviving`,
`mul_card_le_of_rankLE_coordProj_columns`,
`mul_card_le_of_rankLE_coordProj_rows`, with capacity analogues):
the flattening bound is `max(|Sᶜ|, n·#{non-full columns},
n·#{non-full rows})` as a function of the shape of `S`, at most `9`
for `n = 3`.  Iterated substitution is formalised as well:
`composeTransform` (composition of first-factor substitutions),
`composeTransform_apply`, and
`add_card_add_card_le_of_iterated_substitution` (if a first
substitution kills `J₁`, a second kills a disjoint `J₂` after the
first, and the twice-substituted tensor needs at least `m` terms,
then `m + |J₁| + |J₂| ≤ r`); for coordinate substitutions
`composeTransform_coordProj` shows zeroing `S₁` then `S₂` is
algebraically zeroing `S₁ ∪ S₂`, so the adaptivity is in choosing
the next set from the survivors.  The counting skeleton also has
second- and third-factor forms (`rankLE_of_zero_second_factor` /
`rankLE_of_zero_third_factor` and
`add_card_le_of_substitution_second` /
`add_card_le_of_substitution_third`): a substitution killing the
second, resp. third, factor of every term in `J` gives the same
`m + |J| ≤ r` conclusion, so a projection acting on any factor
(in particular the output factor, as in commutator-type arguments)
fits the same frame.  Choosing `S` adapted to a hypothetical
decomposition and sharper substituted bounds remain unformalised;
the general-subspace form is formalised next.

General linear substitution is formalised in
`GeneralSubstitution.lean`: for an arbitrary first-factor transform
`P` (not just `coordProj S`), the substituted tensor has the closed
form `transformTensor_linProj_matMulTensor`; the second and third
flattenings survive intact under the probe conditions
`SecondFlatteningSurvives` / `ThirdFlatteningSurvives`, giving
`n^2 ≤ r` and capacity bounds `n^2 + |J| ≤ r`; and the partial
forms need only the surviving indices to admit probes — a set `T`
of isolated first-factor coordinates forces `|T| ≤ r`, sets `Q` of
second- resp. third-factor row indices force `n * |Q| ≤ r`, again
with capacity bounds.  The `coordProj_*_flattening_probe` lemmas
recover the coordinate-case bounds above as special cases.  The
maximal probe sets (`firstFlatteningProbeSet` /
`secondFlatteningProbeSet` / `thirdFlatteningProbeSet`) make the
profile intrinsic to `P`, packaged as
`flatteningProfile_add_card_le_of_linProj_substitution`:
`max(|probe₁(P)|, n·|probe₂(P)|, n·|probe₃(P)|) + |J| ≤ r`; for
`P = coordProj S` the probe sets are exactly the surviving
coordinates, non-full columns and non-full rows
(`first/second/thirdFlatteningProbeSet_coordProj`), and the profile
term is at most `n * n` for every `P` (`flatteningProfile_le`):
flattenings under any substitution never certify more than `n^2`
for the substituted tensor.  The profile is also named as a single
number, `flatteningProfile P`, with the capacity bound
(`flatteningProfile_add_card_le`) and ceiling
(`flatteningProfile_le_sq`) restated about it, the exact coordinate
formula `flatteningProfile_coordProj`
(`max(|Sᶜ|, n·#{non-full columns}, n·#{non-full rows})`), the two
endpoints `flatteningProfile_idTransform = n * n` (the ceiling is
sharp; no substitution recovers the plain flattening bound) and
`flatteningProfile_zero = 0` (killing everything certifies
nothing), and `flatteningProfile_le_tensorRank` (the profile
bounds the rank of the substituted tensor itself).  For coordinate
substitution the profile is also antitone in the killed set
(`flatteningProfile_coordProj_mono`: killing more coordinates
shrinks every probe set, so the certified flattening bound never
goes up), with coordinate endpoints
`flatteningProfile_coordProj_empty = n * n` and
`flatteningProfile_coordProj_univ = 0`, and the quantitative
trade-off `n * n ≤ flatteningProfile (coordProj S) + |S|`
(`le_flatteningProfile_coordProj_add_card`).  The profile drops
strictly below the ceiling `n * n` iff the killed set contains a
full column and a full row — a cross
(`flatteningProfile_coordProj_lt_sq_iff`, ceiling form
`flatteningProfile_coordProj_eq_sq_iff`); killing fewer than `n`
coordinates never drops it
(`flatteningProfile_coordProj_eq_sq_of_card_lt`).  The drop is
quantified: a killed set containing a cross has profile at most
`n * (n - 1)` (`flatteningProfile_coordProj_le_of_cross`), and this
is sharp — killing exactly one cross attains `n * (n - 1)`
(`flatteningProfile_coordProj_cross`).  For `n = 3` a coordinate
substitution therefore has profile `9` or at most `6`, never `7` or
`8` (`flatteningProfile_coordProj_cross_three`, gap form
`flatteningProfile_coordProj_three_eq_nine_or_le_six`).  This
generalises: containing at least `k` full rows and at least `k`
full columns forces profile at most `n * (n - k)`
(`flatteningProfile_coordProj_le_of_full_rows_cols`), sharp for
killing exactly `k` rows and `k` columns, `k < n`
(`flatteningProfile_coordProj_rows_cols`).  Dropping below the
ceiling also has a coordinate cost: profile `< n * n` forces
`|S| ≥ 2 * n - 1` killed coordinates
(`card_ge_of_flatteningProfile_coordProj_lt_sq`); for `n = 3`,
going below `9` costs at least `5`
(`card_ge_five_of_flatteningProfile_coordProj_lt_nine`).  The converse
also holds: profile at most `n * (n - k)` iff the killed set
contains at least `k` full rows and at least `k` full columns
(`flatteningProfile_coordProj_le_iff_exists_full_rows_cols`), so
full rows/columns are the only way to force the profile down.
Hence every rung has a cost: profile at most `n * (n - k)` forces
`|S| ≥ k * n + k * (n - k)` killed coordinates
(`card_ge_of_flatteningProfile_coordProj_le`); for `n = 3`,
profile at most `3` costs at least `8` of the `9` coordinates
(`card_ge_eight_of_flatteningProfile_coordProj_le_three`).  The exact formula also
simplifies: `|Sᶜ|` never dominates (surviving coordinates lie
in the product of the non-full rows and columns), so the
coordinate profile is exactly
`n * max(#{non-full columns}, #{non-full rows})`
(`flatteningProfile_coordProj_eq`), always a multiple of `n`
(`dvd_flatteningProfile_coordProj`); for `n = 3` only
`0, 3, 6, 9` occur (`flatteningProfile_coordProj_three_mem`).
In general the profile sits on the ladder `0, n, 2n, …, n²`
(`exists_flatteningProfile_coordProj_eq_mul`), the bottom rung `0`
is reached only by killing every coordinate
(`flatteningProfile_coordProj_eq_zero_iff`), and the capacity bound
for a coordinate substitution is stated with the explicit profile
value and no probe sets
(`mul_max_add_card_le_of_coord_substitution`).  Every rung of the
ladder is also attained: for each `k ≤ n` some coordinate set has
profile exactly `n * k`
(`exists_flatteningProfile_coordProj_eq_mul_of_le`), so for
`n = 3` each of `0, 3, 6, 9` actually occurs
(`forall_mem_exists_flatteningProfile_coordProj_three`).
Transposing the killed set does not change the profile
(`flatteningProfile_coordProj_image_swap`: the simplified formula is
symmetric in rows and columns), and the set of coordinate profiles
is exactly `{n * k | k ≤ n}`
(`mem_setOf_flatteningProfile_coordProj_iff`).
Permutation (relabeling) substitutions `permTransform σ` attain
the ceiling: all three probe sets are full
(`first/second/thirdFlatteningProbeSet_permTransform`) — for the
second and third flattenings this uses surjectivity of `σ` to
choose the probe, since a general permutation of
`Fin n × Fin n` preserves neither rows nor columns — so
`flatteningProfile_permTransform = n * n` over any commutative
ring, with survival and capacity bounds
(`second/thirdFlatteningSurvives_permTransform`,
`sq_add_card_le_of_permTransform_substitution`) and composition
`composeTransform_permTransform`.  Relabeling after killing
coordinates does not change the profile
(`flatteningProfile_composeTransform_permTransform_coordProj`):
the second and third probe sets are literally unchanged and the
first is the relabeled surviving set, so the simplified ladder
value `n * max(#{non-full columns}, #{non-full rows})` is
unchanged (`flatteningProfile_composeTransform_permTransform_coordProj_eq`).
  Relabeling *before* killing is not invariant, but it factors:
  `composeTransform (coordProj S) (permTransform σ)` equals
  `composeTransform (permTransform σ) (coordProj (S.image σ))`
  (`composeTransform_coordProj_permTransform_eq`), so its profile is
  exactly the coordinate profile of the image set `σ '' S`
  (`flatteningProfile_composeTransform_coordProj_permTransform`,
  simplified form `..._eq`), which can differ from that of `S` even
  though `|σ '' S| = |S|` (`card_image_permTransform`).
Diagonal (scaling) substitutions `diagTransform d` scale each
coordinate by `d x` (`coordProj S` and the identity are the
`0`/`1`-valued cases; composition is pointwise multiplication of
scales).  Their probe sets are exact
(`first/second/thirdFlatteningProbeSet_diagTransform`,
`flatteningProfile_diagTransform`): a coordinate admits a probe
iff its scale is *exactly* `1`, not merely nonzero.  In particular
constant scaling by any `c ≠ 1` has profile `0`
(`flatteningProfile_diagTransform_const_of_ne_one`), although for
`c ≠ 0` the substituted tensor is a nonzero scalar multiple of the
original.  The profile as defined is therefore not
scale-invariant — the capacity bound stays valid but is far from
sharp for scaled substitutions.  The repair is formalised:
scaled probes, allowed to read off any nonzero scalar, give
`scaledFlatteningProfile` with its own capacity bound
(`scaledFlatteningProfile_add_card_le`), ceiling
(`scaledFlatteningProfile_le_sq`) and rank bound
(`scaledFlatteningProfile_le_tensorRank`); it dominates the exact
profile (`flatteningProfile_le_scaledFlatteningProfile`), passes
the diagonal test case — scaled probes see exactly where
`d x ≠ 0`, and constant scaling by `c ≠ 0` has scaled profile
`n * n` (`scaledFlatteningProfile_diagTransform_const_of_ne_zero`)
— and coincides with the exact profile for `coordProj S`
(`scaledFlatteningProfile_coordProj`), whose `0`/`1` entries force
the probe scalar to be `1`, so the coordinate theory above is
unchanged.  More generally the scaled profile is invariant under
pre-composing any substitution with an everywhere-nonzero diagonal
transform — independent nonzero rescaling of each output
coordinate (`scaledFlatteningProfile_composeTransform_diagTransform`,
with the three probe-set equalities behind it, and constant
rescaling as `scaledFlatteningProfile_composeTransform_diagTransform_const`).
The mirror invariance holds for input coordinates: post-composing
with an everywhere-nonzero diagonal transform — independent
nonzero rescaling of each column — also leaves all three scaled
probe sets and the scaled profile unchanged
(`scaledFlatteningProfile_composeTransform_diagTransform_right`).
So the scaled profile depends only on the zero pattern of `P` up
to independent nonzero rescaling of every row and every column,
simultaneously if desired
(`scaledFlatteningProfile_composeTransform_diagTransform_both`).
In particular a monomial substitution — a permutation composed
with an everywhere-nonzero diagonal transform on either side —
attains the scaled ceiling `n * n`
(`scaledFlatteningProfile_permTransform`,
`scaledFlatteningProfile_composeTransform_diagTransform_permTransform`,
`scaledFlatteningProfile_composeTransform_permTransform_diagTransform`),
although its exact profile can collapse to `0` under a constant
factor `c ≠ 1`.
Conversely, on a zero-one substitution the scaled
and exact probe sets coincide — the probe scalar is forced to be
`1` (`first/second/thirdScaledFlatteningProbeSet_eq_of_zero_one`,
`scaledFlatteningProfile_eq_of_zero_one`, subsuming the `coordProj`
case) — so relabeling composed with a coordinate killing, in
either order, has scaled profile equal to the coordinate ladder
value of `S`, resp. of the image set `S.image σ`
(`scaledFlatteningProfile_composeTransform_permTransform_coordProj`,
`scaledFlatteningProfile_composeTransform_coordProj_permTransform`).
Finally, relabeling the *output* coordinates of an arbitrary
substitution leaves the scaled profile unchanged
(`scaledFlatteningProfile_composeTransform_permTransform`): the
first scaled probe set is renamed by `σ⁻¹` and the second and
third are literally the same sets.  Relabeling before the
substitution permutes the columns of `P`
(`composeTransform_permTransform_right_apply`): the first scaled
probe set is unchanged for every `σ`
(`firstScaledFlatteningProbeSet_composeTransform_permTransform_right`),
and for a separable relabeling `Equiv.prodCongr α β` the second
and third probe sets are renamed by `β` resp. `α`, so the scaled
profile is invariant
(`scaledFlatteningProfile_composeTransform_prodCongr`).  Transposing
the input coordinates (`Equiv.prodComm`) is a non-separable
relabeling that also preserves the profile: it swaps the second and
third scaled probe sets
(`secondScaledFlatteningProbeSet_composeTransform_prodComm`,
`thirdScaledFlatteningProbeSet_composeTransform_prodComm`,
`scaledFlatteningProfile_composeTransform_prodComm`).  Composites
of the two, in either order — every input relabeling that preserves
or swaps the two coordinates — also preserve the profile
(`scaledFlatteningProfile_composeTransform_prodCongr_prodComm`,
`scaledFlatteningProfile_composeTransform_prodComm_prodCongr`, via
associativity `composeTransform_assoc`).  Output and input
relabeling combine as well: an arbitrary output permutation with a
separable, transposed, or separable-then-transposed input
relabeling preserves the profile
(`scaledFlatteningProfile_permTransform_prodCongr`,
`scaledFlatteningProfile_permTransform_prodComm`,
`scaledFlatteningProfile_permTransform_prodCongr_prodComm`), and the
two relabelings commute
(`composeTransform_permTransform_composeTransform_permTransform`).
Monomial output transforms — diagonal rescaling composed with an
output permutation in either order, every scale nonzero — also
preserve the profile
(`scaledFlatteningProfile_diagTransform_permTransform`,
`scaledFlatteningProfile_permTransform_diagTransform`), including
together with separable or separable-then-transposed input
relabeling
(`scaledFlatteningProfile_diagTransform_permTransform_prodCongr`,
`scaledFlatteningProfile_diagTransform_permTransform_prodCongr_prodComm`):
the scaled profile is invariant under the full monomial group on
the output side and the coordinate relabeling group on the input
side. Monomial input transforms — diagonal rescaling (every scale
nonzero) composed with separable or separable-then-transposed
input relabeling in either nesting order — also preserve it
(`scaledFlatteningProfile_diagTransform_right_prodCongr`,
`scaledFlatteningProfile_prodCongr_diagTransform_right`,
`scaledFlatteningProfile_diagTransform_right_prodCongr_prodComm`),
and monomial transforms on both sides at once do too
(`scaledFlatteningProfile_monomial_both_sides`): invariance under
the full monomial group on the output side and the full monomial
coordinate group on the input side simultaneously.
The remaining nestings — transpose-only input relabeling with
diagonal rescaling in either order, and monomial transforms on
both sides in the opposite nesting — also preserve it
(`scaledFlatteningProfile_diagTransform_right_prodComm`,
`scaledFlatteningProfile_prodComm_diagTransform_right`,
`scaledFlatteningProfile_monomial_both_sides'`), exhausting the
nesting orders of diagonal rescaling with coordinate relabeling
on each side.
The scaled endpoints match the exact ones: the identity attains
the ceiling `n * n` (`scaledFlatteningProfile_idTransform`), the
zero substitution has profile `0`
(`scaledFlatteningProfile_zero`), and every monomial substitution
— diagonal with all scales nonzero composed with a permutation
in either order — attains the ceiling
(`scaledFlatteningProfile_diagTransform_of_forall_ne_zero`,
`scaledFlatteningProfile_diagTransform_permTransform_self`,
`scaledFlatteningProfile_permTransform_diagTransform_self`).
A general
input relabeling is not invariant, as the coordinate-killing case
shows.
This
is still the flattening baseline (at most `9` for `n = 3` from the
substituted tensor alone), not Bläser's `19`: choosing a concrete
non-coordinate `P` adapted to a hypothetical decomposition and a
sharper substituted bound remain open.

`YoungFlattening.lean` formalises the Landsberg–Ottaviani Koszul
(Young) flattening bound `15 ≤ R(⟨3,3,3⟩)` over any field
(`YoungFlattening.fifteen_le_of_rankLE`,
`YoungFlattening.fifteen_le_tensorRank_three`): project the first
factor onto the 5-dimensional quotient `π(e_{p,q}) = f_{p+q}`; the
Koszul map is an isomorphism (90-dimensional, three identical
`30×30` blocks of determinant `-1` with explicit integer inverse)
and each rank-one term contributes at most `C(4,2) = 6` dimensions,
so `90 ≤ 6r`. The two block-inverse identities are checked by
`native_decide`, so these theorems additionally depend on
`Lean.ofReduceBool` (kernel `decide` replacements were attempted
2026-12-18 and did not finish in reasonable time; removing this
dependency is an open cleanup task).

**Status: builds successfully, no `sorry`.** Verified 2026-12-16; `GeneralSubstitution.lean` verified 2026-12-17; `YoungFlattening.lean` verified 2026-12-18 (with the `Lean.ofReduceBool` note above).
`#print axioms` on `rankLE_matMulTensor_two`,
`rankLE_matMulTensor_three_int`, `rankLE_matMulTensor_three`,
`sq_le_of_rankLE_matMulTensor`,
`nine_le_of_rankLE_matMulTensor_three`,
`tensorRank_matMulTensor_three_mem`, `RankLE.transform` and
`le_of_transform`, `rankLE_of_zero_first_factor` and
`add_card_le_of_substitution` report only the standard axioms `propext`, `Classical.choice`,
`Quot.sound` (no `Lean.ofReduceBool`, i.e. no `native_decide`).

## Versions (pinned)

- Lean: `leanprover/lean4:v4.15.0` (`lean-toolchain`)
- Mathlib: `v4.15.0` tag, pinned in `lakefile.lean`;
  exact revisions are recorded in `lake-manifest.json`.

Mathlib is kept as a dependency (not stripped to Lean core): the file
uses matrix notation (`!![...]`, `![...]`), `ℚ`, `Finset.sum`, and
future work (border rank, flattenings, apolarity) will need Mathlib
anyway. The cost is a large `.lake` directory (≈5.3 GB with the
prebuilt Mathlib cache unpacked); do not commit `.lake`.

## Setup from scratch

```sh
# 1. Install elan (Lean toolchain manager) into ~/.elan
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"

# 2. Install the pinned toolchain
elan toolchain install leanprover/lean4:v4.15.0

# 3. Fetch dependencies and the prebuilt Mathlib cache, then build
cd lean/
lake update
lake exe cache get
lake build
```

Measured on this machine (2026-12-16): elan install ≈6 s, toolchain
install ≈2 min, `lake update` (cloning Mathlib and dependencies)
≈9 min, `lake exe cache get` ≈3.5 min, first `lake build` after the
cache ≈2 min (mostly loading Mathlib), incremental rebuild of
`TensorGeometry.lean` ≈11 s.

### Gotcha on this machine: tar ownership

`lake exe cache get` (and the post-update hook of `lake update`)
failed here with

```
tar: leantar: Cannot change ownership to uid 1001, gid 127: Operation not permitted
```

because the tarball records a foreign uid/gid and this environment
cannot chown. Workaround: prefix the command with
`TAR_OPTIONS=--no-same-owner`:

```sh
TAR_OPTIONS=--no-same-owner lake exe cache get
```

## Proof notes

- The Strassen coefficients are unchanged from the externally checked
  version; they are now stated over `ℤ` instead of `ℚ`
  (`strassenA/B/C : Fin 7 → Mat 2 ℤ`). The headline statement is
  unchanged: `rankLE_matMulTensor_two : RankLE (matMulTensor 2 ℚ) 7`.
- Why: the entrywise check over `ℚ` could not be closed directly.
  `fin_cases` + `simp`/`norm_num` over the 64 entries timed out in
  `simp` (heartbeat limit), and `decide` gets stuck because rational
  arithmetic does not reduce in the kernel. Over `ℤ`, `decide`
  checks all 64 entries by kernel computation
  (`rankLE_matMulTensor_two_int`), and the result is transported to
  `ℚ` along `Int.castRingHom ℚ` via the general lemmas
  `RankLE.map` (rank bounds transport along ring homs) and
  `matMulTensor_map` (the tensor's entries are `0`/`1`, so it maps to
  itself). No mathematical claim was weakened; the `ℤ` statement is
  in fact the stronger, integral form.
- `import Mathlib` imports all of Mathlib. That is convenient at this
  skeleton stage but makes each rebuild load the full library
  (~11 s here). Trimming to specific imports is possible later.

- Laderman's decomposition follows the same `ℤ`-then-transport
  pattern: `rankLE_matMulTensor_three_int : RankLE (matMulTensor 3 ℤ) 23`
  is checked entrywise (all 729 entries) by kernel `decide` — no
  `native_decide` was needed; the whole rebuild took ≈38 s on this
  machine (2026-12-16) — and `rankLE_matMulTensor_three` transports
  it to `ℚ`. The coefficients `ladermanA/B/C` are generated
  mechanically by `../gen_laderman_lean.py` from
  `../laderman_coefficients.json` (transcribed from
  Courtois–Bard–Hulme, arXiv:1108.2830, §2.4; all 729 entries
  verified by `../verify_laderman_coefficients.py` before
  generation). Do not edit them by hand; regenerate instead. The
  convention matches `matMulTensor`: `∑_α U_α[p][q] V_α[r][s] W_α[t][u]`
  is `1` iff `q = r`, `t = p`, `u = s` (third factor `e_{ik}`, not
  `e_{ki}`).

The diagonal case also simplifies to the coordinate ladder: the
scaled profile of `diagTransform d` is
`n * max(#{columns meeting the support}, #{rows meeting the support})`
(`scaledFlatteningProfile_diagTransform_eq`), since the support-size
term is dominated. Hence it is a multiple of `n`, takes only
`0, 3, 6, 9` for `n = 3`, is `0` iff every scale vanishes, and
attains the ceiling `n * n` iff every column or every row meets the
support — strictly weaker than every scale being nonzero
(`dvd_scaledFlatteningProfile_diagTransform`,
`scaledFlatteningProfile_diagTransform_three_mem`,
`scaledFlatteningProfile_diagTransform_eq_zero_iff`,
`scaledFlatteningProfile_diagTransform_eq_sq_iff`).

Every diagonal rung is attained and the set of diagonal scaled
profiles is exactly `{n * k | k ≤ n}`; transposing the scale
function preserves the profile, and enlarging the support can only
raise it
(`exists_scaledFlatteningProfile_diagTransform_eq_mul_of_le`,
`mem_setOf_scaledFlatteningProfile_diagTransform_iff`,
`scaledFlatteningProfile_diagTransform_swap`,
`scaledFlatteningProfile_diagTransform_mono`).

Below the ceiling, the diagonal profile drops exactly when a
column and a row both miss the support
(`scaledFlatteningProfile_diagTransform_lt_sq_iff`); it is at most
`n * (n - k)` iff at least `k` columns and at least `k` rows miss
the support (`scaledFlatteningProfile_diagTransform_le_iff`), and a
profile of at most `n * k` confines the support to at most `k * k`
points (`card_support_le_sq_of_scaledFlatteningProfile_diagTransform_le`).
This mirrors the coordinate cross condition: there the killed set
had to contain a cross, here the surviving support has to avoid
one.

From the other side, the profile is at most `n` times the number of
nonzero scales — the columns (rows) meeting the support are second
(first) coordinates of support points — so a profile of at least
`n * k` needs at least `k` nonzero scales; for `n = 3` the ceiling
`9` needs at least `3`, one full row or column of support being the
cheapest way up
(`card_columns_meeting_support_le`, `card_rows_meeting_support_le`,
`scaledFlatteningProfile_diagTransform_le_mul_card_support`,
`le_card_support_of_mul_le_scaledFlatteningProfile_diagTransform`).
The bound is sharp at every rung: unit scales on `k` diagonal points
have support of size exactly `k` and profile exactly `n * k`, so the
ceiling `n * n` is attained with exactly `n` nonzero scales
(`exists_diagTransform_card_support_eq_and_profile_eq_mul`,
`exists_diagTransform_profile_eq_sq_and_card_support_eq`).

The bottom of the ladder is pinned by support size alone: exactly one
nonzero scale gives profile exactly `n`, at most `k` nonzero scales
give profile at most `n * k`, and any single nonzero scale already
forces profile at least `n` — there is no diagonal profile strictly
between `0` and `n` (`n = 3`: no `1` or `2`, mirroring the gap with
no `7` or `8` at the ceiling)
(`scaledFlatteningProfile_diagTransform_eq_of_card_support_eq_one`,
`scaledFlatteningProfile_diagTransform_le_of_card_support_le`,
`le_scaledFlatteningProfile_diagTransform_of_exists_ne_zero`).

The diagonal profile depends only on the support: scale functions
vanishing at exactly the same points have the same profile, the 0/1
indicator of the support attains it, and constant rescaling by a
nonzero scalar changes nothing. Composing two diagonal substitutions
can only lower the profile, to at most the minimum of the factors';
over a ring without zero divisors it equals the profile of the
indicator of the common support. The scale values themselves are
invisible to the flattening profile
(`scaledFlatteningProfile_diagTransform_eq_of_support_eq`,
`scaledFlatteningProfile_diagTransform_indicator`,
`scaledFlatteningProfile_diagTransform_const_mul`,
`scaledFlatteningProfile_composeTransform_diagTransform_le_min`,
`scaledFlatteningProfile_composeTransform_diagTransform_eq_indicator_inter`).

Scaling composed with coordinate killing is masked scaling: since
coordinate killing is the diagonal substitution with the indicator
scale, `diagTransform d` and `coordProj S` commute, either composite
is the diagonal substitution with scale `d` outside `S` and `0` on
`S`, its scaled profile is `n` times the larger of the numbers of
columns and rows meeting the support of `d` outside `S`, and it is at
most the minimum of the two factors' profiles. No ordering of
"rescale, then kill" versus "kill, then rescale" beats the ladder
(`composeTransform_diagTransform_coordProj`,
`composeTransform_coordProj_diagTransform`,
`composeTransform_diagTransform_coordProj_comm`,
`scaledFlatteningProfile_composeTransform_diagTransform_coordProj`,
`scaledFlatteningProfile_composeTransform_diagTransform_coordProj_le_min`). The masked profile is antitone in `S`, is `0` iff the support
of `d` is contained in `S`, takes only `0, 3, 6, 9` for `n = 3`,
and attains the ceiling `n * n` iff every column or every row
contains a nonzero scale outside `S`
(`scaledFlatteningProfile_composeTransform_diagTransform_coordProj_antitone`,
`..._eq_zero_iff`, `..._three_mem`, `..._eq_sq_iff`). It is below the ceiling iff some column and some row are
both entirely killed or zero; at most `n * (n - k)` iff at least
`k` columns and `k` rows contain no surviving nonzero scale; a
masked profile of at most `n * k` confines the surviving support
to at most `k * k` points; and the masked profile is at most `n`
times the number of surviving nonzero scales
(`..._lt_sq_iff`, `..._le_iff`,
`card_surviving_support_le_sq_of_..._le`,
`..._le_mul_card_surviving_support`).
 The masked family is closed under transposing
both the scale and the killed set, enlarging the support can only
raise the masked profile, masking twice is masking by the union of
the killed sets, and its exact value set is the same ladder
`{n * k | k <= n}`, already attained with no killing
(`..._swap`, `..._mono`,
`composeTransform_composeTransform_diagTransform_coordProj_coordProj`,
`mem_setOf_scaledFlatteningProfile_composeTransform_diagTransform_coordProj_iff`).
Two masked scalings with different scales and killed sets also
compose inside the family: scales multiply pointwise, killed sets
union, the two orders agree, the composite profile is at most the
minimum of the two masked profiles, and over a domain it equals
the indicator profile of the common surviving support
(`composeTransform_masked_diagTransform_coordProj`,
`composeTransform_masked_diagTransform_coordProj_comm`,
`scaledFlatteningProfile_composeTransform_masked_le_min`,
`scaledFlatteningProfile_composeTransform_masked_eq_indicator`).
The masked family is in fact a commutative monoid under composition:
the masked identity `(1, ∅)` is the identity substitution and acts
as a two-sided identity, zero scale absorbs, and three masked
scalings compose to the pointwise triple product masked by the
triple union (`masked_diagTransform_one_empty`,
`composeTransform_masked_id_left`,
`composeTransform_masked_id_right`,
`composeTransform_masked_zero_absorbing`,
`composeTransform_masked_diagTransform_coordProj_triple`).

## Not yet formalised

- Border rank and stronger lower-bound certificates (apolarity,
  substitution; the Young/Koszul flattening bound `15` is now
  formalised in `YoungFlattening.lean`). The ordinary flattening
  bound is formalised: in any decomposition the `n^2` first-factor
  vectors `(a i p q)_i` are linearly independent in `K^r`, so
  `n^2 ≤ r` over any field.
- The matching lower bound for `⟨3,3,3⟩` in characteristic zero is
  open mathematics (known range `19 ≤ R ≤ 23`); formalised here are
  the upper bound `23` and the Young-flattening lower bound `15`.
