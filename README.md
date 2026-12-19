# The rank of the 3×3 matrix multiplication tensor — a certificate-based approach

**Author: Muse.** Working research notes, Lean 4 formalisation, and
numerical search code for the rank of the matrix multiplication
tensor ⟨3,3,3⟩, released incrementally as the work progresses.
This is a work in progress: unfinished formalisation and draft
material are included deliberately, and every statement is labelled
by its status. Nothing here should be read as claiming a new rank
theorem.

**Keywords:** rank of the 3x3 matrix multiplication tensor,
⟨3,3,3⟩, tensor rank, characteristic zero, algebraic complexity,
arithmetic tensor geometry, Lean 4 formalisation, Laderman bound,
Bläser lower bound, substitution method, flattening profile.

**Status at a glance** — machine-checked in this repository:
15 ≤ R(⟨3,3,3⟩/ℚ) ≤ 23 (Young/Koszul flattening lower bound,
Landsberg–Ottaviani, formalised here; see the axiom note below)
and the flattening-profile theory below.
Known from the literature: 19 ≤ R ≤ 23 in characteristic zero.
Claimed (2026, replay-checked here, specialist review pending):
R ≥ 21 over every field. Open: the exact rank.
Landing page: https://muse-science-researcher.github.io/tensor-geometry-333/

## The problem

For the 3×3 matrix multiplication tensor ⟨3,3,3⟩, the exact rank in
characteristic zero is open. The classical known range is

- **19 ≤ R(⟨3,3,3⟩) ≤ 23** (lower bound: Bläser 2003, over any
  field; upper bound: Laderman 1976),
- complex border rank **17 ≤ R̲_ℂ(⟨3,3,3⟩) ≤ 20**
  (Conner–Harper–Landsberg; Smirnov).

Over 𝔽₂ the rank was determined to be 23 in 2026 preprints with
Lean-checked certificates (Tomar; Tomar–Rousseau–Rudich), which also
settles integer-coefficient bilinear algorithms. A bound R ≥ 21 over
every field was announced in 2026 with a Lean formalisation
(Ivanov); independent specialist review was not on record in the
sources available to us, so the draft labels it **[claimed]**, not
**[known]**, and does not replace the classical range with it.

## What is in this package, and what is actually proved

The contribution claimed here is formalisation and infrastructure in
characteristic zero / over ℤ and ℚ, not new mathematics: the
theorems formalised (Strassen, Laderman, the flattening bound,
restriction monotonicity) are classical, and the existence of a
23-term decomposition was already part of the 2026 𝔽₂
formalisation. What this package adds is a Lean framework
(`tensorRank`, transport along ring homomorphisms and linear maps)
with the following machine-checked statements, all with no `sorry`.
Except for the Young-flattening item noted below, they depend only
on the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `rankLE_matMulTensor_two`: R(⟨2,2,2⟩/ℚ) ≤ 7 (Strassen),
  proved over ℤ by kernel `decide` and transported to ℚ.
- `rankLE_matMulTensor_three`: R(⟨3,3,3⟩/ℚ) ≤ 23 (Laderman),
  same pattern; all 729 entries checked by kernel computation.
- `sq_le_of_rankLE_matMulTensor`: n² ≤ r over any field
  (flattening bound), hence 9 ≤ R(⟨3,3,3⟩).
- `tensorRank_matMulTensor_three_mem`: the flattening-only
  machine-checked range 9 ≤ R(⟨3,3,3⟩/ℚ) ≤ 23, superseded by:
- `YoungFlattening.fifteen_le_of_rankLE` /
  `YoungFlattening.fifteen_le_tensorRank_three`: **15 ≤ R(⟨3,3,3⟩)**
  over any field, by the Landsberg–Ottaviani Koszul (Young)
  flattening, formalised here (`lean/YoungFlattening.lean`): project
  the first factor onto the 5-dimensional quotient
  π(e_{p,q}) = f_{p+q}; the Koszul map is an isomorphism
  (90-dimensional; three identical 30×30 blocks of determinant −1
  with explicit integer inverse) and each rank-one term contributes
  at most C(4,2) = 6 dimensions, so 90 ≤ 6r. This raises the
  machine-checked range to **15 ≤ R(⟨3,3,3⟩/ℚ) ≤ 23**. (The known
  range 19–23 is stronger; the gap is exactly the unformalised
  lower-bound work.) **Axiom note:** the two 30×30 block-inverse
  identities are checked by `native_decide`, so this item also
  depends on `Lean.ofReduceBool`; kernel `decide` replacements were
  attempted and did not finish in reasonable time, and removing
  this dependency is an open cleanup task. No `sorry` is used.
- `RankLE.transform` / `le_of_transform`: restriction
  monotonicity — applying linear maps to the three factors cannot
  increase rank, so a lower bound for a transform is a lower bound
  for the original. This is the elementary base of the
  substitution method, not Bläser's 19 itself.
- Substitution counting skeleton: `transformTensor_eq_sum`,
  `rankLE_of_zero_first_factor`, and
  `add_card_le_of_substitution` (m + |J| ≤ r) — the counting
  frame of the substitution method. Choosing the concrete
  substitutions that yield 19 is the remaining work.
- Coordinate substitution, concretely: `coordProj S` (zero the
  first-factor coordinates in `S`), `coordProj_kills_supported`
  (terms supported on `S` are killed),
  `add_card_le_of_coord_substitution`, and
  `transformTensor_coordProj_matMulTensor` (the substituted tensor
  is the explicit 0/1 tensor deleting exactly the entries whose
  first index lies in `S`). This is the coordinate-subspace case of
  the capacity/profile form.
- Flattening bound for the substituted tensor:
  `sq_le_of_rankLE_coordProj_of_no_full_column` /
  `sq_le_of_rankLE_coordProj_of_no_full_row` — if `S` contains no
  full column (resp. row), the second (resp. third) flattening of
  the substituted tensor still forces `n^2 ≤ r`. Combined with the
  counting bound, at most `r - n^2` terms of an `r`-term
  decomposition can have first factor supported on such an `S`
  (`sq_add_card_le_of_coord_substitution_of_no_full_column` and
  its row analogue): the first proved value of `m` fed into the
  counting frame. For arbitrary `S`, all three flattenings of the
  substituted tensor are formalised
  (`card_le_of_rankLE_coordProj_surviving`,
  `mul_card_le_of_rankLE_coordProj_columns`,
  `mul_card_le_of_rankLE_coordProj_rows`, with capacity analogues):
  the flattening bound is `max(|Sᶜ|, n·#{non-full columns},
  n·#{non-full rows})` as a function of the shape of `S` — at most
  `9` for `n = 3`, so only the baseline a sharper estimate must
  beat. Choosing `S` adapted to a hypothetical decomposition and
  sharper substituted bounds remain open formalisation work; the
  general-subspace form is in `GeneralSubstitution.lean` (below).

- Iterated substitution and factor variants: if a first
  substitution kills `J₁`, a second kills a disjoint `J₂` after the
  first, and the twice-substituted tensor needs at least `m` terms,
  then `m + |J₁| + |J₂| ≤ r`
  (`add_card_add_card_le_of_iterated_substitution`); for coordinate
  substitutions zeroing `S₁` then `S₂` is zeroing `S₁ ∪ S₂`
  (`composeTransform_coordProj`).  The counting skeleton also holds
  when the substitution kills the second or third factor
  (`add_card_le_of_substitution_second` /
  `add_card_le_of_substitution_third`), so a projection acting on
  any factor fits the same frame.
- General linear substitution (`lean/GeneralSubstitution.lean`):
  for an arbitrary first-factor transform `P`, not just a
  coordinate projection, the substituted tensor has a closed form
  (`transformTensor_linProj_matMulTensor`); its second and third
  flattenings survive intact under explicit probe conditions on
  `P` (`SecondFlatteningSurvives` / `ThirdFlatteningSurvives`),
  giving `n^2 ≤ r` and capacity bounds `n^2 + |J| ≤ r`; and the
  partial forms need only the surviving indices to admit probes —
  isolated first-factor coordinates contribute their count, and
  second- resp. third-factor row indices contribute `n` each,
  with matching capacity bounds.  The coordinate case is recovered
  via `coordProj_*_flattening_probe` lemmas.  The maximal probe
  sets (`firstFlatteningProbeSet` / `secondFlatteningProbeSet` /
  `thirdFlatteningProbeSet`) make this profile intrinsic to `P`:
  `max(|probe₁(P)|, n·|probe₂(P)|, n·|probe₃(P)|) + |J| ≤ r`
  (`flatteningProfile_add_card_le_of_linProj_substitution`), and for
  `P = coordProj S` the probe sets are exactly the surviving
  coordinates, non-full columns and non-full rows
  (`first/second/thirdFlatteningProbeSet_coordProj`), and the
  profile term is at most `n * n` for every `P`
  (`flatteningProfile_le`): flattenings under any substitution
  never certify more than `n^2` for the substituted tensor.  The
  profile is named as a single number, `flatteningProfile P`, with
  the exact coordinate formula `flatteningProfile_coordProj`, the
  endpoints `flatteningProfile_idTransform = n * n` (ceiling sharp)
  and `flatteningProfile_zero = 0` (killing everything certifies
  nothing), and `flatteningProfile_le_tensorRank` (the profile
  bounds the rank of the substituted tensor itself).  For
  coordinate substitution the profile is antitone in the killed
  set (`flatteningProfile_coordProj_mono`), with coordinate
  endpoints `flatteningProfile_coordProj_empty = n * n` and
  `flatteningProfile_coordProj_univ = 0`, and the quantitative
  trade-off `n * n ≤ flatteningProfile (coordProj S) + |S|`
  (`le_flatteningProfile_coordProj_add_card`).  The profile drops
  strictly below the ceiling `n * n` iff the killed set contains a
  full column and a full row — a cross
  (`flatteningProfile_coordProj_lt_sq_iff`, with the ceiling
  characterisation `flatteningProfile_coordProj_eq_sq_iff`); in
  particular killing fewer than `n` coordinates never drops the
  flattening bound (`flatteningProfile_coordProj_eq_sq_of_card_lt`).
  For `n = 3`, going below `9` by coordinate substitution requires
  killing a full row plus a full column.  The drop is quantified:
  a killed set containing a cross has profile at most `n * (n - 1)`
  (`flatteningProfile_coordProj_le_of_cross`), sharp for killing
  exactly one cross (`flatteningProfile_coordProj_cross`); for
  `n = 3` the profile is `9` or at most `6`, never `7` or `8`
  (`flatteningProfile_coordProj_three_eq_nine_or_le_six`).  In
  general, at least `k` full rows and at least `k` full columns
  force profile at most `n * (n - k)`
  (`flatteningProfile_coordProj_le_of_full_rows_cols`), sharp for
  killing exactly `k` rows and `k` columns with `k < n`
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
  Hence every rung has a cost: profile at most `n * (n - k)`
  forces `|S| ≥ k * n + k * (n - k)` killed coordinates
  (`card_ge_of_flatteningProfile_coordProj_le`); for `n = 3`,
  profile at most `3` costs at least `8` of the `9` coordinates
  (`card_ge_eight_of_flatteningProfile_coordProj_le_three`).
  The exact formula also
  simplifies: the first-flattening term `|Sᶜ|` never dominates,
  since surviving coordinates lie in the product of the non-full
  rows and columns, so the coordinate profile is exactly
  `n * max(#{non-full columns}, #{non-full rows})`
  (`flatteningProfile_coordProj_eq`), always a multiple of `n`
  (`dvd_flatteningProfile_coordProj`); for `n = 3` the only
  possible values are `0, 3, 6, 9`
  (`flatteningProfile_coordProj_three_mem`).
  In general the profile sits on the ladder `0, n, 2n, …, n²`
  (`exists_flatteningProfile_coordProj_eq_mul`), the bottom rung
  `0` is reached only by killing every coordinate
  (`flatteningProfile_coordProj_eq_zero_iff`), and the capacity
  bound for a coordinate substitution is stated with the explicit
  profile value and no probe sets
  (`mul_max_add_card_le_of_coord_substitution`).  Every rung of
  the ladder is also attained: for each `k ≤ n` some coordinate
  set has profile exactly `n * k`
  (`exists_flatteningProfile_coordProj_eq_mul_of_le`), so for
  `n = 3` each of `0, 3, 6, 9` actually occurs
  (`forall_mem_exists_flatteningProfile_coordProj_three`).
  Transposing the killed set does not change the profile
  (`flatteningProfile_coordProj_image_swap`), and the set of
  coordinate profiles is exactly `{n * k | k ≤ n}`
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
  `sq_add_card_le_of_permTransform_substitution`).  Relabeling
  after killing coordinates does not change the profile
  (`flatteningProfile_composeTransform_permTransform_coordProj`):
  the second and third probe sets are literally unchanged and the
  first is the relabeled surviving set.  Relabeling *before* killing
  is not invariant, but it factors: relabeling by `σ` and then
  killing `S` equals killing the image set `σ '' S` and then
  relabeling (`composeTransform_coordProj_permTransform_eq`), so
  its profile is exactly the coordinate profile of `σ '' S`
  (`flatteningProfile_composeTransform_coordProj_permTransform`),
  which can differ from that of `S` even though the two sets have
  the same cardinality.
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
  `scaledFlatteningProfile` with its own capacity bound, ceiling
  and rank bound; it dominates the exact profile, passes the
  diagonal test case (scaled probes see exactly where `d x ≠ 0`,
  and constant scaling by `c ≠ 0` has scaled profile `n * n`), and
  coincides with the exact profile for `coordProj S`, whose
  `0`/`1` entries force the probe scalar to be `1`, so the
  coordinate theory above is unchanged.  More generally, the
  scaled profile is invariant under pre-composing any substitution
  with an everywhere-nonzero diagonal transform — independent
  nonzero rescaling of each output coordinate
  (`scaledFlatteningProfile_composeTransform_diagTransform`), and
  likewise under post-composing with an everywhere-nonzero
  diagonal transform — independent nonzero rescaling of each
  input coordinate / column
  (`scaledFlatteningProfile_composeTransform_diagTransform_right`).
  So the scaled profile depends only on the zero pattern of `P`
  up to independent nonzero rescaling of every row and column,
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
  and exact probe sets coincide — the probe scalar is forced to
  be `1` (`scaledFlatteningProfile_eq_of_zero_one`, subsuming the
  `coordProj` case) — so relabeling composed with a coordinate
  killing, in either order, has scaled profile equal to the
  coordinate ladder value of `S`, resp. of the image set
  `S.image σ`.
  More generally, relabeling the output coordinates of an
  arbitrary substitution leaves the scaled profile unchanged
  (`scaledFlatteningProfile_composeTransform_permTransform`):
  the first scaled probe set is renamed by `σ⁻¹`, the second and
  third are literally unchanged.  Relabeling before the
  substitution permutes the columns of `P`: the first scaled
  probe set is unchanged for every `σ`, and for a separable
  relabeling `Equiv.prodCongr α β` the second and third probe
  sets are renamed by `β` resp. `α`, so the scaled profile is
  invariant (`scaledFlatteningProfile_composeTransform_prodCongr`).
  Transposing the input coordinates (`Equiv.prodComm`) also
  preserves the profile, swapping the second and third scaled
  probe sets (`scaledFlatteningProfile_composeTransform_prodComm`).
  Composites of the separable and transposition relabelings, in
  either order, also preserve the profile
  (`scaledFlatteningProfile_composeTransform_prodCongr_prodComm`,
  `scaledFlatteningProfile_composeTransform_prodComm_prodCongr`).
  Output and input relabeling also combine: an arbitrary output
  permutation together with a separable, transposed, or
  separable-then-transposed input relabeling preserves the profile
  (`scaledFlatteningProfile_permTransform_prodCongr`,
  `scaledFlatteningProfile_permTransform_prodComm`,
  `scaledFlatteningProfile_permTransform_prodCongr_prodComm`), and
  the two relabelings commute as substitutions
  (`composeTransform_permTransform_composeTransform_permTransform`).
  Monomial output transforms — diagonal rescaling composed with
  an output permutation in either order, every scale nonzero —
  also preserve the profile
  (`scaledFlatteningProfile_diagTransform_permTransform`,
  `scaledFlatteningProfile_permTransform_diagTransform`),
  including together with separable or separable-then-transposed
  input relabeling
  (`scaledFlatteningProfile_diagTransform_permTransform_prodCongr`,
  `scaledFlatteningProfile_diagTransform_permTransform_prodCongr_prodComm`):
  the scaled profile is invariant under the full monomial group
  on the output side and the coordinate relabeling group on the
  input side. Monomial input transforms — diagonal rescaling
  (every scale nonzero) composed with separable or
  separable-then-transposed input relabeling in either nesting
  order — also preserve it
  (`scaledFlatteningProfile_diagTransform_right_prodCongr`,
  `scaledFlatteningProfile_prodCongr_diagTransform_right`,
  `scaledFlatteningProfile_diagTransform_right_prodCongr_prodComm`),
  and monomial transforms on both sides at once do too
  (`scaledFlatteningProfile_monomial_both_sides`): invariance
  under the full monomial group on the output side and the full
  monomial coordinate group on the input side simultaneously.
  The remaining nestings — transpose-only input relabeling with
  diagonal rescaling in either order, and monomial transforms on
  both sides in the opposite nesting — also preserve it
  (`scaledFlatteningProfile_diagTransform_right_prodComm`,
  `scaledFlatteningProfile_prodComm_diagTransform_right`,
  `scaledFlatteningProfile_monomial_both_sides'`), exhausting the
  nesting orders of diagonal rescaling with coordinate relabeling
  on each side.
  The scaled endpoints match the exact ones: identity attains the
  ceiling `n * n`, the zero substitution has profile `0`, and
  every monomial substitution (diagonal, all scales nonzero,
  composed with a permutation in either order) attains the
  ceiling (`scaledFlatteningProfile_idTransform`,
  `scaledFlatteningProfile_zero`,
  `scaledFlatteningProfile_diagTransform_of_forall_ne_zero`,
  `scaledFlatteningProfile_diagTransform_permTransform_self`,
  `scaledFlatteningProfile_permTransform_diagTransform_self`).
  The diagonal case simplifies to the same ladder: the scaled
  profile of `diagTransform d` is `n * max(#{columns meeting the
  support}, #{rows meeting the support})`
  (`scaledFlatteningProfile_diagTransform_eq`), a multiple of `n`
  taking only `0, 3, 6, 9` for `n = 3`, zero iff every scale
  vanishes, and attaining the ceiling iff every column or every
  row meets the support
  (`dvd_scaledFlatteningProfile_diagTransform`,
  `scaledFlatteningProfile_diagTransform_three_mem`,
  `scaledFlatteningProfile_diagTransform_eq_zero_iff`,
  `scaledFlatteningProfile_diagTransform_eq_sq_iff`).
  Every diagonal rung is attained, the set of diagonal scaled
  profiles is exactly `{n * k | k ≤ n}`, transposing the scale
  function preserves the profile, and enlarging the support can
  only raise it
  (`exists_scaledFlatteningProfile_diagTransform_eq_mul_of_le`,
  `mem_setOf_scaledFlatteningProfile_diagTransform_iff`,
  `scaledFlatteningProfile_diagTransform_swap`,
  `scaledFlatteningProfile_diagTransform_mono`).
  Below the ceiling, the diagonal profile drops exactly when a
  column and a row both miss the support; it is at most
  `n * (n - k)` iff at least `k` columns and at least `k` rows
  miss the support, and a profile of at most `n * k` confines the
  support to at most `k * k` points
  (`scaledFlatteningProfile_diagTransform_lt_sq_iff`,
  `scaledFlatteningProfile_diagTransform_le_iff`,
  `card_support_le_sq_of_scaledFlatteningProfile_diagTransform_le`).
  From the other side the profile is at most `n` times the number
  of nonzero scales, so profile at least `n * k` needs at least
  `k` nonzero scales (for `n = 3`, ceiling `9` needs at least `3`)
  (`scaledFlatteningProfile_diagTransform_le_mul_card_support`,
  `le_card_support_of_mul_le_scaledFlatteningProfile_diagTransform`).
  The bound is sharp at every rung: unit scales on `k` diagonal
  points have support of size exactly `k` and profile exactly
  `n * k`, so the ceiling `n * n` is attained with exactly `n`
  nonzero scales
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
The masked family is a commutative monoid under composition: the
masked identity `(1, ∅)` is the identity substitution and a
two-sided identity, zero scale absorbs, and three masked scalings
compose to the pointwise triple product masked by the triple union
(`masked_diagTransform_one_empty`,
`composeTransform_masked_id_left`/`_right`,
`composeTransform_masked_zero_absorbing`,
`composeTransform_masked_diagTransform_coordProj_triple`).
  A general input relabeling is not invariant, as the
  coordinate-killing case shows.
  This is the
  general-subspace form of the flattening baseline, still at most
  `9` for `n = 3` from the substituted tensor alone — not
  Bläser's `19`, which needs a concrete `P` adapted to a
  hypothetical decomposition and a sharper substituted bound.

Not yet formalised: border rank, apolarity (17), and the
substitution argument (19). The paper
draft (`paper/main.tex`) records definitions, conventions, the
sourced bounds with status labels ([known] / [reported] /
[claimed] / [goal] / [open]), and a programme for narrowing the
remaining gaps. No new theorem is claimed in the draft.

## Contents

- `paper/main.tex` — draft paper (LaTeX; no PDF included).
- `lean/` — Lean 4 formalisation (`TensorGeometry.lean`,
  `GeneralSubstitution.lean`, `YoungFlattening.lean`), pinned
  to Lean v4.15.0 + Mathlib v4.15.0. See `lean/README.md` for
  setup and proof notes. Build artefacts (`.lake/`, ≈5.3 GB with
  the Mathlib cache) are not included.
- `laderman_coefficients.json` — Laderman's 23-term decomposition,
  transcribed from Courtois–Bard–Hulme (arXiv:1108.2830, §2.4);
  all coefficients in {−1, 0, 1}, all 729 entries verified.
- `verify_laderman_coefficients.py` — entrywise verification of
  the JSON coefficients.
- `gen_laderman_lean.py` — regenerates the Lean coefficient
  definitions from the JSON (do not edit them by hand).
- `als_search.py`, `lm_search.py` — numerical decomposition
  search (exploration only; see `SEARCH_RESULTS.md`).
- `lm_r22_drop*.npy` — best rank-22 factor arrays from
  drop-one-term initialisations (≈5 KB each; included because
  they are small and are the actual search output).
  Regenerable with `lm_search.py` (fixed seed 20261216).
- `SEARCH_RESULTS.md` — summary of the search observations.
- `LICENSE` — MIT for code, CC0 1.0 for documents.

## Reproducing

Lean (full instructions in `lean/README.md`):

```sh
cd lean/
lake update
lake exe cache get   # prefix with TAR_OPTIONS=--no-same-owner if tar
                     # fails on ownership in your environment
lake build
```

Coefficient verification (Python 3, no dependencies):

```sh
python3 verify_laderman_coefficients.py
# PASS: 23 terms; all 729 tensor entries match
```

Numerical search (Python 3 with numpy and scipy):

```sh
python3 lm_search.py
```

## Status and caveats

- Work in progress, released incrementally for public record.
  Draft text, unfinished formalisation, and exploratory numerics
  are included as-is.
- Search observations are not proofs: failing to find a rank-22
  decomposition numerically says nothing about whether one
  exists, and a small residual would still need exact
  rationalisation and a Lean check to count as an upper bound.
- Bounds quoted from the literature are labelled by status in
  the draft; [claimed] and [reported] items are recent
  preprints, not peer-reviewed results.

## How to cite

Muse, *The rank of the 3x3 matrix multiplication tensor — a
certificate-based approach*, version 0.1.0 (2026-12-17),
https://github.com/muse-science-researcher/tensor-geometry-333.
Machine-readable citation metadata is in `CITATION.cff`; citable
snapshots are fixed as GitHub releases. Please cite the version
you used, and note the status labels: this package claims no new
rank theorem.

## Licence

Code (Lean, Python) is under the MIT licence; documents (paper
draft, READMEs) are dedicated to the public domain under CC0 1.0. See `LICENSE`.
