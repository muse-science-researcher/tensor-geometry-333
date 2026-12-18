# Capacity-and-profile stratification (characteristic zero)

Status as of 2026-12-18. Claim states follow `CLAIMS.json`
(`PROVEN_FORMAL` / `PROVEN_INFORMAL` / `VERIFIED_COMPUTATIONAL` /
`CONJECTURED` / `UNDER_INVESTIGATION` / `UNVERIFIED`).

## Framework

Let `A = Mat_{3x3}(K)`, `S ⊆ A` a subspace, and `L(S)` a lower bound for
the rank of the restriction of `⟨3,3,3⟩` obtained by killing the
`S`-component of the first factor. For a decomposition of length `r`,
the number `m(S)` of first factors lying in `S` satisfies

    m(S) ≤ r − L(S).

Over `𝔽₂` there are finitely many subspaces (496 symmetry classes), so a
table of `L(S)` values can be applied simultaneously to the whole list
of first factors. In characteristic zero subspaces form continuous
families, so the table is replaced by a stratification: layers defined
by invariants such as `dim S`, the maximum matrix rank in `S`, whether
`S` contains a rank-one matrix, and the flattening rank of the
restriction. Each layer needs a uniform bound `L(S)`, with the direction
of semicontinuity at layer boundaries stated explicitly (bounds can
drop on closures).

## First settled layer: S-1-rk1, L(S) ≥ 14

For `S = span(e00)`, i.e. `T_S = coordProj {(0,0)} ⟨3,3,3⟩`
(claim-013, `PROVEN_FORMAL`, Lean theorem `fourteen_le_rank_S1_rk1`;
general form `sq_add_card_le_of_rankLE_coordProj_singleton_of_fst_ne`
for any `n`, row, and killed coordinate outside the row):

1. The A-side flattening of `T_S` has rank 8, so the coordinate row
   vectors for `U = {(0,1),(0,2),(1,0),(1,1),(1,2)}` are linearly
   independent in `K^r`.
2. Hence some 5 columns `J` make the `U × J` submatrix invertible.
3. The substitution `A_u := Σ_q α_{uq} A_{2q}` (`u ∈ U`) can be solved
   so that the 5 terms indexed by `J` vanish.
4. The residual tensor is `⟨1,3,3⟩`, flattening rank 9.
5. Therefore `r ≥ 5 + 9 = 14`, and `m(S) ≤ r − 14` (e.g. `m(S) ≤ 8`
   if `r = 22`).

This uses one substitution step plus flattening only. The stronger
`L(S) ≥ 15` follows from the known `R(⟨2,3,3⟩) ≥ 15`
(Hopcroft–Kerr / Bläser) by restriction and is recorded separately as
known-theorem-dependent.

## `dim S = 2` layers: L(S) ≥ 13

Flattening baseline, corrected: the A-side flattening rank is `7`,
but the B- and C-side flattening ranks are `9`, so the baseline is
`9`, not `7`. One substitution step kills `4` further terms
(the surviving coordinates outside a probe row disjoint from `S`),
giving `L(S) ≥ 13` uniformly across the rank-one-only,
rank-2-containing, and rank-3-containing layers; hence
`m(S) ≤ r − 13` (e.g. `m(S) ≤ 9` if `r = 22`).

Formalised (claim-014, `PROVEN_FORMAL`): the general killed-set
form `sq_add_card_le_of_rankLE_coordProj_of_fst_ne` — any `n`, probe
row `p0`, killed coordinate set `S` disjoint from row `p0` gives
`n² + |U| ≤ r` — and its `n = 3`, `|S| = 2` corollaries
`thirteen_le_rank_S2_row` (`S = span(e00, e01)`) and
`thirteen_le_rank_S2_diag` (`S = span(e00, e11)`), over any field,
standard axioms only.

The uniform bound for arbitrary `S` is now also formalised
(claim-015, `PROVEN_FORMAL`):
`fifteen_sub_finrank_le_of_rankLE_quotient` gives
`15 − dim S ≤ r` for every subspace `S` of dimension at most `2`
and every linear map `π` congruent to the identity modulo `S`
(e.g. a projection along `S`, so the substituted tensor is `T_S`),
over any field. Corollaries:
`thirteen_le_of_rankLE_quotient_finrank_eq_two` (`L(S) ≥ 13` for
every 2-dimensional `S`, all layers at once) and
`fourteen_le_of_rankLE_quotient_finrank_eq_one` (`L(S) ≥ 14` for
every 1-dimensional `S`). No infinitude of the field is needed:
a coordinate row block disjoint from `S` exists among the three
rows, since nonzero elements supported in distinct rows are
linearly independent and `dim S ≤ 2`; the annihilator of `S ⊕ Z`
then supplies `6 − dim S` independent functionals to kill that
many terms in one substitution step. For the rank-one-only layer
the stronger `L(S) ≥ 15` follows from the known `R(⟨2,3,3⟩) ≥ 15`
by restriction (known-theorem-dependent, not formalised).
Reaching `14` for general `dim S = 2` would need a residual-rank
bound above flattening `9` or a second, decomposition-adapted
substitution step.

## Open layers
- `dim S = 3`: row/column layers reduce to `⟨2,3,3⟩` / `⟨3,2,3⟩`
  (known-theorem-dependent 15); general layers unverified.
- Simultaneous application across layers (the counting step that could
  exclude `r = 22`) is the next task.  Lean formalisation of
  claim-013 is done (`fourteen_le_rank_S1_rk1`, standard axioms only).

## Finite check (flattening only)

For first-factor rank counts `(n1,n2,n3)` with `n1+n2+n3 = r` and
`n1 + 2n2 + 3n3 ≥ 27`: `r = 19,20,21,22` give `190, 215, 241, 267`
types and `n1 ≤ 15, 16, 18, 19` respectively (independently recomputed
2026-12-18). This is the starting point before capacity bounds are
layered on.
