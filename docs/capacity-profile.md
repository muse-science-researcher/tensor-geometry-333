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

## Open layers

- `dim S = 2`: rank-one-only, rank-2-containing, and rank-3-containing
  layers; flattening baseline 7–9, candidate values unverified.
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
