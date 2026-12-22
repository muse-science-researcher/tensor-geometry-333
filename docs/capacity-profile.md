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

## `dim S = 3` layers: uniform `L(S) ≥ 10`, `12` on the open locus

Dimension `3` is where the disjoint-probe-row argument stops being
uniform: a 3-dimensional `S` can meet every coordinate row block
`Z_p` (matrices supported in row `p`), e.g. the diagonal subspace.
Write `d_p = dim (S ∩ Z_p)`.  The subspaces `S ∩ Z_p` have disjoint
supports, hence are independent, so `d_0 + d_1 + d_2 ≤ 3` and some
row has `d_p ≤ 1` (same for column blocks, by transpose symmetry).

Partial-probe bound (one substitution step): with probe row `p`,
annihilator functionals `μ` for `S + Z_p` number
`9 − dim(S + Z_p) = 3 + d_p`, and probe functionals `lam` vanishing
on `S` and reading the probe row exist in `3 − d_p` independent
directions, giving residual second flattening `3(3 − d_p)`.
Killing `3 + d_p` terms therefore yields

    L(S) ≥ (3 + d_p) + 3(3 − d_p) = 12 − 2 d_p   for every row p,

hence `L(S) ≥ 10` uniformly for `dim S = 3`
(`PROVEN_INFORMAL`; the partial-probe quotient form is not yet
formalised), and `L(S) ≥ 12` whenever some row block is disjoint
from `S`.  The disjointness locus `{S : ∃p, S ∩ Z_p = 0}` is open
in the Grassmannian, so the certified bound (`12` on that open
locus, `10` everywhere) is lower semicontinuous, matching the
direction in which flattening ranks can drop on closures.  The true
rank `R(T_S)` itself has no such semicontinuity in general
(border-rank phenomena), and can exceed the certified bound inside
the open locus (row type below).

Representatives (`r = 22` column: `m(S) ≤ 22 − L(S)`):

| layer | example `S` | certified `L(S)` | status | `m(S) ≤` |
|---|---|---|---|---|
| row | `span(e00,e01,e02)` | `12` formalised; true value `15` (`T_S = ⟨2,3,3⟩`, exact rank known) | formal / known-theorem-dependent | `10` / `7` |
| column | `span(e00,e10,e20)` | `15` (`T_S = ⟨3,2,3⟩`) | known-theorem-dependent | `7` |
| diagonal | diagonal matrices | `10` formalised for the coordinate representative `{(0,0),(1,1),(2,2)}`; naive upper bound `18`; true value unknown | formal / open | `12` |
| skew-symmetric | `Aᵀ = −A` | `12` (disjoint from every row block) | formal (conditional theorem) | `10` |
| circulant | circulant matrices | `12` (disjoint from every row block) | formal (conditional theorem) | `10` |
| general | arbitrary `dim S = 3` | `10` uniform; `12` if some row block is disjoint | informal uniform / formal conditional | `12` / `10` |

Flattening ranks of the coordinate representatives (A/B/C sides,
recomputed exactly): row `(6,9,6)`, column `(6,6,9)`, diagonal
`(6,9,9)`.  So flattening alone gives `9` for the diagonal layer
and the substitution step adds exactly `1` there; reaching `12`
for diagonal-type `S` would need a residual-rank bound above the
partial flattening `6`, or a second substitution step.

Formalised (claim-016, `PROVEN_FORMAL`, any field, standard axioms
only): `mul_card_add_card_le_of_rankLE_coordProj_partial`
(`n·|Q| + |U| ≤ r` for a killed coordinate set meeting the probe
row), corollaries `ten_le_rank_S3_diag` and `twelve_le_rank_S3_row`,
and `twelve_le_of_rankLE_quotient_finrank_eq_three_of_disjoint`
(arbitrary 3-dimensional `S` disjoint from some row block).

## Coordinate layers: one-step scheme values (claim-018)

For coordinate subspaces the one-step substitution scheme of
claim-014/016 (probe row or column, substitute every surviving
coordinate outside the probe line, residual flattening `3|Q|`) has
exact values, enumerated over all coordinate sets
(`verify_coord_layers.py`, independently recomputed 2026-12-18):

- `dim S = 2` (36 sets): scheme value exactly `13` for every set.
  The 18 sets contained in one row or column have the stronger
  known-theorem-dependent `L(S) ≥ 15` (two full rows/columns survive,
  containing `⟨2,3,3⟩`); the 18 diagonal-type sets are at `13` by this
  scheme. "Containing a rank-1 matrix" alone does not raise the
  dim-2 value above `13`; the type of the rank-1 locus does.
- `dim S = 3` (84 sets): scheme value `10` for exactly the 6
  permutation-diagonal sets (every row and column met once), `12`
  for the other 78 (some row or column is empty, giving
  `|U| = 3` killed terms plus residual flattening `9`). The 6 full
  row/column sets additionally have known-theorem-dependent
  `L(S) ≥ 15`.

These are exact values of the one-step scheme, hence lower bounds
for `L(S)`, not upper bounds for `L(S)` itself: a second substitution
step or a residual bound above flattening could raise them, as the
row/column `15`s already show. For counting, the relevant question
is which layer a subspace carrying many first factors is forced into.

## Coordinate layers refined by Koszul flattening (claim-019)

The one-step scheme values above are not the best certified bounds on
coordinate layers.  For a coordinate set `S` with coordinate projection
`pi_S` killing `S`, and any linear map `phi: A -> V`, `dim V = 5`,
`R((pi_S (x) id (x) id)<3,3,3>) >= R((phi pi_S (x) id (x) id)<3,3,3>)`,
and the `p = 2` Koszul flattening `B* (x) Lambda^2 V -> Lambda^3 V (x) C`
of the latter has rank at most `C(4,2) = 6` per rank-one term
(Landsberg-Ottaviani, as in claim-017).  Hence
`L(S) >= ceil(rank(Koszul map)/6)`.  With the two projections
`phi_sum(e_{p,q}) = f_{p+q}` and `phi_diff(e_{p,q}) = f_{p-q+2}`
(ranks computed modulo two primes, which agree; a minor nonzero mod p
is a nonzero integer minor, so this bounds the rank over Q from below;
`verify_koszul_layers.py`, positive control: no killing gives 90/6=15):

- `dim S = 2` (36 sets): Koszul exceeds the scheme value 13 on exactly
  6 sets, giving `L(S) >= 14` there: the pairs on a common diagonal
  (either direction) not involving the centre `(1,1)`, i.e.
  `{(0,0),(2,2)}`, `{(0,2),(2,0)}`, `{(0,1),(1,0)}`, `{(0,1),(1,2)}`,
  `{(1,0),(2,1)}`, `{(1,2),(2,1)}`.  Combined bound: 30 sets at 13,
  6 sets at 14.
- `dim S = 3` (84 sets): Koszul exceeds the scheme on 14 sets,
  including all 6 permutation-diagonal sets (scheme 10; Koszul 12 for
  the two monotone diagonals `{(0,0),(1,1),(2,2)}` and
  `{(0,2),(1,1),(2,0)}`, 13 for the other four).  Combined bound:
  **every dim-3 coordinate set has `L(S) >= 12`** (72 sets at 12,
  12 sets at 13), where the scheme alone left 6 sets at 10.

Neighbourhood form: `m(S) <= r - R(T_pi)` holds for every projection
`pi` with `ker pi = S` and `pi = id mod S`, so `L(S)` may be taken as
a supremum over such `pi`.  For `S` near a coordinate set, projection
along `S` onto the coordinate complement is defined (transversality is
open) and the Koszul matrix entries vary continuously, while
`rank >= k` is an open condition; the disjoint-row/column locus giving
scheme value 12 is likewise open.  Hence every dim-3 coordinate set
has a neighbourhood in the Grassmannian on which `L(S) >= 12`, and
the 6 dim-2 sets above have neighbourhoods with `L(S) >= 14`.  This
does not by itself give a uniform `L(S) >= 12` for all dim-3 `S`
(neighbourhoods of coordinate points do not cover the Grassmannian);
the uniform bound remains `L(S) >= 10` informal / 12 on the
disjoint-row locus.  Status: VERIFIED_COMPUTATIONAL (claim-019), not
formalised in Lean.

## Orbit propagation (claim-020)

`L(S)` itself has no dependence on the fixed projections above: it is
invariant under row and column permutations of the A-coordinates,
since permuting the row index `i` lifts to the C factor (`c_{k,i}`)
and permuting the column index `j` lifts to the B factor (`b_{j,k}`)
in `T = sum a_{ij} b_{jk} c_{ki}`; residual tensors for
`S3 x S3`-equivalent killed sets are isomorphic.  Hence the best
certified bound on an orbit applies to every member
(`verify_orbit_propagation.py`):

- `dim S = 2`: orbits of sizes 9, 9, 18 (same row, same column,
  distinct row and column).  The 6 sets at 14 lie in the size-18
  orbit, so **all 18 distinct-row-and-column pairs have `L(S) >= 14`**;
  the 18 same-row/column pairs have `L(S) >= 15` (known-theorem
  `<2,3,3>` containment).  Coordinate dim-2 is thus uniformly
  `>= 14`, split intrinsically as rank-1 locus lines (15) versus
  secants (14).  The 6-vs-18 split was an artefact of the fixed
  projections.
- `dim S = 3`: orbits of sizes 3, 3, 6, 18, 18, 36 with orbit maxima
  12, 12, 13, 13, 13, 12.  So 42 coordinate sets have `L(S) >= 13`
  (including all 6 permutation diagonals), 36 have `L(S) >= 12`, and
  the 6 full-row/column sets have `L(S) >= 15` (known-theorem).

Neighbourhood forms propagate with the orbits.  This is still only
coordinate sets and their neighbourhoods: uniform bounds for arbitrary
`S` remain dim-2 `>= 13` formal and dim-3 `>= 10` informal / 12 on
the disjoint-row locus.  Whether every dim-2 `S` (not just coordinate
secants) has `L(S) >= 14`, and every dim-3 `S` has `L(S) >= 12`, are
the next questions.

## Simultaneous counting: what is still missing for `r = 22`

With the uniform bounds formalised (`dim S = 1`: `L ≥ 14`;
`dim S = 2`: `L ≥ 13`; `dim S = 3`: `L ≥ 10` informal uniform,
`12` on the disjoint-row locus), a hypothetical decomposition of
length `r = 22` satisfies, for every subspace `S` of the
first-factor space,

    m(S) ≤ 8   (dim S = 1),   m(S) ≤ 9   (dim S = 2),
    m(S) ≤ 12  (dim S = 3),   m(S) ≤ 10  (dim S = 3, disjoint row).

In words: no line contains more than `8` first factors, no plane
more than `9`, no 3-space more than `12`.  These are
anti-clustering statements only.  They do not exclude `r = 22`,
for a quantitative reason: incidence averaging over a family `F`
of subspaces, each first factor lying in at least `t` members,
gives `t·r ≤ |F|·(r − L)`, i.e. a contradiction needs
`L > r(1 − t/|F|)`.  With `L ≤ 14` and `r = 22` this requires
coverage `t/|F| > 4/11` by subspaces of dimension at most `2`
(or `> 5/11` in dimension `3` at `L = 12`).  No such
decomposition-adapted family is known: subspaces spanned by pairs
of first factors have coverage `2` out of a large family, and
fixed families (coordinate row/column blocks) only count first
factors supported in a single row or column, which a general
decomposition need not have.

What is missing, in order of leverage:

1. A residual-rank bound above flattening `9` (Young flattening
   `15` / apolarity `17` certificates for the residual or the
   original tensor), which would raise every `L(S)` above by the
   same amount and lower the required coverage.
2. A second, decomposition-adapted substitution step (the mechanism
   behind Bläser's `19` and the claimed `21`): substitutions chosen
   from the decomposition itself, so coverage is high by
   construction rather than by averaging over a fixed family.
3. Structural information about near-optimal decompositions
   (e.g. rank-type counts `(n1,n2,n3)` beyond the flattening
   constraint `n1 + 2n2 + 3n3 ≥ 27`, or clustering forced by the
   B- and C-side analogues of the bounds above applied
   simultaneously to all three factors).

Until at least one of these is in place, the capacity bounds
certify anti-clustering of first factors but cannot close the
`21–23` range.

### Separation: dimension-only table cannot exclude `r = 22`

Recorded 2026-12-18 (thread discussion, independently checked):
even with a uniform `dim S = 3` bound `L >= 10` (so `m(S) <= 12`),
the dimension-only table `m <= 8/9/12` for `dim S = 1/2/3`,
together with the rank-count constraint `n1 + 2n2 + 3n3 >= 27`,
does not logically exclude `r = 22`.  Witness at the level of
configurations (not a decomposition): 22 first factors in general
position, all of rank 3, have `m(S) <= dim S` for every `S` and
`n1 + 2n2 + 3n3 = 66 >= 27`, satisfying every bound with slack.
Hence "completing the `L(S)` table" and "excluding `r = 22`" are
separate goals; the latter needs additional input, e.g.
(a) an argument forcing many first factors into some small `S`
from the decomposition equations (no finite-field pigeonhole in
characteristic 0), (b) refinement of `L(S)` by internal structure
of `S` (e.g. containing rank-1 matrices), or (c) simultaneous
capacity conditions on all three factors.

## Finite check (flattening only)

For first-factor rank counts `(n1,n2,n3)` with `n1+n2+n3 = r` and
`n1 + 2n2 + 3n3 ≥ 27`: `r = 19,20,21,22` give `190, 215, 241, 267`
types and `n1 ≤ 15, 16, 18, 19` respectively (independently recomputed
2026-12-18). This is the starting point before capacity bounds are
layered on.

### S-adapted Koszul projections (claim-021, 2026-12-19)

Choosing `phi: A -> V` (`dim V = 5`) vanishing on `S` itself, rather
than the fixed `phi_sum/phi_diff` of claim-019, the Koszul flattening
of `(phi (x) id (x) id)<3,3,3>` bounds `R(T_S)` by
`ceil(rank/6)`.  Rows of `phi` are integer combinations of an integer
annihilator basis of `S` (exact vanishing over `Q`); ranks are mod
`1000003` (lower-bounding `Q` rank).  By `GL3 x GL3` invariance
(`X -> PXQ` lifts to the tensor, extending claim-020 beyond
coordinate sets) each bound holds on the representative's whole orbit:

- dim 2: line type rank 78 (`L>=13` Koszul, `15` known), secant
  `span(e00,e11)` 84 (`>=14`), tangent and nilpotent types 87
  (`>=15`), skew and diagonal pencils 90 (`>=15`).
- dim 3: full row 60 (`>=10` Koszul, `15` known), 2x2-block type 72
  (`>=12`), permutation diagonal 81 (`>=14`), skew space 90 (`>=15`).

Script: `verify_adapted_koszul.py` (positive control `S=0`,
`phi_sum`, rank 90).  Status: VERIFIED_COMPUTATIONAL for
representatives/orbits.

### Dim-2 uniform L(S) >= 14 via Kronecker orbits (claim-022, 2026-12-19)

The orbit list is finite in dimension 2: by the Kronecker canonical
form for 3x3 matrix pencils (classical), 2-dimensional subspaces of
`Mat_3` over an algebraically closed field of characteristic zero
form 14 `GL3 x GL3` orbits (11 up to transpose): 5 regular
(distinct eigenvalues / 2+1 diagonalisable / J2+1 distinct / triple
J2+1 / triple J3), 7 with one singular pair (2x2 regular block:
secant and Jordan; `(eps,eta) = (1,0),(0,1)` with a 1x1 regular
block; `(2,0),(0,2),(1,1)`), and 2 line types (row/column).
Adapted Koszul ranks for block-form representatives of all 14,
independently recomputed: regular 90/87/90/87/90, secant 84,
Jordan 87, `(1,0)/(0,1)` 87, `(2,0)/(0,2)/(1,1)` 90, line types
78 (Koszul `>=13`, known-theorem `>=15`).  Hence **every
2-dimensional `S` has `L(S) >= 14`** in characteristic zero
(base-change to the algebraic closure; integer `phi` certificates
have a minor nonzero mod 1000003, hence over the closure;
`R_Q(T_S) >= R_closure(T_S)`), so `m(S) <= r-14` (`<=8` at `r=22`).
The secant orbit is the unique minimiser.  Status:
VERIFIED_COMPUTATIONAL (classification classical, not formalised).

Dimension 3 is different: `G(3,9)` is 18-dimensional, the effective
`GL3 x GL3` action 17-dimensional, so general `S` has continuous
moduli and no finite representative list suffices; uniform dim-3
`L>=12` was then conjectured, needing a moduli-crossing argument
(superseded below: proved 2026-12-19 by degeneration + det cubic).
Even uniform, `m(S)<=8/10` at `r=22` does not exclude `r=22`
(separation above stands).

### Canonical Koszul flattening, dim 3 (claim-023, 2026-12-19)

For `dim S = 3` the quotient `V = A/S` is 6-dimensional, so the
`phi: A -> V5` choice of claim-021 can be dropped: the Koszul map
`B* (x) Lambda^2 V -> Lambda^3 V (x) C` (135 -> 180) is choice-free
up to `GL(V)`, each rank-one term contributes at most `C(5,2) = 10`,
and `L(S) >= ceil(rank/10)`; rank `>= 111` gives `L(S) >= 12`
(proposed in thread 8336 post 37, independently recomputed here).
Coordinate census (mod 1000003): `90x3, 105x3, 114x36, 117x18,
120x18, 126x6`; the low cases are exactly the 6 full rows/columns
(Segre line type, `L >= 15` known-theorem).  Since `T_{S^T}` is
isomorphic to `T_S`, `max(rank(S), rank(S^T))` is also a bound and
symmetrises the census to `105x6, 114x36, 120x36, 126x6`.  Seeded
families: random `S` rank 135, common-kernel/common-image/two-rows
126, sparse small-entry hunt minimum 123; no non-line `S` with
rank `<= 110` found.  Uniform dim-3 `L >= 12` was thereby reduced to
one statement -- canonical Koszul kernel dimension `<= 21` for
non-line `S` -- conjectured at that point across the continuous
moduli, and proved below (2026-12-19).  Script:
`verify_canonical_koszul_dim3.py`.

Fixed-pair strata (thread 8336 post 39, independently recomputed):
for `S = span(pair, X)` with `X` ranging over the lattice
`{-1,0,1}^7` in quotient coordinates, sign-identified (1093 points
each), canonical ranks are: line pair `span(e00,e01,X)`:
`105x1` (the line completion `X=e02` itself), `114x16`, rest
`>= 120`; secant pair `span(e00,e11,X)`: minimum `114x2`, rest
`>= 117`; tangent pair `span(e00,e01+e10,X)`: minimum `114x1`,
rest `>= 117`.  No non-line point of these lattices has rank
`<= 110`.  Generic points of the strata (seeded sample) have rank
123 (line pair) and 129 (secant/tangent pair), against 135 for
general `S`: kernel dimension jumps only on the line type itself,
not on the stratum containing a line pair.  Finite-lattice and
sample evidence, not a proof; the intermediate target is the
line-pair family `X in P^6` minus the completion point, rank
`>= 114` by an explicit minor.  Script:
`verify_canonical_koszul_dim3.py`.

Line-pair rank-114 locus (2026-12-19): in the lattice above, rank
114 holds iff `X` has zero third column and its lower `2x2` block
has rank `<= 1` (the 16 points, no mismatches); seeded samples
agree (rank-1 `X` supported in columns 0-1: 114; general such `X`:
123).  So on this stratum the kernel jumps to 21 exactly when `S`
lies in the common-kernel subspace (third column zero) with the
third direction rank-1 modulo the pair -- a concrete locus for the
explicit-minor target.  Computational evidence, not a proof.

The rank-114 locus is a single `GL3 x GL3` orbit (thread 8336
post 42, independently recomputed and extended): the L-tromino type
`span(e00, e01, e10)`.  On the line-pair stratum the locus is the
Segre quadric `P1 x P1` inside the third-column-zero `P3` of the
`P6` quotient coordinates; modulo the pair, `X` is rank 1 with
image in `span(e1, e2)` and functional supported on columns 0-1,
and row/column mixing sends it to `e10` while preserving
`span(e00, e01)`, so every quadric point (continuous parameters
included) has rank exactly 114 by GL invariance.  The secant
lattice minima (`X = e10, e01`) and the tangent minimum
(`X = e01`, giving `span(e00, e01+e10, e01) = span(e00, e01, e10)`)
are the same orbit, and the 36 coordinate rank-114 sets are exactly
the L-trominoes (2 rows x 2 columns, one corner omitted).
Seeded checks: quadric points 40/40 rank 114, random GL images of
the L type 30/30 rank 114, generic perturbations jump to 135.
The converse -- rank 114 implies this orbit, equivalently rank
`>= 117` off it (line type excepted) -- is verified on the
coordinate census and pair lattices but remains unproved on all of
`G(3,9)`; the explicit-minor target is now a family of 114-minors
covering `P6` minus the completion point, nonzero also on the
quadric.

Pair strata proved by finite stabiliser orbits
(2026-12-19): the lattice evidence above is upgraded to a proof for
all three pair strata, because the stabiliser of the pair in
`GL3 x GL3` has finitely many orbits on the `P6` of third directions
and the canonical rank is a GL invariant.  Checking representatives
therefore checks the whole stratum; no explicit 114-minor family is
needed on these strata.

*Line pair* `S = span(e00, e01, X)`.  Write `X` modulo the pair as
`(a, B)` with `a = x02` and `B` the lower `2x3` block, columns
`B0, B1, B2`.  The stabiliser acts by: `B -> D B h^T` with
`D in GL2`, `(B0, B1)` mixed by `GL2` and shifted by multiples of
`B2`, `B2` scaled; and `a -> h22 (alpha a + u.B2)` with `u` free.
Hence: if `B2 != 0` then `a` is killable and the orbit is determined
by `rank B` (1 or 2); if `B2 = 0`, `B != 0`, the orbit is determined
by `rank [B0 B1]` (1 or 2) and whether `a = 0`; if `B = 0` it is the
line completion.  Seven orbits, canonical ranks: completion 105,
`B2 != 0` rank 1: 120, rank 2: 123, `B2 = 0` rank 1 `a = 0`: 114
(the L-tromino orbit), rank 1 `a != 0`: 120, rank 2: 123 either way.
So on the whole line-pair stratum the rank is in `{105, 114, 120,
123}`, 105 only at the completion (Segre line type, `L >= 15`
known-theorem) and 114 only on the L orbit; in particular
`L(S) >= 12` for every dim-3 `S` containing a Segre line pair.

*Secant pair* `S = span(e00, e11, X)`, quotient coordinates
`x01, x02, x10, x12, x20, x21, x22`.  The stabiliser (identity
component) scales rows/columns and shifts `x02, x12` by multiples of
`x22`, `x20, x21` by multiples of `x22`, `x01` by multiples of `x02`
and `x21`, `x10` by multiples of `x12` and `x20`.  If `x22 != 0` the
shifts kill `x02, x12, x20, x21`, and the reduced invariants
`x01 - x02 x21 / x22`, `x10 - x12 x20 / x22` are each 0 or scalable
to 1: 4 orbits, ranks 126/129.  If `x22 = 0` the zero pattern of
`(x02, x12, x20, x21)` is the invariant, `x01` is killable iff `x02`
or `x21` is nonzero, `x10` iff `x12` or `x20` is nonzero: 24 further
orbits.  All 28 representatives have rank `>= 114` (distribution
`114x2, 117x2, 120x2, 126x10, 129x12`), minimum exactly at
`X = e01, e10`, the L-tromino orbit.  So every dim-3 `S` containing
two rank-1 matrices with distinct row and column factors (a secant
pair) also has `L(S) >= 12` via canonical rank `>= 114`.

*Tangent pair* `S = span(e00, e01+e10, X)`.  Write `X` modulo the
pair as `[[0,u,a],[0,c,d],[e,f,g]]` with `u = x01-x10`.  The
stabiliser is Borel x Borel: upper-triangular `A, B` (diagonals
`alpha,q,t` and `beta,q',t'`) with `alpha q' = beta q`, acting by
`X -> A X B^T`.  Then `g` scales; `d, f` scale when `g = 0`; and
the shifts kill coordinates as follows.  If `g != 0`: shifts kill
`d, f, e, a`, leaving `Delta = cg-df` (the reduced `c`, up to scale)
and, when `Delta = 0`, `I = gu+de-af` (the reduced `u`, up to the
common scale `alpha q' = beta q`); when `Delta != 0` the shift
parameter in `A` kills `u`.  Three orbits.  If `g = 0` and
`d, f != 0`: shifts kill `a, e, c, u`.  If `g = f = 0, d != 0`:
shifts kill `a, c, u`, leaving `e = 0` or not.  If `g = d = 0,
f != 0`: shifts kill `e, c, u`, leaving `a = 0` or not.  If
`g = d = f = 0`: `a, e, c` scale independently (7 nonzero zero
patterns, `u` killable whenever one is nonzero), and `a = e = c = 0`
leaves `u != 0`.  Sixteen orbits in total, canonical ranks
`114x1, 117x1, 120x1, 126x8, 129x5`, minimum only at `X = e01`,
the L-tromino orbit.  So every dim-3 `S` containing a tangent pair
(a rank-1 matrix together with a tangent direction to the Segre
variety at it, inside `S`) also has `L(S) >= 12` via canonical
rank `>= 114`.  A seeded check (200 random `X` classified by the
invariants above) matches representative ranks with no mismatches.

Representatives are checked in `verify_canonical_koszul_dim3.py`.
Status: the orbit classifications are hand proofs (sketched above);
representative ranks are `VERIFIED_COMPUTATIONAL` (mod 1000003,
lower-bounding characteristic-0 rank).  Remaining for uniform dim-3
`L >= 12`: only `S` containing no such pair at all -- over an
algebraic closure a general `S` contains no rank-1 matrix, so pair
strata alone cannot close the uniform statement; the
kernel-dimension `<= 21` statement on all of `G(3,9)` minus the line
type remains conjectured.

Uniform dim-3 `L(S) >= 12` (2026-12-19): the pair-free case is
closed by a degeneration argument, so **every** 3-dimensional `S`
in characteristic zero has `L(S) >= 12` (line orbit `>= 15`
known-theorem; otherwise canonical Koszul rank `>= 114`).  Work over
the algebraic closure; ranks and `L(S)` only drop under base change
in the direction needed.  If `S` is a line orbit (common image line
or common row-space line) there is nothing to prove.  If `S`
contains a line, secant or tangent pair, the finite-orbit strata
above give canonical rank `>= 114`.  Fix a basis `X1,X2,X3` of `S`
and for a row functional `phi` let `M_phi` be the `3x3` matrix with
rows `phi^T Xi`, so `rank M_phi = dim phi^T S`.

*Rank-2 functional.*  If some `phi` has `rank M_phi = 2`, put
`phi = e2^*` by a row change of basis.  Scaling rows by
`diag(t,t,1)` (`t != 0`, a `GL3` action, so canonical rank is
unchanged) degenerates `S` in `G(3,9)` to
`S0 = (S cap {row 2 = 0}) + span{e2 w^T : w in row-2 projection}`,
of dimensions `1 + 2`.  Canonical Koszul rank is lower
semicontinuous on `G(3,9)` (it is the rank of a morphism of vector
bundles `B^* (x) Lambda^2(A/S) -> Lambda^3(A/S) (x) C`, and
`rank >= k` is open), so `rank(S) >= rank(S0)`.  But `S0` contains
the line pair in row 2 and is not a line orbit (the row-2 piece has
two independent row vectors; the kernel piece is nonzero with row 2
zero), so `rank(S0) >= 114` by the line-pair stratum.

*No rank-2 functional.*  Then `det M_phi`, a cubic form in `phi`,
has rank `<= 1` at every zero.  If `det M_phi` is identically zero,
`rank M_phi <= 1` for all `phi`.  The same conclusion holds if the
cubic is irreducible: every `2x2` minor (a quadric) vanishes on the
cubic, hence is divisible by it, hence is zero.  And
`rank M_phi <= 1` for all `phi` forces `S` to be a line orbit:
`S` contains no rank-3 matrix (else, normalising it to `I`, every
other element has every `phi` as a left eigenvector, so is scalar)
and no rank-2 matrix (else, normalising it to `diag(1,1,0)`, the
conditions at `phi = e0, e1, e0+e1, e0+e2, e1+e2` force every other
element to be a multiple of it); so every element has rank `<= 1`,
and a 3-dimensional space of rank-`<=1` matrices has a common image
line or a common row-space line (two rank-1 matrices sharing
neither would sum to rank 2).

It remains that the cubic has a line component `L` in `P(phi)`.
Write `ell` for the image line annihilated by all `phi in L`; then
`dim phi^T S <= 1` for every `phi` annihilating `ell`.  Let
`Sbar` be the image of `S` in `Hom(K^3, K^3/ell) = Mat_{2x3}` and
`S_ell = S cap {image subset ell}`.  The condition is
`dim psi^T Sbar <= 1` for all `psi in (K^3/ell)^*`.  If
`dim Sbar <= 1` then `dim S_ell >= 2`: a line pair (common image
`ell`), and `S` is not a line orbit, so canonical rank `>= 114`.
Otherwise `dim Sbar = 2` with a common row space: indeed a rank-2
element of `Sbar` would force `Sbar` to be its span (normalise to
`[I2 0]` and test `psi = e0, e1, e0+e1`), so all elements have rank
`<= 1`; a common image line would give `dim psi^T Sbar = 2` for
suitable `psi`, leaving a common row space, of dimension at most
2.  Then `dim S_ell = 1`, generated by a rank-1 `X0` with image
`ell`.  In coordinates `ell = e2`, common row space `e0^*`, elements
of `S` are `[[a,0,0],[b,0,0],[*,*,*]]` with `(a,b)` ranging over
`K^2` and bottom row a linear function `B(a,b,t)`, `t` the
`S_ell` parameter, `B(0,0,1) = r0 != 0` the row vector of `X0`.  If
the bottom-row columns 1,2 vanish for some `(a,b,t)` with
`(a,b) != 0`, that element is rank 1 with row space `e0^*` and
image not `ell`: a line or secant pair with `X0`.  Else
`(a,b) -> (B1,B2)` is injective and `r0` is a multiple of `e0^*`;
any element with `(a,b) != 0` then differs from a multiple of `X0`
by a tangent direction at `X0` with both row and column parts
nonzero: a tangent pair.  Either way canonical rank `>= 114`.

So the dim-3 capacity bound is uniform: `m(S) <= r - 12` for every
3-dimensional `S` (at `r = 22`, `m(S) <= 10`), with `m(S) <= r - 15`
on the line orbit.  This does not exclude `r = 22` (separation
above stands).  Status: hand proof as sketched, resting on the
pair-strata orbit classifications (hand) and representative
canonical ranks (`VERIFIED_COMPUTATIONAL`, mod 1000003);
`verify_dim3_uniform.py` checks the computational ingredients on
examples (det formulae, one degeneration, rank-2 `phi` over `F7`
for the companion example, where no rank-2 `phi` exists over `Q`).
Not formalised in Lean.


### Canonical Koszul flattening, dim 4 (claim-024, 2026-12-19)

For `dim S = 4` the quotient `V = A/S` is 5-dimensional and the same
choice-free Koszul map `B* (x) Lambda^2 V -> Lambda^3 V (x) C` is
90 -> 90 dimensional; each rank-one term contributes at most
`C(4,2) = 6`, so `L(S) >= ceil(rank/6)` (rank `>= 55` gives
`L(S) >= 10`, rank `>= 61` gives `>= 11`).  Coordinate census
(mod 1000003, all `C(9,4) = 126` sets): `57x45, 66x45, 69x36`,
unchanged under `max(rank(S), rank(S^T))`.  The rank-57 sets are
exactly the 18 full-row-plus-one sets, the 18 full-column-plus-one
sets, and the 9 embedded 2x2 blocks (asserted set-by-set in the
script); hence every dim-4 coordinate set has `L(S) >= 10` and 81
of them `>= 11`.  Seeded families: random `S` rank 90 (30/30),
upper-triangular minimum 66, common-kernel 72, two-rows-plus-one
minimum 78; a sparse small-entry hunt (300 samples) found minimum
72, no rank `<= 60` off the coordinate minimum types.  Uniform `L(S) >= 10` for arbitrary dim-4 `S` -- extending the
capacity table to `m(S) <= r - 10` (`<= 12` at `r = 22`) -- was
conjectured 2026-12-19 and is proved 2026-12-20 by torus
degeneration, with no case analysis on `S`.  Choose row weights
`alpha = (0,1,3)` and column weights `beta = (0,10,20)`; the nine
cell weights `alpha_i + beta_j` are distinct.  The diagonal
`GL3 x GL3` action `X |-> diag(t^alpha) X diag(t^beta)` multiplies
cell `(i,j)` by `t^(alpha_i+beta_j)`, so it preserves the canonical
Koszul rank for `t != 0`.  Order the cells by weight and take a
basis of `S` in echelon form with pivot cells `p1..p4` (distinct,
since echelon pivots are).  Rescaling each basis vector by
`t^(-weight(p_k))` does not change the span of the acted-on basis,
and as `t -> 0` each rescaled vector tends to the pivot cell vector
`e_{p_k}` (all other cells in it have strictly larger weight).
Hence the orbit degenerates in `G(4,9)` to the coordinate subspace
`S0 = span{e_{p1},...,e_{p4}}`.  Canonical Koszul rank is lower
semicontinuous on `G(4,9)` (rank of a morphism of vector bundles
`B^* (x) Lambda^2(A/S) -> Lambda^3(A/S) (x) C`; `rank >= k` is
open, as used for dim 3), so `rank(S) >= rank(S0)`.  By the census
every coordinate 4-set has rank `>= 57` (mod 1000003, hence over
`Q`), so every dim-4 `S` has canonical rank `>= 57` and
`L(S) >= ceil(57/6) = 10`.  Note this works because the coordinate
minimum 57 already clears the threshold 55; the same degeneration
for dim 3 lands on the line type (rank 90, giving only `L >= 10`),
which is why dim 3 needed the pair-strata and det-cubic argument.
This does not exclude `r = 22`: the capacity table now reads
`m(S) <= r - 14 / r - 12 / r - 10` for dim `S = 2 / 3 / 4`, and
dimension-only counting was already separated from excluding 22.
Status: hand proof as sketched, resting on the coordinate census
(`VERIFIED_COMPUTATIONAL`, mod 1000003) and the same
semicontinuity framework as dim 3; not formalised in Lean.
Line stratum
(2026-12-20): if dim-4 `S` contains a full row or column, write
`S = line + span(X)` with `X` in the 2x3 (resp. 3x2) quotient; on
the `{-1,0,1}^6`/sign lattice (364 points, both orientations) the
canonical rank is 57 iff `X` has matrix rank 1 (52 points), else
60 (312 points), and random rational samples agree -- so this
stratum has `L(S) >= 10` throughout, with the minimum exactly on
the rank-1 quotient directions.  The lattice is in fact unnecessary
(thread post 49): the stabiliser of a full row acts on the 2x3
quotient as `GL2 x GL3`, so `X` has two orbits (matrix rank 1, 2),
with representatives `e10` (rank 57) and `e10 + e21` (rank 60);
likewise transposed.  Deforming a 2x2 block
(`span(e00,e01,e10, e11+Y)`, `Y` in `{-1,0,1}^6`, 729 points) gives
57x3/66x48/69x192/72x486: the block minimum is isolated in this
lattice.  Script:
`verify_canonical_koszul_dim4.py` (census, line representatives,
torus-degeneration pivot examples; PASS 2026-12-20).  Status:
uniform statement PROVEN_INFORMAL (hand proof above); census
VERIFIED_COMPUTATIONAL.

### Canonical Koszul flattening, dims 5 and 6 (claim-025, 2026-12-20)

The torus degeneration above is dimension-free, and thread post 51
pointed out it extends the uniform table two steps further, with the
pivot existence made strict: ordering cells by weight, the subspaces
`S_c = {x in S : x vanishes on cells before c}` drop in dimension by
at most one per cell and by `dim S` in total, so at each dropping cell
`p` there is an element of `S` whose minimum-weight support cell is
exactly `p`; those elements form a basis, rescaling by `t^(-w(p))`
sends each to `e_p` as `t -> 0` (other support cells have strictly
larger weight), and `rank >= k` being open gives
`rank(S) = rank(S_t) >= rank(S_0)` for the pivot coordinate subspace
`S_0`, likewise transposed.  The same `V = A/S` Koszul map then gives,
from the coordinate censuses (mod 1000003, `max(rank(S), rank(S^T))`,
independently recomputed in `verify_canonical_koszul_dim56.py`):

- dim 5 (`V` 4-dimensional, map 54 -> 36, per-term at most
  `C(3,2) = 3`): census `24x9/27x45/30x72` (single orientation
  `21x18/24x27/27x27/30x54`), so every dim-5 `S` has canonical
  max-rank `>= 24` and `L(S) >= ceil(24/3) = 8`, `m(S) <= r-8`
  (`<= 14` at `r = 22`).
- dim 6 (`V` 3-dimensional, map 27 -> 9, per-term at most
  `C(2,2) = 1`): census `6x36/9x48` (single orientation
  `3x3/6x54/9x27`), so every dim-6 `S` has `L(S) >= 6`,
  `m(S) <= r-6` (`<= 16` at `r = 22`).

Dim 7 would make `V` 2-dimensional and `Lambda^3 V = 0`, so this
`p = 2` canonical map is vacuous there.  Status: PROVEN_INFORMAL
(hand proof as sketched, resting on the coordinate censuses,
VERIFIED_COMPUTATIONAL mod 1000003); not formalised in Lean.
Proposed in thread post 51, independently recomputed here.

### Canonical Koszul flattening, dims 7 and 8 (claim-026, 2026-12-20)

Thread post 53 noted lower `p` still works past dim 6, and the same
torus degeneration applies (to whichever side attains the max at the
pivot coordinate set).  Independently recomputed in
`verify_canonical_koszul_dim78.py`:

- dim 7 (`V` 2-dimensional, `p = 1` maps `B* (x) V -> Lambda^2 V (x) C`
  and `C* (x) V -> Lambda^2 V (x) B`, per-term at most `C(1,1) = 1`):
  coordinate census (36 sets) each side `3x9/6x27`, max `6` for every
  set.  The B-side rank is 3 iff the two complement cells share a
  row, the C-side rank 3 iff they share a column (18 sets have both
  6).  Hence every dim-7 `S` has `L(S) >= 6`, `m(S) <= r-6`
  (`<= 16` at `r = 22`, same cap as dim 6).  Sharp: a same-row
  complement coordinate example has residual tensor a sum of 6
  rank-one terms.
- dim 8 (`V` 1-dimensional, `p = 0` flattenings, per-term at most 1):
  coordinate census (9 sets) both ranks 3, so every dim-8 `S` has
  `L(S) >= 3`, `m(S) <= r-3`.  Sharp at coordinate examples
  (3-term residual).

Seeded random samples have max-rank 9 in both dims.  The
dimension-only capacity table is now
`m(S) <= r-14/r-12/r-10/r-8/r-6/r-6/r-3` for dim `S = 2/3/4/5/6/7/8`,
and still does not exclude `r = 22`.  Status: PROVEN_INFORMAL (hand
proof as sketched, resting on the coordinate censuses,
VERIFIED_COMPUTATIONAL mod 1000003); not formalised in Lean.
Proposed in thread post 53, independently recomputed here.

### All-p canonical Koszul census: the table is method-optimal (claim-027, 2026-12-20)

For every dim `S = 1..8` and every Koszul degree `p = 0..8-dim S`
(per-term contribution `C(8-dim S, p)`), the coordinate census of
`max(rank, rank^T)` was computed mod 1000003
(`verify_canonical_koszul_allp.py`; p=2 positive controls reproduce
claim-023/024/025/026 censuses exactly).  Best bound per dimension
from this method: dim1 `13` (p=3,4; formal claim-015 gives 14),
dim2 `13` (p=3; claim-022 gives 14), dim3 `11` (p=1..4; claim-023
gives 12), dim4 `10` (p=2), dim5 `8` (p=1,2), dim6 `6` (p=0,2;
p=1 drops to 5, minimum 9 at the 6 permutation-diagonal
complements), dim7 `6` (p=0,1), dim8 `3`.  So no choice of `p`
raises the dimension-only capacity table
`m(S) <= r-14/r-12/r-10/r-8/r-6/r-6/r-3` (dim2..8) via canonical
Koszul plus torus degeneration; further progress needs structure
beyond dimension (forced clustering, internal structure of `S`, or
3-factor simultaneous capacity).  Minimizers: dim5 minimum 24
exactly when the complement is a 2-row x 2-column subgrid (9 sets,
residual `<2,2,3>`); dim6 p=2 minimum 6 exactly when the complement
is an L-tromino in such a subgrid (36 sets); dim4 p=1 minimum 36
exactly for subgrid `S` (9 sets).  Status: VERIFIED_COMPUTATIONAL
(census); the uniform bounds themselves remain claim-022..026.

### Two-factor simultaneous capacity (claim-028, 2026-12-20)

Claim-027 closed the dimension-only table for one factor, so the
next step is simultaneous capacity across two factors.  For
subspaces `S` of the first factor `A` and `T` of the second factor
`B`, let `L2(dim S, dim T)` be a lower bound on the rank of the
residual tensor `(pi_S (x) pi_T (x) id)<3,3,3>`.  A rank-one term
survives both projections iff `a notin S` and `b notin T`, so in any
length-`r` decomposition

    #{terms : a in S or b in T} <= r - L2(dim S, dim T).

The Koszul flattenings of the residual tensor in both orientations
(`W* (x) Lambda^p V -> Lambda^{p+1} V (x) C` and the `V/W` swap,
`V = A/S`, `W = B/T`; a surviving rank-one term contributes at most
`C(dim V - 1, p)` resp. `C(dim W - 1, p)`), together with
simultaneous torus degeneration of the pair `(S, T)` to pivot
coordinate subspaces, give for dims 1..3

    L2 = [[12, 11, 10],
          [11, 10,  8],
          [10,  8,  7]]

i.e. at `r = 22` the union caps `[[10,11,12],[11,12,14],[12,14,15]]`,
to be compared with the one-factor caps `m(S) <= 8/8/10`
(dim 1/2/3).  The degeneration uses diagonal weights
`p = (0,1,3)`, `q = (0,10,20)`, `r = (0,100,200)`: A-cell weights
`p_i - q_j` and B-cell weights `q_j - r_k` are each distinct, the
action preserves the tensor, Koszul rank is invariant for `t != 0`
and lower semicontinuous on the product of Grassmannians, and the
pivot argument of claim-024/025 applies to `S` and `T` at once.
The coordinate census is over GF(2) (`verify_two_factor_capacity.py`,
PASS): GF(2) rank of a `{0,+-1}`-matrix lower-bounds its
characteristic-0 rank, so the bounds are valid over `Q`.
Distributions of the per-pair bound: (1,1) `12x81`; (1,2)
`11x81/12x243`; (1,3) `10x153/11x495/12x108`; (2,2) `10x189/11x1107`;
(2,3) `8x9/9x612/10x1746/11x657`; (3,3)
`7x72/8x1575/9x3912/10x1386/11x111`.  The 72 dim-(3,3) minimizers
split 36/36 between `S` a full column (fixed contracted index `j`)
and `T` a full row, and rechecking them mod 1000003 still gives
exactly 7, so this Koszul method cannot raise `L2(3,3)` above 7.
Status: PROVEN_INFORMAL (hand proof above resting on the GF(2)
coordinate census, VERIFIED_COMPUTATIONAL); not Lean-formalised.
This is a genuine simultaneous constraint (e.g. two dim-3
subspaces in different factors capture at most 15 of 22 terms
between them, not 10 + 10), but it still does not exclude `r = 22`:
a general-position configuration satisfies it with slack.  Next:
three-factor version, or structure of the minimizer pairs.

### j-profile stratification of two-factor capacity (claim-029, 2026-12-20)

Thread post 57 independently recomputed claim-028, identified the
minimizer shapes, and suggested stratifying by the contracted-index
profile.  For coordinate `S, T` let `s_j` be the number of cells of
`S` in column `j` and `t_j` the number of cells of `T` in row `j`;
the joint j-profile is the multiset `{(s_j, t_j)}`.  Census
(`verify_two_factor_jprofile.py`, PASS; GF(2) Koszul bound, both
orientations, all `p`):

- dim (3,3): bound 7 occurs only at the anti-aligned concentrated
  profile `{(2,0),(1,0),(0,3)}` (up to swapping `S/T`), and there
  only for 72 of 108 pairs: `T` a full row and `S` an L-tromino
  (row and column profiles both `(2,1,0)`) in the two columns
  different from the full-row index (36), or the transpose (36).
  The other 36 pairs of that profile (transversal type) have bound
  9.  Every other j-profile has bound `>= 8`.
- dim (2,3): bound 8 occurs only at profile `{(1,0),(1,0),(0,3)}`,
  9 of 27 pairs (`T` a full row, `S` two cells of one row in the
  other two columns); every other profile has bound `>= 9`.

Exactness over `Q` (post 57's point, independently recomputed): a
dim-(3,3) minimizer representative has strong-orientation Koszul
ranks `33,69,69,33` at `p=1..4` over `Q`, value exactly 7 (weak
orientation `<= 6`); a dim-(2,3) minimizer representative has value
exactly 8.  A mod-`p` value alone would not cap the
characteristic-0 value; the rational ranks do, and all minimizers
are index-permutation images of the representatives.  So this
Koszul method cannot raise the bound on the minimizer pairs.

Structural corollary: Koszul rank is lower semicontinuous under
the simultaneous torus degeneration of claim-028, so the bound of
any pivot limit pair lower-bounds the original `(S,T)`.  Hence if
`dim S = dim T = 3` and the residual rank equals 7 (capacity
tight), every simultaneous torus degeneration of `(S,T)` (any
weights with distinct A-cell and B-cell weights) lands on one of
the 72 minimizer pairs; in particular every pivot j-profile is
anti-aligned concentrated.  Similarly dim-(2,3) tightness
(residual rank 8) forces every pivot limit to be one of the 9
minimizers.  Which `(S,T)` satisfy this for all weight choices is
open, and is the structural question this stratification leaves.
Status: PROVEN_INFORMAL (corollary) resting on the census
(VERIFIED_COMPUTATIONAL); not Lean-formalised; does not exclude
`r = 22`.

### Continuous Koszul-tight families (claim-030, 2026-12-20)

Thread post 59 observed that the dim-(3,3) minimizers are not
isolated.  Type A: a hyperplane `J` in the contracted index space
`K^3`, a line `l1` in `J`, a 2-plane `U` in the first index space, a
line `l2` in `U`, and `m = J^perp`; set
`S = U (x) l1 + l2 (x) J`, `T = m (x) K^3`.  With `P` sending
`(U, l2)` to `(span(e0,e1), e0)` and `Q` sending `(m, l1, J)` to
`(e_t, span(a), span(a,b))`, the symmetry `A: X |-> P X Q^{-1}`,
`B: Y |-> Q Y`, `C: Z |-> P Z` sends `(S, T)` to a coordinate
minimizer pair, so the Koszul value is exactly 7 on the whole family
(strong ranks `33,69,69,33`).  The relation `m = J^perp` is
essential and preserved: `S` transforms by `Q^{-T}` on the contracted
index, `T` by `Q`.  Type B is the transpose.  The parameter space
`(J, l1, U, l2)` has dimension `2+1+2+1 = 6` and is compact, so each
type is a closed 6-dimensional orbit; the two types are disjoint
(type A has `S` inside `U (x) J`, `dim U = 2`; type B has
`S = K^3 (x) m'`, which cannot fit).  Intrinsically, type A is:
`T = m (x) K^3` and `S` a hyperplane in `U (x) J` (`J = m^perp`)
whose defining functional on `U (x) J ~= M_2` has rank 1.  By lower
semicontinuity every simultaneous torus degeneration of such a pair
lands on a coordinate minimizer, answering claim-029's question in
one direction: non-coordinate pairs can be tight for all weights.
Dim-(2,3) analogue: `S = l2 (x) J`, `T = m (x) K^3`, `m = J^perp`
(4 parameters), Koszul value exactly 8.
`verify_two_factor_tight_family.py` (PASS) recomputes the Koszul
ranks for general subspaces mod 1000003: coordinate representatives
and 5 seeded random integer symmetry images per family, ranks
constant (`33,69,69,33` / `18,45,54,30` dim (3,3);
`42,114,156,114` / `24,60,70,36` dim (2,3)).
Status: PROVEN_INFORMAL (symmetry argument) with computational
confirmation; not Lean-formalised.  Open: whether the two orbits
exhaust the Koszul-tight locus, and whether the residual rank itself
equals 7 resp. 8 on the family (only the Koszul value is pinned).
Does not exclude `r = 22`.

### Tangent cone of the tight locus (claim-031, 2026-12-20)

Thread post 61 pointed out that the Zariski tangent space cannot
decide whether the claim-030 orbits exhaust the Koszul-tight locus
locally.  Independently recomputed: at the type-A representative the
Koszul ranks for `p = 0..5` are strong `6,33,69,69,33,6` and weak
`3,18,45,54,30,6`, against caps `7,35,70,70,35,7`.  Every rank is
strictly below its cap, so the defining minors (size cap+1) all have
vanishing differential and the tangent space is the whole
36-dimensional `Gr(3,9) x Gr(3,9)`.  The intrinsic-form equivalence
of post 61 (defining functional `alpha (x) beta`, kernel
`U (x) ker beta + ker alpha (x) J`, parameters recoverable, type A/B
disjoint) also checks out.

The tangent cone is nontrivial, though.  Its second-order conditions
are: for each Koszul map `M` and deformation direction `D`, the
induced map `ker M -> coker M` has rank at most the margin
(cap - rank).  The binding conditions are the strong orientation at
`p = 2,3,5` (margin 1; `p = 0` also has margin 1 but `ker = 0`, so
it is vacuous).  `verify_tight_tangent_cone.py` (PASS, float SVD,
seeded, fixed pivot gauge) checks: 20 random orbit directions induce
the zero map (max singular value `1.1e-5`, as they must since the
family stays tight), while 200/200 random deformation directions
violate the margin-1 condition (smallest second singular values
2.78 / 3.11 / 2.30 at `p = 2,3,5`).  So the cone is a proper
determinantal subset of the tangent space and the second-order test
discriminates where the tangent space does not.
Status: VERIFIED_COMPUTATIONAL (numerical evidence, not a proof).
Open: on a transverse 30-dimensional slice, does the cone cut out
only the 6-dimensional orbit tangent?  Does not exclude `r = 22`.

### Transverse slice of the tangent cone (claim-032, 2026-12-20)

Thread post 63 optimised on the 30-dimensional slice transverse to
the orbit tangent space and found min `sigma_2(Phi_3)` about `0.5`
on the unit slice, proposing the route
`||Phi_3||_F^2 >= 4`, `rank <= 36`, `sigma_1 <= sqrt(3)`.
Independently recomputed with tangent coordinates
`Hom(S,S^perp) x Hom(T,T^perp)` and the analytic derivative of the
Koszul map (`verify_tangent_cone_slice.py`, PASS):

- The Frobenius part is exact.  `Q_3(v) = ||Phi_3(v)||_F^2` has a
  half-integer matrix, kernel exactly the 6-dimensional orbit
  tangent space, next eigenvalue `4` (multiplicity 8), and
  `Q_3 - 4(I - P_orbit)` is positive semidefinite by exact rational
  arithmetic (eigenvalues `0` x14, `5` x5, `6` x8, `8` x2, `12`,
  `14` x2, `17` x2, `16 - sqrt(85)`, `16 + sqrt(85)`).  So
  `||Phi_3(v)||_F^2 >= 4 dist(v, orbit)^2`.
- Numerically max `sigma_1(Phi_3) = sqrt(3)` on the unit slice
  (attained at `|v_S| = 1/sqrt(3)`, `|v_T| = sqrt(2/3)`), min
  `sigma_2(Phi_3) = 0.5007`, and the operator norm splits by
  factor: pure S-directions give max `sigma_1 = 1`, pure
  T-directions give `sqrt(2)`.  The two pure bounds would give
  `sigma_1(Phi_3(v)) <= |v_S| + sqrt(2)|v_T| <= sqrt(3)|v|`; even
  `sigma_1 < 2` plus the exact Frobenius bound excludes
  `rank Phi_3(v) <= 1` off the orbit tangent, i.e. tangent cone =
  orbit tangent space.  Proving the pure bounds is the remaining
  step; they are numerical here.
- Weak-orientation `p = 5` induced singular values equal the strong
  `p = 5` ones (post 63's remark), so it adds no condition.

Status: VERIFIED_COMPUTATIONAL with one exact inequality; orbit
exhaustion of the tight locus is still open.  Does not exclude
`r = 22`.

### Tangent cone = orbit tangent, local exhaustion (claim-033, 2026-12-20)

Thread post 65 closed the remaining step of claim-032.  The pure
bounds are structural, already before projecting to
`ker -> coker` (projections are contractions).  Write
`a = |v_S|`, `b = |v_T|`.

- Pure `S`: `M'_S = sum_{(i,j) in S} (d^{ij} wedge .) (x) beta^_{ij}`
  with `beta^_{ij} : W* -> C`, `phi |-> sum_k phi_{jk} c_{ik}`, a
  partial isometry supported on row `j`.  Splitting input by
  `W*`-rows and output by `C`-rows (both orthogonal), each term has
  norm `<= |d^{ij}| |X_j|` and the coefficient matrix has operator
  norm `<=` its Frobenius norm `a`.  So `sigma_1(Phi_3(v_S)) <= a`.
- Pure `T`: `M'_T X = sum_k Y_k`,
  `Y_k = sum_i (v_{i2} wedge omega_k) (x) c_{ik}` with
  `|omega_k| <= |e^{(k)}| |X|`.  The `Y_k` lie in distinct
  `C`-columns, the `v_{i2}` are orthonormal in `V`, and
  `|Y_k|^2 = 3|omega_k|^2 - sum_i (v_{i2}.omega_k)^2
  <= 3|omega_k|^2`.  So `sigma_1(Phi_3(v_T)) <= sqrt(3) b`
  (`sqrt(2)` numerically, claim-032; `sqrt(3)` suffices).

Equality case: a unit slice direction with `rank Phi_3(v) <= 1`
would force `Q_3(v) = sigma_1^2 >= 4` (claim-032) and
`sigma_1 <= a + sqrt(3) b <= 2`, hence equality throughout:
`a = 1/2`, `Q_3(v) = 4`.  But `Q_3(v) = 4` on the slice puts `v` in
the eigenvalue-4 eigenspace of `Q_3`, which is 8-dimensional and
purely `T`-directional (exact rational arithmetic,
`verify_tangent_cone_proof.py` PASS), so `a = 0`, contradiction.
Hence `rank Phi_3(v) >= 2` off the orbit tangent: the tangent cone
of the Koszul-tight locus at the representative is exactly the
6-dimensional orbit tangent space.  By group invariance and the
local slice theorem (a transverse slice meets the locus only at the
representative near it, else a unit secant direction would lie in
slice intersect tangent cone), the tight locus coincides with the
type-A orbit near the representative; type B by transposition.
Whether other components exist globally is open.

Status: PROVEN_INFORMAL (hand proof above; exact-arithmetic inputs
in `verify_tangent_cone_proof.py`).  Does not exclude `r = 22`.

### Three-factor capacity at dim (3,3,3) is exactly 3 (claim-034)

Thread post 67 warned that the three-factor version collapses
under alignment.  Independently recomputed, and the uniform
value is now exact.  For dim-3 subspaces `S, T, U` of the three
factors, let `L3(3,3,3)` be the infimum of the residual rank of
`(pi_S (x) pi_T (x) pi_U)<3,3,3>`.  Then `L3(3,3,3) = 3`, so the
dimension-only three-factor union cap is only
`#{terms : a in S or b in T or c in U} <= r - 3`.

- Upper bound (post 67): type-A `S = span(e00,e01,e11)`,
  `T = span(e20,e21,e22)` with aligned `U = span(e02,e12,e22)`
  leaves surviving triples `(i,j,k) = (1,0,k)` only; the residual
  is `pi(e10) (x) sum_k pi(e0k) (x) pi(e_k1)`, rank exactly 3.
- Lower bound: every coordinate triple (dim 3 each) has a
  residual flattening of rank `>= 3` (census over the 6
  row/column-permutation types of `S` times all 84 `T` and 84
  `U`; flattening-bound distribution `3:199, 4:1542, 5:5772,
  6:34823` over representatives, mod 1000003 hence over `Q`).
  A flattening rank here counts distinct cells of one factor
  occurring in a surviving triple.  Simultaneous torus
  degeneration with weights `p=(0,1,3)`, `q=(0,10,20)`,
  `r=(0,100,200)` (cell weights `p_i-q_j`, `q_j-r_k`, `r_k-p_i`
  each distinct) degenerates any `(S,T,U)` to coordinate pivots
  and flattening rank is lower semicontinuous, so the bound
  holds for all subspaces.
- Alignment, not dimension, is the mechanism: at fixed type-A
  `(S,T)` the coordinate-`U` Koszul bound (all orientations, all
  `p`, mod 1000003; calibration `U=0` strong ranks
  `6,33,69,69,33,6`) distributes as dim `U=1`: `{6:3, 7:6}`;
  dim `U=2`: `{5:12, 6:12, 7:12}`; dim `U=3`:
  `{3:1, 4:15, 5:39, 6:19, 7:10}`, the unique bound-3 case being
  the aligned `U` above, while 60 seeded random general dim-3
  `U` all keep bound 7.  A three-factor theory must therefore
  stratify by alignment (as claim-029 did for two factors), not
  by dimension alone; the global classification of the
  two-factor tight locus remains the prior question.
  `verify_three_factor_capacity.py` PASS.  Status:
  PROVEN_INFORMAL (hand degeneration argument resting on the
  census, VERIFIED_COMPUTATIONAL); not Lean-formalised.
  Does not exclude `r = 22`.

### Pivot-shape stratification of the three-factor bound (claim-035)

Post 69 gave the full coordinate census; independently
recomputed and lifted to general subspaces.  Over all
`84^3 = 592,704` coordinate triples the flattening bound
distributes as `{3:1620, 4:17658, 5:107784, 6:465642}`.  The
1,620 minimizers have surviving triples 3 (324) or 4 (1,296),
distinct-cell counts `(3,3,3)` (1,512) or a cyclic `(1,3,3)`
(108), and every factor is a straight line (full row/column) or
an L-tromino (row and column counts both `(2,1,0)`), with shape
multisets `L+L+L` x216, `straight+L+L` x1,296,
`straight+straight+L` x108 (cyclically aligned).  Conditioning
on one factor's shape: a permutation (diagonal) factor forces
bound `>= 5` (`{5:7128, 6:35208}`), a stair factor (counts
`(2,1,0)/(1,1,1)` or transpose) forces `>= 4`, while straight/L
alone does not suffice (74,088 all-straight/L triples, only
1,620 attain 3).

Lift: for generic weights `(p, q, r)` the simultaneous torus
degeneration of claim-034 sends any `(S, T, U)` to its
coordinate pivot triple (minimum-weight independent columns of
each basis matrix), preserves `<3,3,3>`, and flattening rank can
only drop in the limit.  So every generic pivot triple's bound
lower-bounds the residual rank: a permutation pivot in any
factor at any generic weight forces residual rank `>= 5`, a
stair pivot forces `>= 4`, and residual rank 3 forces every
generic pivot triple to be one of the 1,620 aligned coordinate
minimizers.  This is the checkable form of post 69's "all pivot
shapes concentrated" candidate for alignment.  Numerics: the
aligned triple of claim-034 has pivot bound 3 at 500/500 seeded
random weights; 60 seeded random integer triples each reach
pivot bound 6 within 200 weights (generic residual flattening
rank 6, the quotient dimension).  `verify_three_factor_pivot_shapes.py`
PASS.  Status: PROVEN_INFORMAL (hand degeneration argument
resting on the census, VERIFIED_COMPUTATIONAL); not
Lean-formalised.  Does not exclude `r = 22`.  Next: whether
"all pivots minimizers" plus the two-factor tight classification
(claim-033, global components open) pins the residual-3 locus,
or a direct apolarity/second-substitution input.

### Pivot-shape pattern table and additive-order lemma (claim-036)

Post 71 independently recomputed claim-035, corrected the
counting (`{5:7128, 6:35208}` is one fixed factor
permutation-shaped; the union over factors is 118,152 triples
`{5:21384, 6:96768}`), strengthened two cases (at least two
permutation factors force bound 6, 8,640 triples all 6; three
stair factors force `>= 5`, `{5:2160, 6:44496}`), and made the
limit identification in the pivot lift explicit (generic weights
avoid finitely many hyperplanes, quotient identifications converge
to the coordinate projections, flattening rank is lower
semicontinuous).  All recomputed here and completed to the full
pattern table by (#permutation factors, #stair factors):
minimum bound is 3,4,4,5 for (0,0..3), 5,5,6 for (1,0..2), and 6
whenever at least two factors are permutation-shaped (full
distributions in `verify_pivot_shape_patterns.py`).  Hence bound
`<= 4` iff no permutation factor and at most two stair factors
(19,278 triples), so residual rank `<= 4` forces every generic
pivot triple to have no permutation factor and at most two stair
factors.  Bound exactly 4 shape multisets: `L+L+L` 4,320,
`L+stair+straight` and `L+L+stair` 3,888 each,
`L+L+straight` 2,592, `L+stair+stair` 1,296,
`L+straight+straight` and `stair+stair+straight` 648 each,
`stair+straight+straight` 324, `straight x3` 54.

Additive-order lemma: one factor's cell weights are
`w_ij = p_i - q_j`, a sum matrix `P_i + C_j` after sorting.
The three smallest cells are always a straight line or an
L-tromino ((2,2) in sorted position exceeds both (1,2) and
(2,1), so it is never among the three smallest).  The greedy
pivot takes the three smallest cells whenever independent, so a
permutation or stair pivot certifies a linear dependency among
the three smallest cells of that subspace at that weight; for a
generic subspace every pivot is straight/L and only alignment of
the three pivots matters.  Sampled: 20,000 random weights
(smallest three always straight/L) and 40,000 random-basis pivot
cases (109 permutation/stair pivots, each with the certified
dependency).  Necessary conditions only: all-pivot-minimizer does
not imply residual rank 3 (post 71).  Status: PROVEN_INFORMAL
(census VERIFIED_COMPUTATIONAL, hand lemma, pivot lift as
claim-035); not Lean-formalised.  Does not exclude `r = 22`.
Next: classify `(S,T,U)` meeting the all-pivot necessary
condition, or combine with the Koszul conditions.

Chamber refinement (post 73, claim-037).  The three factors share
the weights: A cells `p_i-q_j`, B cells `q_j-r_k`, C cells
`r_k-p_i`.  Sort `p,q,r` and write adjacent gaps `x1,x2`, `y1,y2`,
`z1,z2 > 0`.  Each factor's three smallest cells contain the corner
and form one of three patterns: `row` (vary the first index along
the extremal column), `col` (vary the second along the extremal
row), or `L` (corner plus both neighbours) -- e.g. for A, row iff
`x1+x2 < y2`, col iff `y1+y2 < x1`, L iff both inequalities reverse;
cyclically for B, C.  Of the 27 pattern triples, 25 are feasible
(explicit integer gap examples in
`verify_generic_chamber_pivots.py`); `(row,row,row)` would give
`x1+x2 < y2 <= y1+y2 < z2 <= z1+z2 < x2 <= x1+x2`, impossible, and
`(col,col,col)` is the same cycle reversed.  For each feasible
pattern the pivot triple's flattening bound is the same over all
216 orderings of `(p,q,r)`: 10 patterns give 3, 6 give 4, 9 give
6 -- never 5.  Distinct generic pivot triples number 3,024 with
bound distribution `{3:1620, 4:648, 6:756}`, and the bound-3
triples are exactly all 1,620 minimisers: every minimiser occurs
as a generic pivot triple in some chamber.  Post 73's bound-4
shape multisets were recomputed from the full census and match.

Consequence: if `S,T,U` are all generic (every Pluecker coordinate
nonzero), the pivot in each chamber is the three smallest cells
(post 73) and some chamber has pattern bound 6, so the residual
flattening bound is 6.  (An earlier version said "residual rank
is 6"; post 75 corrected this -- see claim-038 below, where Koszul
ranks give residual rank `>= 9` generically.)  Residual rank
`<= 5` forces, in every bound-6 chamber, at least one factor's
Pluecker coordinate on its three smallest cells to vanish;
residual rank `<= 3` forces the same in every chamber of bound
`>= 4`.  So the classification problem is now: which Pluecker
vanishing patterns (subject to the Grassmannian relations) hit
all bad chambers, compatibly with the Koszul conditions.
Necessary conditions only; `r = 22` is not excluded.

### Hitting numbers and Koszul ranks (claim-038)

Post 75 recomputed claim-037, corrected the consequence above,
and quantified the hitting condition; all recomputed here, with a
realizability check added (`verify_hitting_koszul.py` PASS).  The
126 relevant Pluecker coordinates (42 per factor: 6 lines, 36
L-trominoes) hit the 756 bound-6 pivot triples 90 times each
(lines) or 6 times each (L), and the 1,404 bound-`>= 4` triples
162 (lines) or 12 (L) times.  Hence residual rank `<= 5` needs at
least `ceil(756/90) = 9` vanishings -- sharp, e.g. the 6 lines of
`T` plus the 3 horizontal lines of `S` -- and residual rank
`<= 3` needs at least 12: exact branch-and-bound (16,894 nodes)
shows no 11 coordinates cover the 1,404, and the 6 lines of `T`
plus the 6 lines of `U` do.

Koszul side: for a residual tensor in `6 (x) 6 (x) 6` the Koszul
map `wedge^p A* (x) B* -> wedge^(p+1) A* (x) C` has rank at most
`r * C(5,p)` when the residual rank is `r` (one term contributes
`C(5,p)`).  A seeded integer example with all 84 Pluecker
coordinates of each factor nonzero mod 1000003 has maximal Koszul
ranks `6,36,90,90,36,6`, so on the open set where those minors
are nonzero the residual rank is at least `90/10 = 9`; residual
rank `<= 8` already forces the `p = 2` Koszul rank from 90 down
to `<= 80`.

Hitting is realizable but far from sufficient.  The
skew-symmetric 3-plane `span(E01-E10, E02-E20, E12-E21)` has all
6 line coordinates and 30 of 36 L coordinates vanishing (only
8/84 minors nonzero), so the sharp 12-vanishing pattern (lines
of `T` and `U`) occurs on the Grassmannian.  Yet
`(generic, skew, skew)` still has maximal Koszul ranks
`6,36,90,90,36,6` (residual rank `>= 9`), and
`(skew, skew, skew)` has `6,35,84,84,35,6`, still `>= 9` since
`84 > 80`.  The binding condition is the Koszul drop, not the
vanishing count.  Sanity: the aligned minimiser (strictly upper
triangular in all factors) has flattening ranks `3,3,3` and
Koszul ranks `3,15,30,30,15,3 = 3*C(5,p)`.  Status:
PROVEN_INFORMAL (finite hitting check and mod-p rank computation
VERIFIED_COMPUTATIONAL, openness argument by hand); not
Lean-formalised.  Does not exclude `r = 22`.  Next: which
vanishing patterns force a Koszul drop of the required size, or
a direct description of the residual-`<= 8` locus.

### Koszul drop across structured families (claim-039)

Which structured families of 3-planes force the Koszul drop
(p=2 rank from 90 to <= 80 in every Koszul direction) that
residual rank <= 8 requires?  Seeded representatives X of 15
families, patterns (X,X,X) / (generic,X,X) / (generic,generic,X),
Koszul bound max over directions and p of ceil(rank/C(5,p)),
mod 1000003 (`verify_koszul_families.py` PASS; maximality at a
point is open on each family's parameter space):

- One special factor never suffices in this list: every
  (generic,generic,X) still has bound 9.
- Two special factors suffice only for strict-upper-triangular
  and fixed-image-line (bound 8).  The 3-dimensional commutative
  subalgebras (diagonal, circulant, polynomials in a nilpotent;
  identical tables) still give bound 9 for (generic,X,X): one
  Koszul direction stays at 90 while another drops to 78, so all
  three directions must be checked.
- Three special factors: bound 6 for the commutative
  subalgebras and fixed-image-line, 3 for strict-upper, but still
  9 for skew-symmetric (p=2 rank 84), upper-triangular-generic /
  two-rows / fixed-kernel (87), two-cols (84), and maximal 90
  for symmetric-generic, traceless-generic, det-tangent-generic,
  contains-E00-generic, zero-diagonal-generic.
- Coordinate triples (300 seeded samples): Koszul bound always
  <= 8; flattening bound 6 comes with Koszul bound 7 in 158/226
  samples, 8 in 27/226, 6 in 41/226.

Among structured families, residual rank <= 8 needs at least two
very special, aligned factors.  Status: VERIFIED_COMPUTATIONAL
(seeded representatives; openness remark by hand); not
Lean-formalised.  Does not exclude r = 22.  Next: a classification
of the residual-<=8 locus, or two-factor global components.

### Mixed pairs and alignment for the Koszul drop (claim-040)

Claim-039 tested equal special factors.  The mixed pattern
(generic, X, Y) over all 225 ordered pairs X, Y from the same 15
families (`verify_koszul_mixed_pairs.py` PASS, mod 1000003; the
whole table recomputed on a second draw of representatives gives
the identical hit set and identical p=2 ranks):

- Exactly 9 of 225 ordered pairs reach Koszul bound 8; the other
  216 give bound 9.  The hits: (strict-upper, strict-upper)
  p2 [60,71,71]; (strict-upper, fixed-image-line) [75,76,72];
  (fixed-image-line, Y) for Y in {skew, strict-upper,
  two-cols-generic, fixed-kernel-generic, zero-diag-generic},
  all p2 [80,72,78]; and (fixed-image-line, diag) and
  (fixed-image-line, fixed-image-line), p2 [70,60,78].  A
  fixed-image-line factor in the middle slot (cyclically after
  the generic factor) does most of the work: it needs only a
  mildly special third factor, while the reverse order reaches
  8 only for strict-upper.
- Orientation is chiral: cyclic rotations of
  (generic, fixed-image-line, skew) all give bound 8, the three
  reversals give bound 9 (one direction stays at 90).
- Alignment matters where families have moduli: a generic image
  line still pairs with skew to bound 8 but no longer with the
  coordinate diagonal (bound 9); strict-upper at a generic flag
  pairs with itself to 8, but against a differently flagged
  strict-upper gives 9.  Two special factors help only when
  aligned.

Status: VERIFIED_COMPUTATIONAL (seeded representatives, two
draws); not Lean-formalised.  Does not exclude r = 22.  Next: a
classification of the residual-<=8 locus with alignment data, or
two-factor global components.

### Why fixed-image-line in the middle works (claim-041)

Direction-by-direction p=2 Koszul ranks (wedge factor 0, 1, 2;
generic [90,90,90], bound 8 needs all <= 80;
`verify_koszul_direction_profile.py` PASS, mod 1000003, identical
on a second draw):

- One special factor in the middle, (generic, X, generic): almost
  every family drops nothing.  strict-upper drops all directions
  to 87; two-rows / two-cols / fixed-kernel drop one to 87.
  fixed-image-line is the outlier at [90,78,78]: it alone
  pre-drops two directions below 80, leaving only the
  wedge-over-predecessor direction at 90.  A generic image line
  {u v^T} in any slot behaves the same: bottleneck = wedge over
  the cyclically preceding factor, other two directions exactly
  78 with generic partners.
- So (generic, fixed-image-line, Y) has direction 2 = 78 for all
  16 families Y, direction 1 in {60,72,78}, and only direction 0
  in {70,80,90}: bound 8 is exactly "Y drops direction 0".
  Reverse order (generic, Y, fixed-image-line) instead bottlenecks
  on direction 1 (wedge over Y), stuck in [84,90] except
  strict-upper (76) and fixed-image-line (60) -- the chirality of
  claim-040 at direction level.
- The pre-drop is partner-independent computationally: fixed in
  the middle, directions 1 and 2 are <= 78 over all 16x16 family
  pairs and all 84x84 coordinate pairs (S, U) (maxima [90,78,78]
  and [84,78,78]).
- Structural input: the quotient by {u v^T} is
  K^3 (j-index) tensor K^3/span(v); contraction with a
  decomposable dual functional beta (x) phi, phi(v) = 0, is a sum
  of 3 rank-1 terms over the shared index i, so has rank <= 3
  (basis slices exactly 3).  Proving <= 78 from this
  tensor-product structure is open.

Status: VERIFIED_COMPUTATIONAL; not Lean-formalised.  Does not
exclude r = 22.  Next: prove the 78 bound from the quotient
structure, or classify the residual-<=8 locus.

### Where the 78 comes from (claim-042)

Decomposing the direction-1 p=2 Koszul map for a
fixed-image-line middle factor by k-multidegree
(B = J tensor K', J = K^3 the j-index, K' = K^2 for k = 1, 2;
`verify_koszul_78_decomposition.py` PASS, mod 1000003, 5 generic
draws identical, arbitrary random partners also exactly
[90, 78, 78]):

- Image dimensions: (3,0): 6, (2,1): 33, (1,2): 33, (0,3): 6;
  total 78, kernel 12.
- Extreme components are structural: omega in
  Lambda^2(J e_k) (3-dim) tensor the gamma-sector supported on
  rows {0, k} (3-dim) is a 9-dimensional domain mapping into
  the 6-dimensional extreme component, kernel exactly 3 on
  each side -- 6 of the 12 kernel dimensions for free.
- Each mixed component is hit by a cross-omega piece
  (image 27, full) and a pure-omega piece (image 9, full)
  overlapping in dimension exactly 3.  Naive counting gives
  6 + 36 + 36 + 6 = 84; the two overlaps of 3 are the whole
  remaining content of the 78 bound.  Proving
  dim(A cap B) >= 3 in each mixed component for arbitrary
  partners would prove rank <= 78 by this counting.
- The overlap is created by the quotient by S: with S = 0
  (A* = M_3 instead of M_3/S) the abstract pieces are disjoint
  (27 + 9 = 36, intersection 0).  An explicit 3-dimensional
  overlap family is not yet known.

Status: VERIFIED_COMPUTATIONAL; not Lean-formalised.  Does not
exclude r = 22.  Next: exhibit the overlap family, or classify
the residual-<=8 locus.

### Explicit overlap family: the 78 bound proved (claim-043)

The overlap family left open in claim-042 exists and is
parametrised by S itself.  Work in the (2,1) mixed component
V = (Lambda^2 J (x) J) (x) M_3/S (J = K^3, j-index;
omega_m = e_{m+1} wedge e_{m+2} cyclic), after normalising
the gamma sectors of U^perp so that sector k=1 has
r_{c,1} = e_c and sector k=2 has r_{c,2} = e_c.  Sector
dimensions 3+3 and these row maps being isomorphisms are
open conditions on U, witnessed computationally below.

- B (pure-omega piece) is spanned by
  b_{m,i} = omega_m (x) sum_j e_{j,2} (x) [E_{i,j}].
- For s in S, Phi(s) = sum_{m,i} s_{i,m} b_{m,i} lies in B
  by construction (B-coefficient matrix beta = s^T), and
  Phi(s) also lies in A (cross-omega piece): take
  cross-omega domain coefficients
  alpha_{j1,q,i} = -eps_{j1,q,m} s_{i,m}, m the third index
  (alpha = 0 if j1 = q; omega = e_{j1,1} wedge e_{q,2},
  gamma sector k=1 index i).  Its (omega_{m'}, q) component
  representative differs from Phi(s)'s representative
  s E_{m',q} by exactly -delta_{m',q} s -- a short case
  check in the entries of s -- which vanishes in M_3/S
  precisely because s in S.  This is why the quotient
  creates the overlap and S = 0 pieces are disjoint.
- Phi is injective on the open set where s |-> Phi(s) has
  rank 3 (it can fail only if S contains the rank-1 column
  matrices s E_{m,q}; witnessed injective below).  Hence
  dim(A cap B) >= 3, each mixed component has dimension
  <= 27 + 9 - 3 = 33, extremes <= 6 + 6, and the
  direction-1 p=2 Koszul rank is <= 78.  The (1,2)
  component is the same with k = 1, 2 swapped; direction 2
  is the cyclic permutation.
- The open conditions on (S, U) are nonempty (witness:
  `verify_koszul_78_overlap_family.py` PASS, identity on 20
  random s mod 1000003, dim A = 27, dim B = 9,
  dim(A+B) = 33, Phi rank 3, witness ranks [90, 78, 78]),
  and {rank <= 78} is Zariski closed in the Grassmannian
  product, so rank <= 78 in directions 1 and 2 for ALL
  partners S, U with the middle factor fixed-image-line.
  This proves claim-041/042's measured pre-drop from the
  quotient structure.

Status: PROVEN_INFORMAL (hand proof above, computational
verification of identity and witness); not Lean-formalised.
Does not exclude r = 22: direction 0 remains 90 for generic
partners.  Next: use the s-parametrisation on the remaining
direction (what structure on Y drops direction 0 to <= 80),
classify the residual-<=8 locus, or Lean-formalise.

### Direction-0 criterion: Y cap R != 0 (claim-044)

With the middle factor T fixed-image-line (matrices supported
in column 0), directions 1 and 2 are <= 78 for all partners
(claim-043), so bound 8 for (generic S, T, Y) is decided by
direction 0.  Let R = {matrices supported in rows 1 and 2}
and m(Y) = dim(Y cap R).  Measured
(`verify_koszul_direction0_criterion.py` PASS, mod 1000003):

- Direction-0 p=2 rank is 90 if m = 0, 80 if m = 1, 70 if
  m = 2 with dim(Y cap row_k) <= 1 for k = 1, 2.  Hence
  rank <= 80 iff Y cap R != 0, one Schubert condition.  This
  explains claim-040's list exactly: skew, two-cols,
  fixed-kernel and zero-diag-generic have m = 1; diag and
  fixed-image-line have m = 2 split 1+1; strict-upper has
  m = 1 (E12); every bound-9 family has m = 0.  For the 16
  families the full Koszul bound is 8 iff m >= 1.
- Concentrated intersections differ: m = 2 in one row gives
  64, m = 3 generic in R gives 57, split 2+1 gives 54, a
  full row gives 45 (84 coordinate Y census).
- Mechanism: direction 0 is (Psi, Psi) followed by
  id (x) rho, where Psi(alpha_j) = (sum_j [E_ij] wedge
  alpha_j)_i and rho = (rho_1, rho_2): K^6 -> M_3/Y,
  rho_k(e_i) = [E_ki].  Duality gives dim ker rho = m, so
  the direction-0 kernel is
  Im(Psi (+) Psi) cap (Lambda^3 A (x) ker rho); measured
  dimension 10m for m <= 2 non-concentrated, generic S.
  Proving that intersection dimension is open, and
  genericity of S is essential (S = diag, Y = generic:
  rank 84 with m = 0).

Status: VERIFIED_COMPUTATIONAL; not Lean-formalised.  Does
not exclude r = 22.  Next: prove the 10m intersection
dimension from Psi, or classify residual-<=8 triples
beyond the fixed-middle slice.

### Direction-0 kernel types (claim-045)

Refining claim-044's mechanism: with V = M_3/S,
phi_ij = [E_ij], Theta(omega_j) = (sum_j phi_ij ^ omega_j)_i,
direction 0 is (Theta, Theta) then id (x) rho, and
ker(direction 0) ~= Im(Theta (+) Theta) cap
(Lambda^3 V (x) ker rho).  Measured
(`verify_koszul_direction0_kernel_types.py` PASS,
mod 1000003, generic S):

- Theta is injective (rank 45/45).
- Slice lemma (measured): for every nonzero u in K^6,
  dim{Omega : Omega (x) u in Im(Theta (+) Theta)} = 10.
  So each relation in ker rho gives a 10-dimensional
  kernel slice: m >= 1 forces rank <= 80, m = 0 gives 90.
  Explicit construction of the slice is open; it is
  neither eta ^ Lambda^2 V (no such eta) nor Lambda^3 of
  a hyperplane (support dimension 0), both tested.
- Kernel dimension depends only on the type (m, a, b) of
  U = ker rho, a/b = dim(U cap each K^3 summand):
  m=1: 10; m=2: 20 non-concentrated, 26 concentrated;
  m=3: 33 generic, 36 split 2+1, 45 concentrated;
  m=4: 50/52/55; m=5: 70; m=6: 90 (random U, 3 draws
  per type).  Rank = 90 - f(m,a,b), recovering
  claim-044's 90/80/70/64/57/54/45.  One-summand slice
  dimensions g(p) = dim Im(Theta) cap (Lambda^3 V (x) W),
  dim W = p, are 0/10/26/45 for p = 0/1/2/3, so f is
  not 10m beyond m = 2 non-concentrated.

Status: VERIFIED_COMPUTATIONAL; not Lean-formalised.
Does not exclude r = 22.  Next: construct the
10-dimensional slice explicitly (the adjugate/det
candidate fails: duplicate-row determinants do not
vanish for anticommuting 1-form entries), or classify
residual-<=8 triples beyond the fixed-middle slice.

### Canonical direction-0 slice W (claim-046)

Claim-045's slice is better than dimension 10: it does
not depend on u.  Measured
(`verify_koszul_slice_canonical.py` PASS, mod 1000003,
generic S, coordinate + random u, both K^3 copies):

- Every slice {Omega : Omega (x) u in Im(Theta (+) Theta)},
  u != 0 in K^6, equals one canonical 10-dimensional
  subspace W of Lambda^3 V.  Equivalently
  W (x) K^6 subset Im(Theta (+) Theta) (60 of the 90
  image dimensions) and W = {Omega : Omega (x) K^3
  subset Im(Theta)}.  The direction-0 kernel therefore
  always contains W (x) ker rho (dimension 10m), and
  claim-045's excess f(m,a,b) - 10m is exactly the
  kernel part outside W (x) U.
- W lies in each row span span{phi_ij ^ eta : j, eta}
  (rank 19), but the three row spans intersect in
  17 dimensions, strictly more than W; each column
  span meets W in 9 dimensions.  W is not isotropic
  for the wedge pairing on Lambda^3 V.
- Genericity of S is essential: for diag and circulant
  S the slice dimension depends on u (11 vs 7, resp.
  7 vs 11); all tested Theta-rank-45 families have
  slice dimension 10.

Status: VERIFIED_COMPUTATIONAL; not Lean-formalised.
Does not exclude r = 22.  Next: construct W explicitly
from S (the row-span intersection, 17-dimensional, is
too big), or classify residual-<=8 triples beyond the
fixed-middle slice.

### Dual of the canonical slice (claim-047)

W has a dual description.  Let Theta^T be the
transposed-index map (eta_i) |-> (sum_i phi_ij ^ eta_i)_j
(same S, same V) and W^T its slice.  Measured
(`verify_koszul_slice_dual.py` PASS, mod 1000003):

- W^T is always contained in the wedge-annihilator
  W^perp in Lambda^3 V: Omega ^ Omega' = 0 for all
  Omega in W, Omega' in W^T.  This holds for all 16
  named families (W, W^T by the all-components
  condition) and random generic S.
- When Theta has full rank 45, dim W = dim W^T = 10
  and W^perp = W^T exactly.  The pairing on W has
  rank 8 with radical W cap W^T of dimension 2
  (generic S; the skew family is exceptional, with
  W = W^T Lagrangian).
- When Theta drops rank, dim W + dim W^T < 20 and
  the inclusion is strict by dimension count.

Dually to claim-046, W^T lies in every column span.
Status: VERIFIED_COMPUTATIONAL; not Lean-formalised.
Does not exclude r = 22.  Next: a structural proof of
W^T subset W^perp, an explicit construction of W, or
residual-<=8 classification beyond the fixed middle.

### Structural proof of the dual inclusion (claim-048)

The inclusion W^T subset W^perp of claim-047 now has a
structural proof (contributed in thread 8336, post >>86;
re-derived and checked here).  It uses neither
genericity of S nor any rank assumption, and works for
an arbitrary 3x3 matrix Phi = (phi_ij) of vectors in a
6-dimensional V.  Omega in W gives lifts alpha_ij with
sum_j phi_pj ^ alpha_ij = delta_pi Omega for all p, i;
Omega' in W^T gives lifts B_ij with
sum_i phi_iq ^ B_ij = delta_qj Omega' for all q, j.
Matrix associativity B^T (Phi A^T) = (B^T Phi) A^T at
entry (j, i) gives Omega ^ B_ij = Omega' ^ alpha_ij.
Wedging with phi_ij and summing over i, j, the two
sides are -3 Omega ^ Omega' and +3 Omega ^ Omega'
(the lifts collapse by the defining equations at
q = j resp. p = i), so 6 Omega ^ Omega' = 0 and
Omega ^ Omega' = 0 whenever 6 is invertible.  Equality
W^perp = W^T at Theta rank 45 follows by the
claim-047 dimension count.  Checked
(`verify_koszul_slice_dual_proof.py` PASS, mod 1000003):
inclusion for arbitrary random Phi (dims (10, 10)) and
degenerate Phi, and every proof step with explicit
lifts for generic S.  Status: PROVEN_INFORMAL; not
Lean-formalised.  Does not exclude r = 22.  Next: an
explicit construction of W, or residual-<=8
classification beyond the fixed middle.

### Structural proof of the degree-6 radical identities (claim-053)

The identities behind claim-051 now have a hand proof in
characteristic 0 (full text: `radical-degree6-proof.md` in this
directory, in Japanese with a beginner-facing introduction;
exact-arithmetic checks in
`verify_koszul_slice_radical_proof.py`, PASS on 15 examples
including degenerate inputs):

- Signed complementary minors `C_Phi(x,y,z)` (sign of the
  9-position ordering times the bracket of the complementary
  six positions) satisfy `sum_z C_Phi(x,y,z) phi_z = 0` by
  cofactor expansion of a determinant with a repeated row.
- Writing `6 Omega_D` as a sum `A_pi` over the six column
  permutations, transposition sends `A_pi` to
  `-sgn(pi) A_{pi^{-1}}`; in `Omega_D + Omega_E` only the
  three transpositions survive, and each vanishes by the
  cofactor identity summed over its fixed position. Hence
  `Omega_D = -Omega_E` for arbitrary `Phi`.
- `D_J wedge E_L = 0` for all `J, L`: the row generating
  vectors `v_i(t)` and column generating vectors `w_j(s)`
  obey `sum_i s_i v_i(t) = sum_j t_j w_j(s)`, one linear
  relation among six vectors in the 6-dimensional `V`, so
  their wedge vanishes; comparing coefficients gives the
  claim. Hence `(G c)_J = vol(D_J wedge Omega_D) =
  -vol(D_J wedge Omega_E) = 0`.
- Therefore `rank G <= 8` for every `Phi` (alternating
  10x10 matrix with a generically nonzero kernel vector,
  so rank <= 9 over the function field and <= 8 by parity;
  all 9-minors vanish identically), answering the a priori
  rank question left open in claim-050. An explicit witness
  has `c_012 = -1`, `c_222 = 1`,
  `Omega_D = 7e013 - e034 - e125` and an 8x8 principal
  minor `5308416`, so `rank G = 8` generically and the
  radical is 2-dimensional there, one direction being the
  degree-6 line.

Status: PROVEN_INFORMAL (relayed hand proof, independently
checked); not Lean-formalised. Does not exclude r = 22.
Next: the second radical direction (degree 18, a
higher-irrep degree-12 sector, or the degree-24 Pfaffian
formula), or Lean formalisation of this proof.

### Hessian formula for the second radical direction (claim-057)

The degree-18 formula of claim-054/055 has a closed form.
Let `F(X) = sum_J c_J X^J` be the ternary cubic whose
coefficients are the degree-6 radical formula
(claim-051/053), and let `H(X) = det(d^2 F / dX_i dX_j)` be
its Hessian determinant, `H = sum_J h_J X^J`. Then
`G h = 0`, `Omega_18 = sum_J h_J D_J` lies in the radical,
`Omega_18,D = -Omega_18,E`, and `h` is generically
independent of `c` (witness `F = -X0X1X2 + X2^3`,
`H = -2X0X1X2 - 6X2^3`).

Mechanism: with `m_J` the product of multiplicity factorials
of `J`, the Gram matrix has the generating identity

    sum_{I,J} G_IJ/(m_I m_J) X^I Y^J = -F(X x Y),

by cofactor expansion of the determinant of the six row
generating vectors `v_i(X), v_i(Y)`: each row must contribute
two distinct columns, the missed column per row forms a
transversal, and the column pair contributes a component of
`X x Y`. Hence `G c = 0` and `G h = 0` reduce to polynomial
identities for an arbitrary ternary cubic `F`, verified
exactly in its 10 generic coefficients
(`verify_koszul_slice_radical_hessian.py`, no sampling; the
generating identity, `G h = 0` and the transpose identity
also checked on exact integer examples). The GL covariance
`Omega_18 -> (det A det B)^7 Omega_18` of claim-056 follows
from `F -> (det A)^2 (det B)^3 F(B^{-1} X)` and the Hessian
transformation law.

Status: PROVEN_INFORMAL (relayed construction, independently
re-derived and checked); not Lean-formalised. Does not
exclude r = 22.

### Bridge: 570-term formula = Hessian/24 mod degree-6 line (claim-058)

The coefficientwise match left open above is now checked
exactly. On 10 integer `Phi` samples, with `c18` the
570-term coefficient vector of claim-055, `c` the degree-6
vector and `h` the Hessian coefficients,

    c18 - h/24 = beta(Phi) * c        componentwise,

for a degree-12 scalar `beta(Phi)` (samples `-57192`,
`30189/4`, `-160736/3`, `-31813`, `265103/12`, `-25932`,
`5880`, `449858/3`, `-624`, `-547543/4`). Equivalently
`Omega_18(claim-055) = Omega_hessian/24 + beta * Omega_6`:
modulo the first radical direction the sparse formula is
exactly the Hessian formula scaled by the universal constant
`1/24`. The two are not competing degree-18 formulas.
`beta(Phi)` is not identified in closed form; a polynomial
in `c` alone would need degree 2 in the cubic coefficients,
where no nonzero `SL_3` invariant exists (the invariant ring
is generated in degrees 4 and 6), so `beta` sees more of
`Phi` than `F` does, at least polynomially.

Status: VERIFIED_COMPUTATIONAL
(`verify_koszul_slice_radical_hessian_bridge.py` PASS, exact
rational arithmetic); not Lean-formalised. Does not exclude
r = 22.

### Closed form for beta(Phi) (claim-059)

The degree-12 scalar `beta(Phi)` of claim-058 is a balanced
quadratic polynomial in the 84 6-brackets: row and column
weight `(4,4,4)`, invariant under row/column permutations,
symmetric under transpose.  The 93 balanced bracket pairs
form 6 orbits under `S3 x S3` plus transpose (sizes
18, 36, 18, 6, 9, 6; the size-9 orbit is sign-inconsistent,
so its orbit sum vanishes).  The five remaining orbit sums
`O0, O1, O2, O3, O5` (representatives in the script) span a
4-dimensional space with the single syzygy `O0 + O1 = 3*O5`,
and

    beta = O0/3 + O2/6 - O3/12 - O5/6,

equivalently `-O1/3 + O2/6 - O3/12 + 5*O5/6`.  So `beta` is
an explicit degree-12 bracket invariant of GL weight
`(det A det B)^4`, as the quotient of the `(det A det B)^7`
and `^3` radical formulas requires; it is not a polynomial
in the cubic `F` alone (claim-058), but it is a short
bracket formula in `Phi`.

Status: VERIFIED_COMPUTATIONAL
(`verify_koszul_slice_radical_beta.py` PASS, exact rational
arithmetic on 15 integer `Phi`); sampled verification, not a
structural proof; not Lean-formalised.  Does not exclude
r = 22.  Next: residual-<=8 classification, or Lean
formalisation of the Hessian/radical formulas.

### Beta covariance and vanishing locus (claim-060)

The ansatz behind claim-059 imposed only weight `(4,4,4)`,
`S3 x S3` invariance and transpose symmetry.  Exact rational
checks confirm the full law `beta(Phi') = (det A det B)^4
beta(Phi)` for `Phi'_{ij} = sum A_ik B_jl Phi_kl`, and
`beta(Phi^T) = beta(Phi)`: `beta` is a genuine `GL_3 x GL_3`
relative invariant of weight `det^4`.  Sampled vanishing:
`beta = 0` on zero-row and additive `Phi_ij = u_i + w_j`
(the families where both radical Omegas vanish, claim-056),
but `beta` is generally nonzero on symmetric `Phi`, where
`c6 = 0`; there the bridge identity is vacuous and `beta`
carries no radical information.  So `beta`'s vanishing locus
differs from that of `Omega_6`.

Status: VERIFIED_COMPUTATIONAL
(`verify_koszul_slice_radical_beta_covariance.py` PASS, exact
rational arithmetic, 6 `(Phi,A,B)` and 4 samples per family);
sampled verification, not a structural proof; not
Lean-formalised.  Does not exclude r = 22.  Next:
residual-<=8 classification, or Lean formalisation of the
Hessian/radical formulas.

### Determinant form of F (claim-061)

With `phi_i(s) = sum_j s_j phi_ij`, the degree-6 cubic has
the closed form `F(s x t) = det[phi_0(s), phi_0(t),
phi_1(s), phi_1(t), phi_2(s), phi_2(t)]`: expanding
multilinearly, the choices `(j,k)` and `(k,j)` in row `i`
pair to `(s_j t_k - s_k t_j) = (-1)^l (s x t)_l` for the
remaining column `l`, recovering `c_J` of claim-051.
Relayed from a board collaborator, independently
re-derived and checked.  Structural consequences:
symmetric `Phi` (relation `sum_i (s_i phi_i(t) -
t_i phi_i(s)) = 0`), additive `Phi_ij = u_i + w_j` (six
vectors in `span{u_0,u_1,u_2,w(s),w(t)}`), and zero-row
`Phi` all have `F = c = h = 0` -- stronger than the
sampled Omega vanishing of claim-056, and consistent with
`beta != 0` on symmetric `Phi` (claim-060) since `beta`
is not recoverable from `F/c/h` there.  A zero column
`j0` forces `F = c X_{j0}^3`, `h = 0`, `Omega_6 = 0`,
with `c` possibly nonzero.  Covariance is structural:
`F_{Phi'}(X) = (det A)^2 (det B)^3 F_Phi(B^{-1} X)`, and
the Hessian cubic transforms by `(det A)^6 (det B)^7`.

Status: PROVEN_INFORMAL
(`verify_koszul_slice_radical_determinant_form.py` PASS,
exact arithmetic); not Lean-formalised.  Does not exclude
r = 22.  Next: residual-<=8 classification, or Lean
formalisation of the determinant/Hessian formulas.
