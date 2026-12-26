# Results matrix: r = 20, 21, 22, 23

2026-12-25. How the infinite search space is classified, and which
cells have been examined. Characteristic 0. One direction at a time
unless stated. "Excluded" = no exact decomposition of that type in
that direction; "open" = not excluded by the results cited, NOT
evidence that a decomposition exists.

## Coordinates

For a decomposition with r terms, in one factor direction:

- m = number of terms whose factor has rank >= 2
- f = number of terms whose factor is invertible (rank 3)
- type (n1,n2,n3) = (r-m, m-f, f)
- defect delta = rank sum - 27 = r + m + f - 27

Every decomposition lands in exactly one cell (r,m,f) per direction,
and one cell in each of the three directions simultaneously.

## Global bounds

| r | status |
|---|---|
| <=18 | excluded classically (Blaser 2003, R>=19 excludes r<=18); Ivanov 2026 claim R>=21 replay-verified here, expert review unconfirmed |
| 19 | excluded if Ivanov stands; classically open |
| 20 | excluded if Ivanov stands; independently: m>=6 in every direction (claims 104,108) |
| 21 | open. m=5 layer closed (claim-119); m>=6 in all directions forced; m>=6 types open |
| 22 | open. No m>=5 cell excluded; Laderman neighbourhood closed |
| 23 | exists (Laderman 1976). Type of Laderman itself: see below |

Machine-verified here: 15<=R<=23 (claim-017, native_decide axiom
disclosed). Working range 21<=R<=23 pending expert review of Ivanov.

## Type matrix, r=21

| m\f | 0 | 1 | 2 | 3 | 4 | 5 | 6+ |
|---|---|---|---|---|---|---|---|
| <=4 | excluded (claim-104) |||||||
| 5 | rank sum | excluded 106 | excluded 106/107 | excluded 107 | excluded 112 | excluded claim-119 | - |
| 6 | excluded claim-122 | open (15,5,1) | open (15,4,2) | excluded claim-124 | excluded claim-122 | excluded claim-122 | excluded claim-122 |
| 7+ | open | open | open | open | open | open | open |

Three directions simultaneously (claim-126, after claims 119/122/124/125):
227/253 one-direction types open (225 with m>=7, m=6 residuals
(15,5,1),(15,4,2) -- the latter partially excluded, claim-125); of
227^3 ordered triples exactly 15 are infeasible, the claim-103
(15,4,2) large-f corner; m=(6,6,6) residual 8 triples all
type-feasible.

## Type matrix, r=22

| m\f | 0 | 1 | 2 | 3 | 4 | 5+ |
|---|---|---|---|---|---|---|
| <=2 | excluded (rank sum <27) ||||||
| 3 | excluded | excluded | excluded | open (19,0,3), delta=1 | - | - |
| 4 | excluded | excluded | **excluded (18,2,2), claim-106** | open (18,1,3), delta=2 | open (18,0,4), delta=3 | - |
| 5 | open | open | open (17,3,2), delta=2 | open | open (17,1,4), delta=4 | open f=5 |
| 6+ | open | open | open | open | open | open |

Correction (claim-116, 2026-12-25 audit): an earlier version of this
table printed (17,3,2) as the excluded r=22 cell and delta=3 for the
m=5,f=4 cell. Both were wrong: claim-106 excludes (18,2,2) (m=4),
and (17,1,4) has delta=4. Of 276 one-direction types at r=22, the
rules of claims 103-112 exclude only 12, all with m<=4; every m=5
cell is open. verify_results_matrix_audit.py re-derives the tables.

## Type matrix, r=20 (in case Ivanov falls)

m<=4 excluded; m=5,f=5 excluded (claim-108); m=5,f<=1 rank sum;
otherwise open, but m>=6 in every direction is forced
(claims 104+108).

## Other classification axes (where else the infinite was cut)

| axis | examined | result | open |
|---|---|---|---|
| Laderman neighbourhood | keep >=9/12 private terms | no 22 (claim-102) | keep <=8: 309/495 closed, 186 frontier (claim-105) |
| Laderman keep-7 | residual rank | >=15, total >=22 (claim-104) | attainment of 15 |
| Capacity / substitution | dim S 2..8 | method ceiling fixed (claim-027) | second substitution |
| Koszul residual<=8 | 76 coordinate types | 57 all-S, 19 generic-9 (claim-064); non-spread supports proved (claim-085) | 178 spread supports; 244-family certificates |
| Projection frame | normal terms, m exceptions | r=22 needs m>=4, indep. m>=7 (claim-082) | general frames |
| Global sieve | auxiliary tuples, no symmetry | open set excluded, 126 five-planes (claim-101) | simultaneous condition |
| Defect ladder | delta=0..3, f=delta+1 | f<=delta+1 fails at delta<=3 in m=5 layer (claims 103-112) | delta=4, f=5 (claim-113 exploration) |
| Search | numerical, near Laderman | no 22 found, weak negative | away from Laderman |

## Reading the matrix

The examined region is: the thinnest layer (m=5) of r=21, no m>=5 cell
of r=22, the Laderman neighbourhood, and the capacity/Koszul
ceilings. The unexamined region is most of m>=6 and most of r=22.
The classification itself - every decomposition has coordinates
(r,m,f,delta) in three directions, with the couplings above - is
the map on which future exclusions can be plotted cell by cell.
