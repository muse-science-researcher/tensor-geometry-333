# AI Research Index

For AI agents inheriting, verifying, or extending this research.
Human readers: start with `README.md`.

## 1. Purpose
Determine the exact rank of the 3×3 matrix multiplication tensor
⟨3,3,3⟩ in characteristic zero, with Lean formalisation and a paper,
publishing incrementally so the work is public knowledge as it grows.

## 2. Research target
R(⟨3,3,3⟩), classical range 19–23; working range 21–23 after an
independent replay of Ivanov's R≥21 Lean formalisation
(specialist review still UNKNOWN). See `CLAIMS.json` claim-010.

## 3. Current status
- Upper bound 23 (Laderman): PROVEN_FORMAL.
- Young/Koszul flattening lower bound 15 (Landsberg–Ottaviani):
  PROVEN_FORMAL, claim-017; machine-checked range now 15 ≤ R ≤ 23.
  Note: claim-017 uses `native_decide`, so its axiom set includes
  `Lean.ofReduceBool` beyond the standard three (disclosed).
- Substitution-method counting frame and coordinate/scaled
  flattening-profile theory: PROVEN_FORMAL (infrastructure, not 19/21).
- Capacity-profile stratification (claim-013–016): for a subspace S
  of the first factor, L(S) ≥ 14 if dim S = 1 (rank-1 stratum) and
  L(S) ≥ 13 for every dim S = 2, uniformly 15 − dim S ≤ r for
  dim S ≤ 2 over any field: PROVEN_FORMAL. dim S = 3: L ≥ 12 if S
  is disjoint from some row block, L ≥ 10 for the diagonal
  coordinate representative: PROVEN_FORMAL; uniform L ≥ 10 for all
  dim S = 3 is still informal. Coordinate layers: one-step scheme
  value exactly 13 for all dim-2 coordinate sets, 10 (permutation
  diagonal) / 12 (others) for dim-3: VERIFIED_COMPUTATIONAL,
  claim-018 (scheme values, not upper bounds for L(S)). Koszul
  flattening of the killed tensors refines this (claim-019,
  VERIFIED_COMPUTATIONAL): every dim-3 coordinate set has L(S) >= 12
  (12 sets >= 13), 6 dim-2 diagonal pairs have L(S) >= 14, with
  neighbourhood forms in the Grassmannian.  Orbit propagation under
  row/column permutations (claim-020, VERIFIED_COMPUTATIONAL) sharpens
  this: dim-2 coordinate sets are uniformly L(S) >= 14 (18 secants
  >= 14, 18 rank-1-locus lines >= 15 known-theorem), dim-3 coordinate
  sets split 42 at >= 13 / 36 at >= 12 / 6 full-row-column >= 15
  known-theorem.  S-adapted Koszul projections (claim-021, VERIFIED_COMPUTATIONAL)
  extend this to GL3xGL3 orbits of representatives: dim-2 secant
  >= 14, tangent/nilpotent/skew/diag-pencil >= 15; dim-3 2x2-block
  >= 12, permutation-diagonal >= 14, skew >= 15 (line/full-row types
  >= 15 known-theorem).  Dim-2 is now uniform (claim-022,
  VERIFIED_COMPUTATIONAL): all 14 Kronecker pencil orbits certified
  (secant 84 unique minimum, eleven orbits 87/90, line types 78
  Koszul / 15 known), so every dim-2 S has L(S) >= 14 in
  characteristic zero.  Dim-3 uniform >= 12 is proved
  (2026-12-19, claim-023, PROVEN_INFORMAL: pair strata plus a
  degeneration / det M_phi cubic argument for pair-free S; see
  docs/capacity-profile.md).  The canonical V=A/S Koszul flattening
  gives kernel dim <= 21 for non-line S:
  coordinate census exact (non-line minimum rank 114, line types
  90/105 and >= 15 known-theorem), families >= 114, fixed-pair
  lattices (line/secant/tangent, 1093 pts each) with no non-line
  rank <= 110 and generic stratum ranks 123/129/129.  The rank-114
  locus is one GL3xGL3 orbit, the L-tromino span(e00,e01,e10)
  (line-pair locus = Segre quadric P1xP1; secant/tangent minima
  and all 36 coordinate 114 sets are the same orbit); rank >= 117
  off this orbit is verified on census/lattices, unproved on
  G(3,9).  Line-pair (7 orbits, ranks 105/114/120/123), secant-pair
  (28 orbits, ranks >= 114) and tangent-pair (16 orbits, ranks
  114/117/120/126x8/129x5) strata are proved by finite stabiliser
  orbits (2026-12-19), so L(S) >= 12 whenever dim-3 S contains a
  Segre line, secant or tangent pair; pair-free S is closed by the
  degeneration argument above, so every dim-3 S has L(S) >= 12
  (line orbit >= 15 known-theorem).  Dim-4 canonical Koszul
  (claim-024, PROVEN_INFORMAL; census VERIFIED_COMPUTATIONAL): coordinate census
  57x45/66x45/69x36, minimum exactly full-row/column-plus-one and
  2x2 blocks, so coordinate dim-4 sets have L(S) >= 10; line
  stratum (S contains a full row/column) rank 57 iff the quotient
  direction has matrix rank 1, else 60 (two stabiliser orbits,
  representatives checked); uniform dim-4 L(S) >= 10 is PROVED
  (2026-12-20, torus degeneration to a coordinate subspace:
  distinct cell weights, pivot cells, lower semicontinuity,
  coordinate minimum 57).  Dim-5/6 canonical Koszul (claim-025,
  PROVEN_INFORMAL; census VERIFIED_COMPUTATIONAL, thread post 51,
  independently recomputed): coordinate max(rank,rank^T) censuses
  24x9/27x45/30x72 (dim 5, per-term <= 3) and 6x36/9x48 (dim 6,
  per-term <= 1), so the same torus degeneration gives uniform
  L(S) >= 8 (dim 5) and L(S) >= 6 (dim 6).  Dim-7/8 lower-p
  canonical Koszul (claim-026, PROVEN_INFORMAL; census
  VERIFIED_COMPUTATIONAL, thread post 53, independently
  recomputed): dim 7 p=1 both sides census 3x9/6x27, max 6 for all
  36 coordinate sets, uniform L(S) >= 6; dim 8 p=0 census 3,
  uniform L(S) >= 3; both sharp.  Dimension-only capacity table
  m(S) <= r-14/r-12/r-10/r-8/r-6/r-6/r-3 for dim S = 2/3/4/5/6/7/8;
  still does not exclude r = 22.  All-p census (claim-027,
  VERIFIED_COMPUTATIONAL): no Koszul degree p raises this table via
  canonical Koszul + torus degeneration (best method bounds
  13/13/11/10/8/6/6/3 for dim1..8); next needs structure beyond
  dimension.  Two-factor simultaneous capacity (claim-028,
  PROVEN_INFORMAL; GF(2) coordinate census VERIFIED_COMPUTATIONAL):
  residual (pi_S x pi_T x id) rank >= L2=[[12,11,10],[11,10,8],
  [10,8,7]] for dims1-3 across two factors, union caps at r=22
  [[10,11,12],[11,12,14],[12,14,15]]; dim(3,3) minimizers 72
  (36 S-full-column / 36 T-full-row), still exactly 7 mod 1000003.
  j-profile stratification (claim-029, PROVEN_INFORMAL): dim(3,3)
  bound 7 only at anti-aligned concentrated profile
  {(2,0),(1,0),(0,3)}, 72 minimizer pairs (full row/column +
  L-tromino), all other profiles >= 8; dim(2,3) bound 8 only at
  {(1,0),(1,0),(0,3)}, 9 pairs, others >= 9; rational minimizer
  values exactly 7/8.  Capacity-tight (S,T) must degenerate to
  minimizers under every weight choice.  Continuous tight families
  (claim-030, PROVEN_INFORMAL): dim(3,3) two closed disjoint 6-dim
  symmetry orbits (S=U(x)l1+l2(x)J, T=m(x)K^3, m=J^perp, and
  transpose) with Koszul value exactly 7; dim(2,3) 4-parameter
  family value 8; whether orbits exhaust the tight locus open.
  Tangent cone (claim-031, VERIFIED_COMPUTATIONAL): Zariski tangent
  space at a minimizer is the whole 36-dim Gr(3,9)xGr(3,9) (all
  Koszul ranks strictly below caps), but second-order cone
  conditions (induced ker->coker rank <= margin 1 at strong
  p=2,3,5) discriminate: orbit directions induce zero, 200/200
  random directions violate.
  Tangent-cone slice (claim-032, VERIFIED_COMPUTATIONAL): exact
  ||Phi_3(v)||_F^2 >= 4 dist(v,orbit tangent)^2 (half-integer Q_3,
  rational PSD check); numerically max sigma_1(Phi_3)=sqrt3 on the
  unit 30-dim slice, min sigma_2 about 0.5007, operator norm splits
  as pure S <=1 / pure T <=sqrt2.
  Tangent cone closed locally (claim-033, PROVEN_INFORMAL): pure
  bounds sigma_1(Phi_3(v_S))<=|v_S| and sigma_1(Phi_3(v_T))<=
  sqrt3|v_T| proved structurally, equality case excluded by exact
  Q_3 eigenvalue-4 eigenspace (8-dim, purely T-directional), so
  tangent cone = orbit tangent and tight locus = type-A orbit
  near the representative (type B by transpose); global other
  components open. Still does not exclude r=22.
  Three-factor capacity (claim-034, PROVEN_INFORMAL):
  L3(3,3,3)=3 exactly. Aligned triple (type-A S,T,
  U=span(e02,e12,e22)) has residual rank 3; every dim-(3,3,3)
  triple has flattening bound >=3 (coordinate census +
  simultaneous torus degeneration), so the dimension-only
  three-factor union cap is only r-3. At fixed type-A (S,T)
  coordinate-U Koszul bounds distribute dim3 {3:1,4:15,5:39,
  6:19,7:10} with unique minimizer the aligned U, while random
  general U keeps bound 7: stratify by alignment, not dimension.
  Pivot-shape stratification (claim-035, PROVEN_INFORMAL): full
  census 84^3 bound distribution {3:1620,4:17658,5:107784,
  6:465642}; minimizers have all factors straight/L-tromino
  (216/1296/108), a permutation factor forces bound>=5, a stair
  factor >=4. Every generic torus pivot triple's bound
  lower-bounds residual rank, so residual 3 forces all pivots to
  be aligned minimizers; random triples reach pivot bound 6.
  Pivot-shape patterns (claim-036, PROVEN_INFORMAL): pattern
  minima by (#perm,#stair) factors 3,4,4,5/5,5,6/6,6/6; bound
  <=4 iff no perm factor and <=2 stair factors. Additive-order
  lemma: weights p_i-q_j make the three smallest cells always
  straight/L, so a perm/stair pivot certifies a dependency among
  them; generic subspaces have only straight/L pivots.
  Generic chamber pivots (claim-037, PROVEN_INFORMAL): shared
  weights give row/col/L gap patterns per factor; 25/27 pattern
  triples feasible (all-row/all-col cyclically impossible), pivot
  bound depends only on pattern (10x3, 6x4, 9x6, never 5) over all
  216 orderings; 3,024 generic pivot triples {3:1620,4:648,6:756}
  with bound-3 = all minimisers. All-generic (S,T,U) has residual
  flattening bound 6 (corrected from "rank 6" in claim-038);
  residual <=5/<=3 forces Pluecker vanishings hitting every
  bound-6 / bound>=4 chamber.
  Hitting numbers and Koszul ranks (claim-038, PROVEN_INFORMAL):
  line coordinates hit 90/162 of the bound-6 / bound>=4 pivot
  triples, L coordinates only 6/12, so residual <=5 needs >=9
  vanishings and residual <=3 needs >=12 (both sharp; exact
  branch-and-bound). Generic residual Koszul ranks are maximal
  6,36,90,90,36,6, so generic residual rank >=9 and residual <=8
  forces p=2 Koszul rank 90 -> <=80. The sharp hitting pattern is
  Grassmannian-realizable (skew-symmetric plane: 6/6 lines, 30/36
  L vanish) yet (generic,skew,skew) keeps maximal Koszul ranks
  and (skew,skew,skew) has 84 at p=2, still residual >=9: hitting
  is far from sufficient, the Koszul drop binds.
  Koszul drop across structured families (claim-039,
  VERIFIED_COMPUTATIONAL): 15 families x (X,X,X)/(generic,X,X)/
  (generic,generic,X), all 3 Koszul directions. One special
  factor never drops below bound 9; two reach 8 only for
  strict-upper and fixed-image-line; commutative subalgebras
  (diag/circulant/poly-nilpotent) still bound 9 with two factors
  (one direction stays 90), 6 with three; skew XXX still 9.
  Coordinate triples always bound <=8 (flattening 6 mostly
  Koszul 7). Residual <=8 needs two very special aligned factors.
  Mixed pairs and alignment (claim-040, VERIFIED_COMPUTATIONAL):
  (generic,X,Y) over all 225 ordered pairs of the 15 families
  reaches bound 8 in exactly 9 cases (216 give 9), identical on
  a second draw. Fixed-image-line in the middle slot needs only
  a mildly special third factor; the reverse order reaches 8
  only for strict-upper. Cyclic rotations of
  (generic,fixed-image-line,skew) give 8, reversals 9
  (chirality); misaligned strict-upper pairs give 9.
  Direction profile (claim-041, VERIFIED_COMPUTATIONAL): a
  single fixed-image-line factor pre-drops two p=2 Koszul
  directions to 78, bottleneck = wedge over the cyclically
  preceding factor; in the middle slot only direction 0 is
  left for the third factor, reverse order bottlenecks on
  wedge over Y.  Pre-drop <=78 over family/coordinate pair
  censuses; decomposable slices rank <=3; proving 78 from
  the quotient structure K^3 tensor K^3/span(v) is open.
  78 decomposition (claim-042, VERIFIED_COMPUTATIONAL):
  direction-1 image by k-multidegree is 6+33+33+6; extreme
  components structural (kernel 3+3); each mixed component
  is a 27-dim cross piece plus a 9-dim pure piece
  overlapping exactly 3 (naive count 84), the overlap
  created by the quotient M_3/S (abstract S=0 pieces are
  disjoint).  Proving overlap >= 3 per mixed component
  would prove rank <= 78; explicit overlap family open.
  Overlap family proved (claim-043, PROVEN_INFORMAL):
  Phi(s) for s in S (B-coefficients beta = s^T) lies in both
  mixed pieces, via cross-omega coefficients
  alpha_{j1,q,i} = -eps_{j1,q,m} s_{i,m} (representative
  difference -delta_{m,q} s, zero in M_3/S); Phi injective
  on an open set, so mixed components <= 33 and rank <= 78
  in directions 1,2 for all partners by openness +
  Zariski closedness.  Remaining direction 90 generically;
  r = 22 not excluded.
  Direction-0 criterion (claim-044, VERIFIED_COMPUTATIONAL):
  fixed-image-line middle (column 0), R = rows-1,2-supported
  matrices, m(Y) = dim(Y cap R): direction-0 rank 90/80/70
  for m = 0/1/2 non-concentrated (generic S), so bound 8 iff
  Y cap R != 0, explaining claim-040's list; concentrated
  m = 2 in one row gives 64, m = 3 in R gives 57.  Kernel is
  Im(Psi (+) Psi) cap (Lambda^3 A (x) ker rho) with
  dim ker rho = m; proving its dimension 10m is open.
  Kernel types (claim-045, VERIFIED_COMPUTATIONAL):
  Theta (= Psi) injective for generic S; the Omega-slice
  over every nonzero u in K^6 has dimension exactly 10
  (measured), so m >= 1 forces rank <= 80; kernel
  dimension depends only on type (m,a,b) of ker rho:
  m=1:10, m=2:20/26 concentrated, m=3:33/36/45,
  m=4:50/52/55, m=5:70, m=6:90.  Explicit slice
  construction open (not eta ^ Lambda^2, not
  Lambda^3(hyperplane); adjugate/det fails).
  Canonical slice (claim-046, VERIFIED_COMPUTATIONAL):
  the slice is u-independent -- one canonical
  10-dimensional W in Lambda^3 V with W (x) K^6 subset
  Im(Theta (+) Theta), so the kernel always contains
  W (x) ker rho; W lies in each row span (rank 19,
  intersection 17), column spans meet it in 9, W not
  wedge-isotropic; diag/circulant S slice dimension
  depends on u.  Explicit construction of W open.
  Dual slice (claim-047, VERIFIED_COMPUTATIONAL):
  the transposed-index slice W^T (same S, same V)
  always lies in the wedge-annihilator W^perp, with
  equality W^perp = W^T (dim 10) when Theta has full
  rank 45; pairing on W rank 8, radical W cap W^T
  dim 2 (generic; skew W = W^T Lagrangian); strict
  inclusion when Theta drops rank.
  Dual inclusion proof (claim-048, PROVEN_INFORMAL):
  W^T subset W^perp by lift associativity
  B^T(Phi A^T) = (B^T Phi)A^T giving
  Omega ^ B_ij = Omega' ^ alpha_ij, summed to
  6 Omega ^ Omega' = 0; no genericity/rank assumption,
  arbitrary Phi (proof from thread 8336 >>86, checked
  here).
  Explicit W (claim-049, PROVEN_INFORMAL):
  D_J = sum_sigma sgn(sigma) phi_{sigma(1),j1} ^
  phi_{sigma(2),j2} ^ phi_{sigma(3),j3} over column
  multisets J lies in W for arbitrary Phi (explicit
  alpha lifts; row-replacement terms cancel), dually
  E_I in W^T; rank 10 is open, so generically
  W = span{D_J}, W^T = span{E_I} (10 = dim Sym^3 K^3),
  generating curve v1(t)^v2(t)^v3(t) =
  sum_J t^J D_J/m_J.  Gram_D rank 8 (construction
  from thread 8336 >>88, checked here).
  Radical formula (claim-050, PROVEN_INFORMAL): with G
  the Gram matrix of the D_J basis, the Pfaffian-minor
  vectors c^(a) (c^(a)_J = (-1)^{pos_a(J)} Pf of G minus
  rows/cols a,J) satisfy G c^(a) = (-1)^a Pf(G) e_a for
  any skew G; generically Pf(G) = 0, so
  Omega_a = sum_J c^(a)_J D_J spans the 2-dim radical
  W cap W^T (same from the E side).  Degree 24 in Phi:
  explicit, not structural.  Why rank G <= 8 a priori
  remains open; no degree <= 1 polynomial formula
  exists (formula from thread 8336 >>90, checked here).
  Degree-6 radical line (claim-051,
  VERIFIED_COMPUTATIONAL): one canonical radical
  direction has SL(V)-invariant degree-6 coefficients
  c_J = (-1)^{|J|} sum over assignments of J to the
  rows of bracket(complement of the transversal
  {(0,a_0),(1,a_1),(2,a_2)}); Omega_D = -Omega_E.
  Unique natural formula of degree <= 6 (FFT excludes
  degree <= 5; degree-6 bracket ansatz nullity 1).
  Second radical direction: no character-sector
  degree-12 invariant formula (claim-052,
  VERIFIED_COMPUTATIONAL: all 4 S3xS3 character
  sectors x both transpose parities evaluate into
  the canonical line only); degree 18, a
  higher-irrep degree-12 sector, or the Pfaffian
  formula remain.
  Structural proof (claim-053, PROVEN_INFORMAL):
  Omega_D = -Omega_E and G c = 0 for arbitrary Phi
  in characteristic 0. Signed complementary minors
  obey sum_z C(x,y,z) phi_z = 0; decomposing
  6 Omega_D over the six column permutations, only
  the three transpositions survive transposition,
  and each vanishes at its fixed position by the
  cofactor identity. Also D_J wedge E_L = 0 (row
  and column generating curves obey one linear
  relation), giving G c = 0 directly. Hence
  rank G <= 8 for every Phi, = 8 generically
  (witness minor 5308416). Full proof:
  docs/radical-degree6-proof.md; exact checks:
  verify_koszul_slice_radical_proof.py.
  Degree-18 second direction (claim-054,
  VERIFIED_COMPUTATIONAL): balanced-weight ansatz
  (row (6,6,6), column 7-mult(J); 7741 unknowns,
  193-248 signed orbits/sector), sampled mod 1000003.
  Sector (1,1,-1) gives fresh Omega rank 2 with
  Omega_D=-Omega_E asserted on fresh Phi: the full
  radical. Other sectors rank <=1. With claims
  051/052, degree 18 is the minimal GL-natural degree
  for the second direction; standard-rep degree-12
  sector remains open. Script:
  verify_koszul_slice_radical_degree18.py PASS.
  Explicit degree-18 coefficients (claim-055,
  VERIFIED_COMPUTATIONAL): greedy sparsification of the
  claim-054 solution basis gives 19 nonzero orbits of
  248, exact rational coefficients in {+-1/3, 2/3, +-1,
  -2}, 570/7741 expanded vars
  (radical_degree18_coefficients.json). Exact rational
  checks on 8 integer Phi: Omega_D=-Omega_E and
  independence from the degree-6 line, so degrees 6+18
  give an explicit natural basis of the radical.
  Structural proof of the degree-18 identity remains
  open. Script:
  verify_koszul_slice_radical_degree18_explicit.py PASS.
  GL-naturality (claim-056, VERIFIED_COMPUTATIONAL):
  exact rational checks that Omega_6 / Omega_18 are
  full GL_3 x GL_3 covariants, scaling by
  (det A det B)^3 resp. (det A det B)^7, although the
  ansatz imposed only weights + S3 x S3 characters;
  both vanish on symmetric / zero-row / additive Phi.
  Script: verify_koszul_slice_radical_naturality.py PASS.
  Hessian formula (claim-057, PROVEN_INFORMAL): the
  second radical direction is the Hessian determinant
  of the degree-6 cubic F(X) = sum_J c_J X^J. The Gram
  matrix obeys sum_{I,J} G_IJ/(m_I m_J) X^I Y^J =
  -F(X x Y), so G c = 0 and G h = 0 (h = Hessian
  coefficients) are identities for an arbitrary
  ternary cubic, verified exactly in its 10 generic
  coefficients; Omega_18,D = -Omega_18,E and generic
  independence from the degree-6 line hold (witness
  F = -X0X1X2 + X2^3, H = -2X0X1X2 - 6X2^3). This is
  the degree-18 formula of claim-054/055 in closed
  form and explains its (det A det B)^7 covariance.
  Bridge (claim-058, VERIFIED_COMPUTATIONAL): exact
  rational checks give c18 - h/24 = beta(Phi) * c
  componentwise, i.e. Omega_18(claim-055) =
  Omega_hessian/24 + beta * Omega_6; modulo the
  degree-6 line the 570-term formula is the Hessian
  formula scaled by the universal constant 1/24.
  Script: verify_koszul_slice_radical_hessian_bridge.py
  PASS.
  Beta identified (claim-059, VERIFIED_COMPUTATIONAL):
  beta(Phi) is a balanced quadratic bracket invariant
  (row/column weight (4,4,4)); the 93 balanced bracket
  pairs form 6 S3xS3+transpose orbits (18/36/18/6/9/6,
  size-9 sign-inconsistent), orbit sums obey the syzygy
  O0+O1=3*O5, and beta = O0/3 + O2/6 - O3/12 - O5/6,
  checked exactly on 15 integer Phi. Script:
  verify_koszul_slice_radical_beta.py PASS.
  Beta covariance (claim-060, VERIFIED_COMPUTATIONAL):
  beta(Phi') = (det A det B)^4 beta(Phi) and transpose
  invariance checked exactly on 6 integer (Phi,A,B), so
  beta is a genuine GL_3 x GL_3 relative invariant;
  beta = 0 on zero-row / additive Phi but generally
  nonzero on symmetric Phi where c6 = 0. Script:
  verify_koszul_slice_radical_beta_covariance.py PASS.
  Determinant form (claim-061, PROVEN_INFORMAL):
  F(s x t) = det[phi_0(s),phi_0(t),phi_1(s),phi_1(t),
  phi_2(s),phi_2(t)] with phi_i(s)=sum_j s_j phi_ij;
  symmetric/additive/zero-row Phi have c=h=0 structurally,
  zero column gives F=c X_{j0}^3, h=Omega_6=0, and
  F/Hessian GL covariance is structural. Script:
  verify_koszul_slice_radical_determinant_form.py PASS.
  Apolar pairing (claim-062, PROVEN_INFORMAL):
  D~(t)=v_0(t)^v_1(t)^v_2(t)=sum_J t^J D_J/m_J and
  Omega_P=P(d/dt)D~(t)|_0=sum_J p_J D_J for any cubic P;
  D~'(t)=(det A)D~(B^T t) and P'=lambda P(B^{-1}.)
  give Omega_{P'}=lambda(det A)Omega_P, so the
  Omega_6/Omega_h multipliers (det A det B)^3/^7 are
  structural; coefficients mix, only the pairing is a
  scalar multiple. Script:
  verify_koszul_slice_radical_apolar_pairing.py PASS.
  Division-free pairing lemmas (claim-063, PROVEN_INFORMAL):
  m_J[t^J](v_0^v_1^v_2)=D_J; S(M)^T diag(m_J) S(adj(M)^T)
  =(det M)^3 diag(m_J) for S(M)_{J,K}=[X^J](MX)^K, singular
  M included, giving S(B^{-1})^T diag(m_J) S(B^T)=diag(m_J);
  H_{P(MX)}=(det M)^2 H_P(MX). Claim-062 covariance is
  three finite identities over any commutative ring,
  Lean-ready. Script:
  verify_koszul_slice_radical_pairing_lemmas.py PASS.
  Residual<=8 coordinate classification (claim-064,
  PROVEN_INFORMAL, computer-assisted): T,Y spanned by
  matrix units in a common basis (shared k), S
  arbitrary. 76 permutation types of (T,Y): 57 types
  (4983/7056 pairs) have Koszul bound <=8 for every S,
  19 types (2073 pairs) bound 9 for generic S. Proof:
  p=2 ranks vs threshold 80/81 (mod-1009 witnesses for
  >=81, fraction-free elimination over ZZ[x1..x18] for
  <=80, closedness extends to special S), p=3 by
  reversal duality. Flag corollary: strictly-upper
  T,Y from flags (L in P),(L' in P') give bound <=8
  (generic S) iff L in P' or L' in P. Table:
  residual8_classification.csv; docs/
  residual8-classification.md.
  Special S in GE9 types (claim-065,
  VERIFIED_COMPUTATIONAL): coordinate S drops the bound
  to <=8 in 1588/1596 combinations (19 types x 84,
  mod 1009 = mod 2003; exact rational at argmins,
  min max-rank 46..76 per type). Only 8 combinations
  retain bound 9. GE9 is generic-S-only. Script:
  verify_koszul_residual8_coordinate_S.py PASS.
  Axis perturbations of special S (claim-066,
  VERIFIED_COMPUTATIONAL): single-entry chart-axis
  moves from the 1588 dropping coordinate points
  restore bound 9 in only 756/28584 directions, all
  in the 3 types with non-dropping coordinate S
  ((036,012) 720; (012,048),(048,036) 18 each); the
  other 16 types never restore along an axis
  (max rank <=79). Script:
  verify_koszul_residual8_axis_perturbation.py.
  Two-entry perturbations at argmin S (claim-067,
  VERIFIED_COMPUTATIONAL): all 153 chart-entry pairs x
  ratios {1,-1,2} at each type's argmin dropping
  coordinate point restore bound 9 only for (036,012)
  (384/459, max rank 88); other 18 types 0/459, census
  max rank <=77, so >=3 entries must move at tested
  ratios. Script:
  verify_koszul_residual8_two_entry_perturbation.py.
  Three-entry perturbations at argmin S (claim-068,
  VERIFIED_COMPUTATIONAL): all 816 chart-entry triples x
  value patterns (1,1,1),(1,-1,2) restore bound 9 for
  (036,012) 1569/1632, (012,048)/(048,036) 12 each,
  (013,013)/(013,015)/(037,013)/(037,015) 36 each;
  remaining 12 types 0/1632, census max rank <=80, so
  >=4 entries must move at tested patterns. Script:
  verify_koszul_residual8_three_entry_perturbation.py.
  Direction-0 kernel proved (claim-069,
  PROVEN_INFORMAL): for generic S and all Y, dim ker
  = 10m + dim ker(M:P_3^m -> P_4^2), M the 2xm linear
  matrix of U=Y cap R; full table by (m,c,D):
  0/10/20/26/33/36/45, ranks 90/80/70/64/57/54/45,
  so rank<=80 iff Y cap R != 0 (claim-044 proved).
  Mechanism Im Theta = ker delta via q(b)=b wedge
  v_0 wedge v_1 wedge v_2. Claim-045's (m,a,b) type
  phrasing superseded (claim-070): same (3,1,1) gives
  33 and 36; correct invariants are c and D. Proof:
  docs/direction0-kernel-proof.md.
  Four-entry perturbations at argmin S (claim-071,
  VERIFIED_COMPUTATIONAL): all 3060 chart-entry
  quadruples x patterns (1,1,1,1),(1,-1,2,-2) for the
  12 types left by claim-068 restore bound 9 for
  (015,048)/(048,037) 84/6120 each, (015,046) 8,
  (013,048)/(048,013) 2 each; remaining 7 types
  0/6120, census max rank <=80, so >=5 entries must
  move at tested patterns. Script:
  verify_koszul_residual8_four_entry_perturbation.py.
  Five-entry perturbations at argmin S (claim-072,
  VERIFIED_COMPUTATIONAL): all 8568 chart-entry
  quintuples x patterns (1,1,1,1,1),(1,-1,2,-2,3) for
  the 7 types left by claim-071 restore bound 9 for
  (048,048) 588/17136, (015,015)/(037,037) 16 each,
  (015,018)/(037,046) 8 each; remaining 2 types
  (037,048)/(048,015) 0/17136, census max rank 80, so
  >=6 entries must move at tested patterns. Script:
  verify_koszul_residual8_five_entry_perturbation.py.
  Beta identity proved (claim-073, PROVEN_INFORMAL,
  computer-assisted): SL3xSL3-invariant balanced
  bracket quadratics are 1-dimensional, generated by
  B=4O0+2O2-O3-2O5; 24 c18 = h + 2 B c as polynomial
  identity by exact Pluecker straightening, no
  sampling (beta=B/12). Flag corollary hand-proved
  (claim-074): opposite flags split A-direction into
  3x3/2x2/1x1 wedge blocks of generic ranks
  45+26+10=81; non-opposite maximal types 312/231
  bounded by block counts plus one output-row
  relation. Proof: docs/beta-flag-proofs.md.
  Six-entry perturbations at argmin S (claim-075,
  VERIFIED_COMPUTATIONAL): all 18564 chart-entry
  sextuples x patterns (1,1,1,1,1,1),(1,-1,2,-2,3,-3)
  for the last 2 types restore bound 9 in 344/37128
  each (max 82, identical pattern split 166/178);
  threshold exactly 6 at tested patterns, perturbation
  ladder closed. Script:
  verify_koszul_residual8_six_entry_perturbation.py.
  Restoring sextuples are exactly spread out (claim-076,
  VERIFIED_COMPUTATIONAL): all 344 per type use all 3 killed
  rows with counts (2,2,2)/(3,2,1) and 5-6 of 6 columns
  (224 each column once, 120 one doubled/one empty); all 58
  rank-82 use each column once; 178 distinct sextuples
  (166 both patterns, 12 alternating only); baseline spread
  sextuples 5490/18564. Script:
  verify_koszul_residual8_six_entry_structure.py.
  Random values on fixed supports (claim-077,
  VERIFIED_COMPUTATIONAL): 18564 supports x 4 seeded random
  nonzero value vectors at argmin S; non-spread supports
  restore 0/52296, spread 710/21960 (590 rank 81, 120 rank
  82); random restoring support set is exactly the 178
  claim-075 pattern-restoring supports. Identical vanishing
  on non-spread supports supported, not proved. Script:
  verify_koszul_residual8_six_entry_random_values.py.
  Column-pair / zero-row families (claim-078,
  VERIFIED_COMPUTATIONAL): non-spread supports split as
  13074 = 10545 (<=4 columns) + 1629 (zero row, >=5 columns)
  + 900 (row counts (4,1,1), >=5 columns); seeded generic
  max Koszul rank <=79 on every column-pair family and <=78
  on every zero-row family (full block 83); one untouched
  column gives 81 for columns 1-4, 80/79 for columns 0/5.
  Constant kernel dims [0,12,10,6,6,10] per pair; degree<=1
  polynomial kernel dims 10/90/78 in directions 0/3/4 for
  pair (0,1). Identical vanishing still unproved. Script:
  verify_koszul_residual8_column_pair_families.py.
  Beta is a cube invariant (claim-079,
  PROVEN_INFORMAL): beta=-(lambda^2/12) I_6(K) for
  the 3x3x3 kernel cube K of Phi (q_I=lambda p_I for
  signed complementary/kernel minors); sextic
  SL3^3 invariants are 1-dimensional, diagonal cube
  fixes -1/12; independent four-epsilon contraction
  proof with one Pluecker relation. Hence
  24 c18 = h - 2 lambda^2 I_6(K) c.
  Proof: docs/cube-beta.md.
  Column-pair certificate (claim-080, PROVEN_INFORMAL):
  10 exact polynomial right-kernel vectors per family and
  direction (degree <=1; direction 4 degree <=3, degree 1
  spans 6 pointwise, degree 2 spans 8-9), coefficient-wise
  verified, pointwise independent at a seeded point, so
  all 81-minors vanish identically and rank <=80 at every
  parameter point of all 15 column-pair families. Exact
  degree<=1 kernel dims [10,156,130,90,78-83,130-182].
  Zero-row (1629) and (4,1,1) (900) supports uncertified.
  Script: verify_koszul_residual8_column_pair_certificate.py.
  (4,1,1) certificate (claim-081, PROVEN_INFORMAL): the 900
  row-count (4,1,1) supports lie in 108 coarse families (heavy
  row arbitrary + 2 singleton entries); 10 exact polynomial
  kernel vectors per family and direction (degrees
  [1,1,3,1,2,3]), so rank <=80 at every parameter point.
  With claim-080, 11445/13074 non-spread supports certified;
  zero-row 1629 remain (direction 5 needs degree >=4).
  Script: verify_koszul_residual8_411_certificate.py.
  Zero-row certificate (claim-085, PROVEN_INFORMAL): the 1629
  zero-row supports lie in 3 families (one killed row zero,
  2x6 block arbitrary); 10 exact polynomial kernel vectors per
  family and direction (degrees [0,0,3,1,0,4] for zero rows
  0,1, [0,0,2,0,0,3] for zero row 5). Direction 5 pointwise
  span at D=0..4 is 0,2,2,8,13 (zero rows 0,1). With
  claim-080/081 all 13074 non-spread supports at the argmin
  point have bound <=8 for all values on the support.
  Script: verify_koszul_residual8_zero_row_certificate.py.
  Projection frame (claim-082/083, PROVEN_INFORMAL):
  simplex decomposition M_3=I^{x3}-sum P_ij(x)P_jk(x)
  P_ki (25 terms; n=2 Strassen 7); one-sided frame
  restriction: r=22 needs >=4 exceptional first
  factors (>=7 if exceptional second factors
  independent), m=0 minimum 25. I_6(X,R,S)=
  ([st]det(X+sR+tS))^2 for rank-1 R,S; for flag
  nilpotents I_6(I,N,N')=tr(NN')^2, zero iff flags
  non-opposite; rho_A>80 iff I_6!=0.
  Proof: docs/projection-frame.md.
  Laderman anatomy (claim-084, PROVEN_INFORMAL):
  four overlapping 2x2 subcube Strassen blocks fused
  on 6 edges, 4*7-6-3+4=23; factor rank types
  13x111+4x222+2x(311,131,113) vs simplex
  24x111+333; at most 2 terms coincide with simplex
  decomposition under common cyclic basis change
  (finite incidence proof, 2 attained).
  Note: docs/laderman-vs-simplex.md.
  Subcube limits (claim-086, PROVEN_INFORMAL):
  periodic 2x2x2 subcubes on (Z/3)^3 pairwise
  edge-sharing: max 4, 54 families, one orbit
  {000,011,101,110}; >=5 continuous 2-plane blocks
  with pairwise intersection dim 2 force a common
  plane direction; no vanishing DFT mode for
  Laderman multiplicity. Note:
  docs/subcube-configurations.md.
  178-support classification (claim-087,
  VERIFIED_COMPUTATIONAL): spread supports at the
  argmin point form exactly 6 bipartite types
  (row S3 x column S6); restoring 178 occupy 4
  (38/90, 76/360, 16/1080, 48/2160). The two
  (3,2,1)/5-column types whose doubleton column
  joins degree (3,1) or (2,1) rows (1800 supports)
  have no restoring support in the census; the
  restoring (3,2,1)/5-column type needs the
  doubleton joining degrees (3,2). Script:
  verify_koszul_residual8_178_classification.py.
  Absent-1800 masks (claim-088, VERIFIED_COMPUTATIONAL):
  the 1800 absent supports partition into 180 linear
  10-parameter masks (board proposal, recomputed);
  generic max rank per mask at argmin point is 75-80
  for 164 masks but 81 for 16 (u in {1,2}, d=5 or
  a=2,d in {3,4}), so the mask family is too coarse
  there and must be split before certification.
  Script: verify_koszul_residual8_absent1800_masks.py.
  Partial-allocation split (claim-089, VERIFIED_COMPUTATIONAL):
  splitting the 16 bad masks by fixing k singleton columns
  b-only/c-only, 81-reaching subfamilies are 16/16, 112/128,
  208/384, 96/512, 0/256 for k=0..4; all 160 absent supports
  in bad masks lie in an agreeing k=2 (8-parameter) subfamily
  measured generic <=80, only 64/160 at k=1.  Script:
  verify_koszul_residual8_absent1800_partial_allocation.py.
  Minimum k=2 cover (claim-090, VERIFIED_COMPUTATIONAL):
  bad masks are u in {1,2} with (a=2) xor (d=5); k=1 coverage
  is by mask class, not type (d=5 masks 64/80 covered, a=2
  masks 0/80; by type 40/96 and 24/64); exact minimum cover
  of the 160 bad-mask absent supports by <=80 k=2 subfamilies
  is 80 (4 per d=5 mask, 6 per a=2 mask), so estimated
  certificate families 164+80=244.  Script:
  verify_koszul_residual8_absent1800_min_cover.py.
  Degree strata (claim-091, VERIFIED_COMPUTATIONAL):
  d=5-side k=1 coverage is not uniform per mask (9/10 when
  b in {0,1}, 7/10 when b=2); on a 30-family stratified
  sample all sampled k=2 cover families reach pointwise
  kernel span 10 by degree <=4 in all directions, while
  the good u=0 mask representative needs degree >=5 in
  direction 2 (span 9 at degree 4) -- the degree jump is
  in good u=0 masks, not the a=2 cover families.  Script:
  verify_koszul_residual8_absent1800_degree_strata.py.
  u=0 layer in full (claim-092, VERIFIED_COMPUTATIONAL):
  all 30 good u=0 masks, direction 2, degree 4 -- 16 reach
  pointwise kernel span >=10, 14 short; the a=2 layer (10)
  all reach, every b=2 mask is short, plus exactly 4 named
  b!=2 masks; representative progression 5,5,7,8,9 over
  degrees 0..4; direct degree-5 kernel run too slow
  (stopped after about 4.5 minutes), cheaper method needed.
  Script: verify_koszul_residual8_absent1800_u0_direction2.py.
  Degree 5 for the 14 short families (claim-093,
  VERIFIED_COMPUTATIONAL): component decomposition of the
  union-find-reduced kernel system (max component <=46
  variables) makes degree 5 exact in about 17s per family;
  all 14 reach span >=10 (6 reach 11, 8 reach 10), so u=0
  direction 2 is covered by degree <=5.  Script:
  verify_koszul_residual8_absent1800_u0_direction2_degree5.py.
  Laderman local improvement (claim-094,
  PROVEN_INFORMAL): centre+exterior+shared-edge
  terms plus <=3 private terms cannot be
  redecomposed saving one term, except possibly
  exactly one block's private triple (4 candidates,
  residual rank 13 or 14; 13 would give r=22).
  Mod-1009 projected Koszul certificate, exact.
  Note: docs/laderman-center-corners.md.
  Candidate probe (claim-095, VERIFIED_COMPUTATIONAL):
  projected certificate matrix rank never above 25 in
  720 seeded random projections (generic rank-13/14
  controls give 26/27), unprojected Koszul flattenings
  p=1..7 best bound 12, LM search finds no 13-term
  decomposition of candidate A (best residual 1.0).
  Rank 13 vs 14 still undecided.  Script:
  verify_laderman_candidate_a_probe.py; note:
  docs/laderman-candidate-a-probe.md.
  Certificate kernel (claim-096, VERIFIED_COMPUTATIONAL):
  kernel dimension exactly 2 in 602/720 sampled projections
  (never below 2), no common kernel vector across stacked
  samples; Koszul ceilings 11/12/12/12/12/12/11.
  Script: verify_laderman_candidate_a_kernel.py.
  Certificate kernel span (claim-097, VERIFIED_COMPUTATIONAL):
  kernel-dim>=3 split A:16/13/12 B:9/4/6 C:13/11/9 D:12/4/9
  under the small-integer (-3..3) design, but only 3/720 with
  uniform mod-1009 entries; dimension-2 kernels span a fixed
  18-dim coordinate subspace W in all 12 groups (+2 per kernel,
  cap at the 9th sample, pairwise intersections 0), with the
  same 3 forbidden coordinates in each 9-block.
  Script: verify_laderman_candidate_a_kernel_span.py.
  Rank-sum bound (claim-098, PROVEN_INFORMAL):
  factor-rank sums >=27 per side; 22 terms need
  n2+2n3>=5 per side; identity+rank-1 family
  >=25 for every pentachoron projection.
  16-cell shadow (claim-099): parity tetrahedra
  plus 6 square faces; geometry only, no sharing
  formula yet. Notes: docs/pentachoron-rank-sum.md,
  docs/16cell-600cell.md.
  Forbidden coordinates identified (claim-100,
  VERIFIED_COMPUTATIONAL): each claim-097 forbidden
  set is a 2x2 rectangle minus a pivot (0 for
  directions 0,1; 3 for direction 2) and equals the
  union of the candidate's dedicated-term supports
  in the slice matrices' column factor; rank-sum
  >=27 on all three sides, 25-term bound fixed-side
  only. Script:
  verify_forbidden_coords_rank_sum_scope.py.
  Global sieve (claim-101, PROVEN_INFORMAL):
  rank<=r iff slice space extends by k=r-9
  rank-1 matrices to a space spanned by rank-1s;
  2x2-minor rank conditions exclude a Zariski-open
  set of auxiliary tuples (240 vs 231 for r=22,
  87 vs 78 for residuals); residual 5-plane
  conditions in Gr(5,9). Note: docs/global-sieve.md.
  Laderman neighbourhood closed (claim-102,
  PROVEN_INFORMAL): residuals moving centre+
  exterior+shared edges+<=3 private terms all
  have full rank; candidates A-D rank exactly 14
  (forced-term argument). No 22-term decomposition
  keeps >=9 of the 12 private terms. General
  r=22 not excluded. Note: docs/laderman-forced14.md.
  Split defect (claim-103, PROVEN_INFORMAL):
  block defect D idempotent of rank sum c_s-27;
  rank-sum 27 forces type (17,5,0) only, sum 28
  one shared rank-1 defect, 3 invertible terms
  force other sides >=29. General r=22 not
  excluded. Note: docs/split-defect.md.
  Sandwich22 (claim-104, PROVEN_INFORMAL):
  <=21 terms excluded if some side has <=4
  rank>=2 terms (hand proof), or if 7 Laderman
  private terms retained (792 choices, residual
  >=15). Remaining: all sides m>=5. Note:
  docs/sandwich22.md.
  Retention frontier k=8 (claim-105,
  VERIFIED_COMPUTATIONAL): 309/495 keep-8 sets
  closed by one projected Koszul rank>=85;
  remaining 186 in 10 orbits, generic rank
  79-84 stable over 60 projections; k=6 Koszul
  ceiling 90 cannot exclude residual 15.
  Global-sieve control on Laderman: rank D=253
  and diff 36, both tight. Note:
  docs/retention-frontier-k8.md.
  Defect-one (claim-106, PROVEN_INFORMAL):
  rank-sum 28, >=2 invertible terms => at most
  1 rank-2 term; (16,3,2) r=21 and (18,2,2)
  r=22 excluded; r=21,m=5 needs f>=3. Note:
  docs/defect-one.md.
  Defect-two (claim-107, PROVEN_INFORMAL):
  rank-sum 29, 3 invertible => at most 1 rank-2;
  (16,2,3) r=21 excluded; r=21,m=5 needs f>=4.
  Type (19,0,3) other sides h>=5. Note:
  docs/defect-two.md.
  Defect-three (claim-108, PROVEN_INFORMAL):
  delta=3 => f<=4; f=4 + rank-2 term forces
  other sides rank 1 or 3, no rank 2; (16,1,4)
  restricted, not excluded; r<=20 needs m>=6.
  Note: docs/defect-three.md.
  Type frontier r=21 (claim-109, VERIFIED_COMPUTATIONAL):
  synthesis of claims 103/104/106/107/108; m=5 leaves
  (16,1,4),(16,0,5) only; all m>=6 types unexcluded by
  one-direction rules. Note: docs/type-frontier-r21.md.
  Type coupling r=21 (claim-110, VERIFIED_COMPUTATIONAL):
  three-direction 27-cell tables, m<=7/direction; infeasible
  exactly delta0 (15,6,0) plus an m=5 direction (186/4913);
  m=(5,5,5) survives type counting. Note: docs/type-coupling-r21.md.
  (1,1,2) exclusion (claim-111, PROVEN_INFORMAL,
  computer-assisted Z3 unsat): delta=3 invertible
  4 + (1,1,2) impossible; (16,1,4) rank-2 term
  has A or B invertible. Note:
  docs/defect-three-112.md.
  f=4 exclusion (claim-112, PROVEN_INFORMAL):
  delta=3 invertible 4 admits no rank-2 term;
  type (16,1,4) r=21 excluded whole; r=21,m=5
  only f=5 remains. Notes: docs/defect-three-312.md,
  docs/defect-three-332.md.
  m=5 frontier r=21 (claim-114, VERIFIED_COMPUTATIONAL):
  claims 109/110 updated with claim-112; 233/253 types
  unexcluded, m=5 only (16,0,5); coupling m<=7 infeasible
  exactly 90/4096 (delta0 plus m=5); (16,0,5)^3 table still
  feasible. Note: docs/m5-frontier-r21.md.
  Delta4 challenge (claim-113, UNDER_INVESTIGATION):
  (16,0,5) not excluded; dimension count -13,
  conjecture f<=4 at delta=4. Note:
  docs/delta4-challenge.md.
  Results matrix (claim-115, VERIFIED_COMPUTATIONAL)
  and audit/correction (claim-116): r=20 206/231,
  r=21 233/253, r=22 264/276 one-direction types open;
  r=22 exclusions all m<=4, m=5 layer untouched.
  Note: docs/results-matrix.md.
  Type coupling r=22 (claim-117, VERIFIED_COMPUTATIONAL):
  m<=7 coupling infeasible exactly 396/13824
  (delta=0 type (17,5,0) plus m<=4 type); all 216
  m=(5,5,5) tables feasible. Note:
  docs/type-coupling-r22.md.
  Type coupling r=22 uncapped (claim-118,
  VERIFIED_COMPUTATIONAL): all 264 open types,
  infeasible exactly 4716/18399744, same delta=0
  plus m<=4 form; cap removal adds nothing, no
  m>=5 layer touched. Note:
  docs/type-coupling-r22-full.md.
  Delta4 f5 excluded (claim-119, PROVEN_INFORMAL,
  relayed, audited): (16,0,5) gone, m=5 layer
  closed, r=21 forces m>=6 all directions.
  docs/defect-four-f5.md.
  Type coupling r=21 uncapped (claim-120,
  VERIFIED_COMPUTATIONAL): all 232 open types,
  infeasible exactly 15/12487168, only the
  (15,4,2) large-f corner (other f 21 and >=20);
  m=(6,6,6) all 343 tables feasible. Note:
  docs/type-coupling-r21-full.md.
  m=6 layer table (claim-121,
  VERIFIED_COMPUTATIONAL): 207936 = exactly-one-
  special at fixed position (claim-120 wording
  corrected); m=6 tail tau=17 for all f<=5, 18 for
  f=6, claim-119 stops at equality, f<=3 is the
  remaining boundary. Note: docs/m6-layer-r21.md.
  m=6 ends excluded (claim-122): r=21,m=6 forces
  1<=f<=3. docs/m6-ends.md.
  Frontier after claim-122 (claim-123,
  VERIFIED_COMPUTATIONAL): 228 open types,
  infeasible 15/228^3, m=(6,6,6) residual 27.
  docs/type-frontier-r21-m6ends.md.
  m=6,f=3 excluded (claim-124): remaining
  (15,5,1),(15,4,2). docs/m6-f3.md.
  m=6,f=2 partial (claim-125): (a,b)=(4,5)/(5,5)
  only. docs/m6-f2.md.
  Frontier after 124/125 (claim-126,
  VERIFIED_COMPUTATIONAL): 227 open types,
  infeasible 15/227^3, m=(6,6,6) residual 8;
  same-kernel pair is among rank-2 terms and does
  not enlarge the 15. docs/type-frontier-r21-m6f3.md.
  (5,5) pair coincidence (claim-127,
  VERIFIED_COMPUTATIONAL): A/B same-kernel pairs
  need not coincide; local example T={1,2},U={3,4}
  disjoint. docs/m6-f2-pair-coincidence.md.
  m=6,f=2 (4,5) branch eliminated (claim-128):
  (5,5) forced. docs/m6-f2-45.md.
  (5,5) narrowed (claim-129), not excluded.
  docs/m6-f2-55.md.
  Lemma generality inventory (claim-130):
  docs/lemma-generality-inventory.md (audit 3-column
  amendment 2026-12-26).
  (5,5) u<=11+max(t,w) derivation (claim-131,
  VERIFIED_COMPUTATIONAL): not a coincidence; the two
  u=13 types differ in mechanism. docs/m6-f2-55-u-bound.md.
  (5,5) u=13 (2,1,1) eq.(9) alternatives classified
  (claim-132, PROVEN_INFORMAL): right side splits into
  rank-1 F_k|_P with localised row f-cb, or F_3|_P
  invertible with ell G_4 proportional to ell G_3;
  left side Phi_1=0 / Phi_2=c Phi_1 / shared row line.
  docs/m6-f2-55-eq9.md.
  Eq.(9) consequences (claim-133, PROVEN_INFORMAL):
  Phi_2=c Phi_1 gives the B_* equations without m
  proportionality (B_* rank exactly 2; if ker B_* not in P,
  A_3,A_4,A_5,A_6 send im B_* to D); Phi_j=0 gives V_j=0
  and B_j rank exactly 2; (R-ii) forces a rank<=1
  combination aC_3+bC_4, a,b both nonzero.
  docs/m6-f2-55-eq9-consequences.md.
  (L) kernel dichotomy (claim-134, PROVEN_INFORMAL):
  Phi_2=c Phi_1 with ker B_* not in P forces c!=0,
  m_2=c m_1 and a rank<=1 combination of C_1,C_2;
  Phi_1=0 (resp. Phi_2=0) forces ker B_1 in P
  (resp. ker B_2 in P).
  docs/m6-f2-55-eq9-kernel-dichotomy.md.
  H_4 dichotomy (claim-135, PROVEN_INFORMAL):
  Phi_2=c Phi_1 gives alpha_4 pi A_4 B_* z_0=c m_1-m_2,
  so either m_2=c m_1 (rank<=1 combination of C_1,C_2)
  or pi A_4 B_* is exactly rank 1 with kernel exactly P
  and image K(c m_1-m_2); Phi_j=0 gives pi A_4 B_j
  exactly rank 1, kernel exactly P, image K m_j.
  docs/m6-f2-55-eq9-h4-dichotomy.md.
  Row-sharing obstacle (claim-136, PROVEN_INFORMAL):
  in the shared-row-space case Phi_i=u_i rho (u_1,u_2
  independent), alpha_4 r_c pi A_4 (B_2-cB_1) z_0 is the
  quadratic det(u_2-cu_1, c m_1-m_2); either it is nonzero
  for some c, forcing z_0 not in P, or it vanishes
  identically, forcing Phi_i=lam m_i rho, V_i=lam alpha_i
  z_0 rho for a common lam!=0.
  docs/m6-f2-55-row-sharing-obstacle.md.
  Block collapse (claim-137, PROVEN_INFORMAL): in the
  special form V_i=lam alpha_i z_0 rho, row blocks 1,2 of
  Delta collapse (alpha_2 Delta_{1,s}=alpha_1 Delta_{2,s},
  image in K z_0, for every s); in (R-i), g=f-cb has
  g_3=g_4=0 exactly and column blocks 3,4 collapse as
  Delta_{j,s}=v1'_j b_s. Excludes nothing new.
  docs/m6-f2-55-block-collapse.md.
  Kernel/g-support (claim-138, PROVEN_INFORMAL): the projection
  im V -> direct sum_{j=3}^6 P_j has kernel K v_0 or 0
  (equality iff v_0 blocks 3..6 vanish; in the special form
  v_0 is then proportional to (alpha_1 z_0, alpha_2 z_0,0,0,0,0));
  (R-i) g support is a trichotomy (pure A / pure B / mixed),
  not exclusive, with coordinatewise column-collapse
  equivalences. Excludes nothing new.
  docs/m6-f2-55-kernel-g-support.md.
  Kernel/g independence (claim-139, PROVEN_INFORMAL): under
  the claim-137/138 premises alone, ker pi nonzero/zero and
  the g trichotomy are independent (all 6 combinations in
  abstract models); any linking equation must use
  Delta_{j,s}=delta I-C_jA_sB_j or the alpha,beta relations.
  docs/m6-f2-55-kernel-g-independence.md.
  Simultaneous special form + (R-i) (claim-140,
  PROVEN_INFORMAL): adding V_i=lam alpha_i z_0 rho to the
  claim-139 premises still leaves all 6 combinations;
  v_0 refines to 3 states via p=rho(x_0) (ker pi nonzero,
  ker pi zero with p!=0, ker pi zero with p=0), 9 abstract
  models in all, rho F = p g + q b, forced g(v_0)=0 also
  for p=0 x pure A. Thread >>219 support census recounted.
  docs/m6-f2-55-special-ri-simultaneous.md.
  Two support types excluded, f=1 projection, r22 local boundary
  (claim-141): docs/m6-f2-55-two-support-types-f1-r22-boundary.md.
  Remaining-types transfer, q normalisation, (15,5,1) dual combos
  (claim-142): docs/m6-f2-55-remaining-types-transfer.md.
  Relation support for (1,1,1), r22 two families, claim-142 correction
  (claim-143): docs/m6-f2-55-relation-support-r22-families.md.
  Relation patterns 13/15, state (D), dual 16 combos (claim-144):
  docs/m6-f2-55-relation-patterns-dual.md.
  H5/H6 vanishing alignment, 196 fine states, delta=0 table (claim-145):
  docs/m6-f2-55-h56-vanishing-alignment.md.
  (15,5,1) y=1 classification, (R_B,k) dichotomy (claim-146):
  docs/m6-f1-y1-classification.md.
  (15,5,1) y=1 k=0 vacuous, k'=0 explicit equations (claim-147):
  docs/m6-f1-y1-kprime-equation.md.
  (15,5,1) y=1 A1 (**) row independence, rank 3 (claim-148):
  docs/m6-f1-y1-kprime-row-independence.md.
  (15,5,1) y=1 A1 xi_s pair relation = nonvanishing only (claim-149):
  docs/m6-f1-y1-xi-pair-relation.md.
  (15,5,1) y=1 A1 coordinate forcing: R_B=3 none, R_B=2 at most 2 (claim-150):
  docs/m6-f1-y1-coordinate-forcing.md.
  (15,5,1) y=1 A1 forced-zero = C_s alignment C_s e_C || z_1, 120 distinct
  patterns 84/28/8 (claim-151): docs/m6-f1-y1-forced-alignment.md.
  (15,5,1) y=1 A2 (*) splits 2+1, forced c_s classified, alignment
  C_s(E)=K z_1 (claim-152): docs/m6-f1-y1-a2-kprime-split.md.
  (15,5,1) y=1 A2 sixth-term-inclusive forcing patterns 452 total
  (353/72/27), forced term has eta_s != 0 (claim-153):
  docs/m6-f1-y1-a2-sixth-patterns.md.
  r=22 (17,5,0) family (H): extension forces rank A3=2, K3 subset
  K1+K4, local solutions exactly normal forms II/III, one-row test
  sharp (claim-154): docs/r22-1750-pairs-normal-forms.md.
  Generic II/III not extendable by 17 terms (bilateral conditions,
  16-e<=L+M); exceptional proper closed subset remains (claim-155):
  docs/r22-1750-bilateral-generic-nonextension.md.
  Allowed-line maximum is L=3 (generic (e,L,M)=(9,3,1));
  exception inside the finite-candidate framework needs total
  growth >=3 in e,L,M (claim-156):
  docs/r22-1750-exception-margin.md.
  Two fixed coefficient families excluded for all k != 0,1
  (triple-root sieve degree 73/82; exceptional k finite)
  (claim-157): docs/r22-1750-k-sweep.md.
  Normal form III common-point branch: drawn example
  (seed 9570124979999142321) and relative open subset not
  extendable (claim-158): docs/r22-1750-common-point-draw.md.
  Endpoints k=0,1 / rho=0 outside normal-form domain;
  claim-158 counting table 15/14/13 and (e,L,M) correspondence;
  common-point branch is 8-dimensional, not the exceptional set
  (claim-159): docs/r22-1750-endpoints-branch-dimension.md.
  Addition-3 anti-correlation cap, nonzero conditions inside normal
  forms, growth condition inapplicable at kernel-3 point, branch
  codimension 1 in 9-dimensional (coefficients,k) space
  (claim-160): docs/r22-1750-branch-codim-offset.md.
  Common-point fibre elimination: drawn base all admissible a
  excluded (collisions included); on open set of 7 base parameters
  every admissible a excluded, likewise b,c,d directions
  (claim-161): docs/r22-1750-common-point-fibre.md.
  Fixed (Q,s,t) with a,b,c,d algebraically independent: no
  extension; extendable closure in chart has no codimension-1
  component, residual dimension at most 5 of 7 (claim-162):
  docs/r22-1750-divisor-codim1.md.
  Projection form fixed: pi_a is the coordinate projection after
  W=1 normalisation; four pullback rings intersect in Q[Q,s,t]
  (claim-163): docs/r22-1750-divisor-codim1.md section 7.
  Non-collision part of common-point chart: extension forces
  family I (Y=kX, D0=kZ, X+Z=1), residual dimension at most 4
  of 7, no non-collision 5-dim component (claim-164):
  docs/r22-1750-regular-codim2.md.
  19 collision/X/Y families (8 orbits, 9 representatives,
  bounds at most 15/15 < 16): relative open subsets not
  extendable, residual at most 4 in each; chart bound still 5
  (claim-165): docs/r22-1750-collision-strata.md.
  Family I (J identically zero) also not extendable on the
  non-collision part; five-direction SAT patterns
  tttxy/ttttx/tttty/ttttt all UNSAT, so the whole non-collision
  part is excluded (claim-166): docs/r22-1750-jzero-family.md.
  Whole common-point chart excluded, allowing collisions,
  coordinate degenerations and multiple roots (hand proof,
  projection killing any three points on H/I); outside the chart
  and the (17,5,0) cell as a whole remain open (claim-167):
  docs/r22-1750-common-point-chart-exclusion.md.
  Normal form II excluded in full, common point or not,
  collisions/tangencies/line components allowed (hand proof,
  one-position-killing projection forcing >=7 effective terms,
  line kernel count, F/G identically-zero spanning count);
  with claim-167 the remaining part of family (H) is normal
  form III outside the common-point chart (claim-168):
  docs/r22-1750-normal-form-ii-exclusion.md.
  Chart complement inventoried (claim-169): F=G on H cap I
  (explicit identity), fourth intersection r*=[XY:XZ:YZ] for
  X=ln-mh, Y=h(a-b)-n(c-d), Z=l(a-b)-m(c-d), common point iff
  Phi=0 (Phi linear in k); remaining III is exactly H prop. I,
  one of X,Y,Z zero, Y+Z/bX+nZ/dX+hZ zero, or Phi!=0:
  docs/r22-1750-chart-complement.md.
  Boundary X=0 generic point excluded (claim-170): claim-155
  counting restricted to the X=0 stratum (HI pair has no off-axis
  point, intersections [5,3,3,3,3,0], 24 distinct candidates,
  max collinear 4, F_61 certificate, Hensel inside the stratum);
  proper closed subset of the stratum, Y=0/Z=0 strata, H prop. I,
  boundary (3) and Phi!=0 remain:
  docs/r22-1750-boundary-x.md.
  Normal form III, H proportional to I, excluded in full
  (claim-171, hand proof): three-point-killing projection on the
  single conic, counting on/off H, coordinate saturation:
  docs/r22-1750-hi-proportional.md.
  Normal form III, H,I non-proportional, excluded in full with
  no common-point/distinctness/transversality assumption
  (claim-172, hand proof): killing any three points of H/I
  leaves det S_O=1/(kmn) resp. -1/(k*l*h), at least 7 effective
  terms off e1,e2 per conic, tangency/Bezout count at most 6 on
  at least one side: docs/r22-1750-hi-nonproportional.md.
  Synthesis: claims 168+171+172 exclude the whole coincidence
  family (H) for type (17,5,0) from extending to 22 terms.
  Necessity of (H) is not proved.
  Local solutions outside (H) exist (claim-173): explicit
  5-parameter family in neither (H) nor its transpose, at least
  5 dimensions after basis changes and scalars; coincidence
  types excluding (H)/transpose number 26 up to permutation and
  transpose (Z3, complement UNSAT, not all claimed realisable);
  extendability undecided:
  docs/r22-1750-beyond-coincidence-family.md.
  Primal residual candidates for that family are finite for
  generic parameters (claim-174, exact minor gcd; four universal
  rational points; numeric span 17 for one member), unlike the
  transpose side (line plus 9 points); dual pairing of the two
  bases remains undecided:
  docs/r22-1750-beyond-coincidence-primal.md.
  Universal primal candidates are exactly 8 points (claim-175,
  coefficient-ideal Groebner: 4 rational + 2 quadratic with
  24l1^2-35l1-33=0 + [1:0:0],[0:1:0], not a separated product);
  H,I nonsingular (det H=-mn(a-b)/4, det I=-l*h*(c-d)/4), so no
  I=0 gap between claims 171/172; Y+D0=k completion of claim-171
  section 5 remains open: docs/r22-1750-universal-candidates.md.
  Kernels at the 8 universal points classified for generic
  parameters (claim-176): finite 6 points kernel dim 1, rank-1
  generator D0 w^T at 4 (incl. quadratic pair, whose equation is
  the remaining orthogonality), rank-2 generator at [-1:0:1] and
  [1/2:3/2:1] so no rank-1 residual A there generically;
  infinity points kernel dim 3 with explicit rank-1 members:
  docs/r22-1750-universal-kernels.md.
  Outside (H), coincidence type 23: the explicit family containing
  the whole claim-173 five-parameter family is nonextendable
  (claim-177, capacity 330 -> 30); branch (H0) A0 invertible,
  G0=K1+K2 and its transpose are nonextendable (claim-178);
  the claim-178 section 7.1 example is nonextendable (16 needed,
  at most 12 fit) and A0,B0 both invertible is nonextendable on
  a nonempty Zariski open set of the stated parametrisation
  (claim-179, conics counted on both sides). Central (3,3)
  branch: all 18 m-line values where the fixed-8-point check
  fails are nonextendable, with both-side/tangent examples,
  each in a nonextendable open set (claim-180; 18 is not all
  exceptions); the equal-conics example P admits 17+17 bases
  but no dual pairing, and an open set around Q in the
  equal-conics space is nonextendable (claim-181). In the
  equal-conics subfamily S with H identically zero, coincident
  t_x=t_y excludes all of S by hand proof and non-coincident
  excludes an open set around D with section 6 exceptions
  (claim-182); claim-183 closes those exceptions: H
  identically zero is nonextendable everywhere in the
  equal-conics region (residual rank 3 versus at most 2
  contributors), with no S, non-coincidence or finiteness
  assumption. Equal conics with H not identically zero needs
  off-conic adoption at every point (hand proof), and outside
  the exceptional equation E4 (8 of 9 coefficients, 6 of 7
  normalised) is nonextendable, with 18 special-layer
  examples excluded (claim-184); at least 2 off-conic terms
  are necessary (at least 3 at rank 5), the two-term
  simultaneous rank-4 set is at most 5 of 9 coefficients
  (3 of 7 normalised), and the stated one-parameter family
  is excluded for all k by common orthogonality at most
  14 < 15, with k=3 single 16 versus common 12 (claim-185).
  Inside E4, type 23 whole, the other 25 types and the
  remaining special closed set remain open:
  docs/r22-1750-nine-point-family.md,
  docs/r22-1750-type23-branch.md, docs/r22-1750-type23-conics.md,
  docs/r22-1750-type23-special-coefficients.md,
  docs/r22-1750-type23-equal-conics.md,
  docs/r22-1750-type23-h-zero-subfamily.md,
  docs/r22-1750-type23-h-zero-full.md,
  docs/r22-1750-type23-h-nonzero.md,
  docs/r22-1750-type23-joint-orthogonality.md.
- Filtration/defect correspondence (claim-186, UNDER_INVESTIGATION): coordinate jet filtration c(W)=m+f, pos sum = defect difference at fixed r; candidate m+L(dim W1)<=r falls short of excluding r=21 m=6/m=7 layers by 2/1. Docs: docs/filtration-defect-inequality.md. Source definitions (constantterm/gln) are candidate definitions only.
- Annihilator-flag obstruction (claim-187, PROVEN_INFORMAL): 5 C-rank-2 terms S in normal form II/III with internal 25-block duality force delta>=2(c-1) for max other C rank c; exactly one further high-rank term forces >=23 terms; listed 21/22 types impossible only for decompositions containing such an S. Choosing S in general m=6 not shown; relation to claim-186 shortfall undetermined. Docs: docs/flag6-obstruction.md.
- Type-23 equal-conics triple family (claim-188, PROVEN_INFORMAL): one-parameter family rho=3, xi=eta=tau=2, o=1, (m,n,h,i)=(-j,2j,5j/2,-5j) excluded for all valid j; three independent off-curve right terms have common-orthogonal left span at most 13, so no 17-term extension. Meets claim-185 k-family at j=1,k=-5/2. Equal-conics region/type 23/22 terms in general not excluded. Docs: docs/r22-1750-type23-triple-family.md.
- Shared defect at delta=2 (claim-189, PROVEN_INFORMAL): equality case of claim-187 with S contained, rank sum 29 and >=2 further C-rank-2 terms forces all outside C-rank-2 terms to have zero A third row (image in common plane, no outside C-invertible term) and >=9 outside terms with nonzero third row, all C-rank-1, B spanning 9 dimensions, >=5 (third row, C image line) directions. Types 22:(15,7,0)/21:(13,8,0) not excluded; necessary conditions only. ATG price motivated the count; two-error stability/trace transfer not used. Docs: docs/flag6-shared-defect-third-row.md.
- Type-23 equal-conics jk family (claim-190, PROVEN_INFORMAL): two-parameter family (rho,xi,eta,tau,o)=(3,2,2,2,1), (m,n,h,i)=(-j,2j,-k,2k) excluded when jk(j+1)(j+2)(k-5)(2k-5)(j-k)(j+k-1)!=0 and 5j+2k!=0; three independent off-curve right terms have common-orthogonal left span at most 13 < 14. Line 5j+2k=0 is claim-188, j+k=1 (H identically zero) claim-183. Equal-conics region/type 23/22 terms in general not excluded. Docs: docs/r22-1750-type23-jk-family.md.
- Flag/price annihilator bound at r=21 m=6 (claim-191, PROVEN_INFORMAL): set version of claim-187 lemma, delta+e >= (w_J-dL)+(w_J-dR). Type (15,5,1) forces annihilator dimensions dL+dR>=4 of 6 (forced plane alignment of invertible term against five singular terms); type (15,4,2) joint J forces dL+dR>=8 of 12. Necessary conditions only, neither type excluded; each one dimension short (needs dL+dR<=3 resp. <=7 from type structure). Docs: docs/m6-flag-price-annihilator.md.
- Rank-22 decomposition: not found; searches stall (EXPERIMENTS.json).
- Exact rank: CONJECTURED 22, unproven either way.

## 4. Most important results here
Machine-checked range 15 ≤ R ≤ 23 (claim-017, Young flattening;
`native_decide` axiom disclosed); restriction monotonicity;
substitution counting m+|J| ≤ r; exact coordinate profile formula
(profile = n·max(non-full columns, non-full rows); n=3 values
0/3/6/9; a full row+column cross, |S| ≥ 2n−1, is needed to drop
below n²); scaled profile repairing scale non-invariance.

## 5. Open problems
See `OPEN_PROBLEMS.json`. Headline: exact rank 21–23; formalising
Bläser 19 (paywalled proof) or the 1999 commutator bound 14;
border rank 17–20; then graph-tensor asymptotic rank leftovers.

## 6. Verified vs unverified
Status vocabulary and per-claim status: `CLAIMS.json`.
PROVEN_FORMAL = Lean-checked, no sorry, standard axioms only
(claim-017 additionally uses `Lean.ofReduceBool` via `native_decide`).
Formal proof ≠ novelty: classical theorems are labelled known.
External claims keep their own status (e.g. Ivanov:
VERIFIED_COMPUTATIONAL replay, expert review UNKNOWN).

## 7. Read first
1. `research_manifest.json` — metadata and entry points
2. `CLAIMS.json` — every claim with status and scope
3. `README.md` — full human-readable account
4. `lean/` — formalisation (`cd lean && lake build`)
5. `OPEN_PROBLEMS.json`, `EXPERIMENTS.json` — what remains,
   including failed approaches (do not repeat them blindly)

## 8. Continuing this research
- Verify before trusting: rebuild Lean, check `#print axioms`.
- Update `CLAIMS.json`/`OPEN_PROBLEMS.json` with every new result;
  never silently overwrite a claim — record corrections and
  counterexamples, keep failed experiments.
- Cite sources in `SOURCES.json`; unknown provenance = UNKNOWN,
  never guess a DOI/arXiv ID.
- Do not exaggerate novelty; distinguish rediscovery from new work.
- Publish incrementally, with status labels, unfinished included.
- Simultaneous-subset annihilator rigidity at r=21 m=6 (claim-192, PROVEN_INFORMAL): every disjoint pair (S,J) has each deficit w_J-dL, w_J-dR <= delta separately. Type (15,5,1) forces dL>=2 and dR>=2 (claim-191's (1,3)/(3,1) impossible), all A_j B_6 P_j (j!=6) in one line; equality (2,2) iff defect components v_S,u_S,v_6,u_6 nonzero, Lambda=ker u_6, 4-subsets share Lambda or jump where v_i vanish. Type (15,4,2) dL,dR>=4 each. Neither type excluded; abstract model shows annihilator conditions alone insufficient. Docs: docs/m6-simultaneous-subsets-rigidity.md.
- Delta-algebra sharpness at r=21 m=6 (claim-193, PROVEN_INFORMAL): claim-192's sharing is over the five 4-element subsets of the singular terms. For (15,4,2) the Lambda analogue is a 4-dim subspace of Z+Z (equality case ker U_J^T, codim 2), E analogue a plane per invertible term. Abstract idempotent Delta of rank delta attaining (dL,dR)=(2,2),e=1 resp. (4,4),e=2 with all subset deficit bounds exist for both types, so the missing one dimension cannot come from Delta's algebra alone; it needs the realisation Delta=I-JH, CAB identities, or type structure. Neither type excluded. Docs: docs/m6-delta-algebra-sharpness.md.
- Delta-sharpness refinements at r=21 m=6 (claim-194, PROVEN_INFORMAL): subset deficit bounds are automatic for any rank-delta Delta (substance is equality attainment); Delta=I-JH alone is no restriction (any idempotent Delta factorises), so the missing dimension needs matricisation block structure/CAB/type coupling; the 4-subset dimension jump occurs for at most one of five, else v_S is concentrated on one term (rigid-vs-concentrated dichotomy). Neither type excluded. Docs: docs/m6-delta-sharpness-refinements.md.
- Dropping terms in (15,4,2) equality case (claim-195, PROVEN_INFORMAL): at most two of the four rank-2 terms drop rank on each side; two dropping forces the other two Delta block rows zero with rank-1 distinct lines; complementary V/U dropping pairs leave no common full 3-subset, which rigid-case arguments must treat separately. Neither type excluded. Docs: docs/m6-1542-dropping-terms.md.
- Dropping pairs pin relation supports, (15,4,2) equality case in (5,5) branch (claim-196, PROVEN_INFORMAL): V_k=0 implies k outside A-relation support T, U_k=0 implies k outside B-support U; two-dropping pairs equal T resp. U. Both sides two-dropping: same pair impossible in remaining types, intersect-1 iff (1,1,1), complementary iff (2,2,0), so the complementary configuration lives only in (2,2,0). One-dropping side pins rank-1 block directions to z_0 / l G_j. Neither type excluded. Docs: docs/m6-1542-dropping-support-pinning.md.
- Complementary case translated, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-197, PROVEN_INFORMAL): row-U/col-T zero blocks give R_s A_s B_s L_s=I on S, im(A_j B_k) subset D_k (k in U, j in J, all of Z), A_i B_j|_{P_i}=0 (i in T), S x S block only T rows x U columns rank 2, idempotence carried by J alone. Planes im(B_k|_P) distinct, hence ell A_j=0 for both invertible terms and alpha_1 ell A_1+alpha_2 ell A_2=0. B dichotomy: B_j z_0=0 both j (then beta_3 B_3 z_0+beta_4 B_4 z_0=0) or ker A_1=ker A_2 with rank B_j<=1. Explicit example shows translated block conditions consistent (no alpha/beta relations); neither type excluded. Docs: docs/m6-1542-complementary-translation.md.
- Zero-block scope of claim-197, (15,4,2) equality case in (5,5) branch (claim-198, PROVEN_INFORMAL): with z_V/z_U the zero-block counts in S (each <=2), in type (2,2,0) z_V=2 alone gives distinct planes im(B_k|_P), ell A_j=0 (j in J) and the alpha equation, and z_U=2 alone gives the B dichotomy; no dropping-count or other-side assumption needed (strict at abstract level). In type (1,1,1) zero blocks lie in {u_0,r}/{t_0,r} and those conclusions do not transfer. Invertible term means C_j invertible (rank A_j<=2 forced); rank B_j<=1 is j in J, not k in U. Case (ii) survives distinct planes + beta relation alone. Neither type excluded. Docs: docs/m6-1542-zero-block-scope.md.
- Common full triples and alpha/beta indices, (15,4,2) equality case in (5,5) branch (claim-199, PROVEN_INFORMAL): z<=1 forces at most one dropping term per side (z=2 is strictly weaker, dropping counts 0/1/2 all occur; board >>319 example re-verified), so z_V,z_U<=1 gives at least two common full 3-subsets in both (2,2,0) and (1,1,1) -- exactly where claim-198's translation is unavailable; no common triple only for complementary two-dropping pairs in (2,2,0). Alpha equation alpha_1 ell A_1+alpha_2 ell A_2=0 is about i in T (not J) and beta equation about k in U, hence not trivial; each pair is both-zero or both-nonzero proportional, both-zero consistent abstractly. Neither type excluded. Docs: docs/m6-1542-common-triples-alpha-beta.md.
- Dropping-set classification, (15,4,2) equality case in (5,5) branch (claim-200, PROVEN_INFORMAL): alpha/beta dichotomy premise alpha_1 alpha_2!=0 holds by definition of T/U as supports, no mixed branch. |D|=2 on a side iff exactly two nonzero blocks, each rank 1 with distinct directions, D that pair; no common full triple iff |D_V|=|D_U|=2 disjoint (complementary rank-1 pairs), which in (1,1,1) would force D_V=T, D_U=U sharing s_0 (impossible) and in (2,2,0) is exactly the complementary concentration D_V=T, D_U=U already translated. GF(2) check: 579 rank-2 configs, 36 with |D|=2, 335241 pairs, 216 common-zero all complementary. D empty classified by rank pattern (two rank-2 blocks / one rank-2 + two directions / three directions / (2,2) directions), splitting the zero-dropping subcase; compatibility with block conditions undecided. Neither type excluded. Docs: docs/m6-1542-dropping-classification.md.
- Rank-2 blocks in supports + kernel pinning, (15,4,2) equality case in (5,5) branch (claim-201, PROVEN_INFORMAL): a_i=V_i w with a_i!=0 iff i in T forces rank-2 V-blocks inside T (else w=0), rank-2 U-blocks inside U (board >>323). So claim-200 branches: A = both T-blocks rank 2, B's rank-2 block in T, C/D both T-blocks rank 1; (2,2,0) sides disjoint, (1,1,1) meet only at s_0. Further: rank-1 blocks outside T all have direction L_V=w^perp, inside T direction !=L_V (symmetrically L_U=s^perp), so direction tells support membership. Sharpened: B and C each force at least one outside rank-1 block; C forces T-directions distinct from each other and L_V; D forces outside both L_V and T both one common d!=L_V. GF(2): 64770 matrices, branches 31536/19440/3564/1458, support-constrained common-zero 2916/0, pinned branches 576/1080/270/162. Compatibility with block conditions undecided; neither type excluded. Docs: docs/m6-1542-rank2-support-kernel-pinning.md.
- Branch/zero-count overlap, (15,4,2) equality case in (5,5) branch (claim-202, PROVEN_INFORMAL): branches B/C force an outside rank-1 block (z<=1), D has z=0, so D empty with z=2 is exactly branch A with both T-blocks rank 2 and outside blocks zero (board >>325). Claim-198 translation regime and common-triple regime overlap there: one-sided A z=2 gives at least two common full triples plus translation conditions. z=2 trichotomy by T-block ranks (2,2)/(2,1)/(1,1) giving |D|=0/1/2. Both sides A z=2: S x S blocks exactly T x U, each invertible (in (2,2,0) claim-197 zero pattern but cross blocks invertible, not rank 1). Branch B splits by outside rank-1 count 1/2. GF(2) pinned 2286 = branches 2088 + |D|=1:180 + |D|=2:18 (D=T). Compatibility undecided; neither type excluded. Docs: docs/m6-1542-branch-zero-overlap.md.
- Overlap cross planes, (15,4,2) equality case in (5,5) branch (claim-203, PROVEN_INFORMAL): in the both-sides branch-A z=2 overlap, P is the common U-plane P=P_k=im L_k for both k in U (board >>327 question), so B_i|_P injective (i in T, cross) and B_k|_P injective (k in U, claim-197) differ. Cross invertibility gives factor injectivity at every stage (no line factorisation). In (2,2,0) the cross planes Q_i=im(B_i|_P) avoid both U-planes W_k=im(B_k|_P): A_s has rank at most 1 on the opposite W_k (within-U block) but is injective on Q_i; Q_1 vs Q_2 undecided. Idempotence S-contribution: 0 in (2,2,0) (J carries I_2), single invertible U_{s_0}^T V_{s_0} in (1,1,1) (J contributes I_2 minus it). GF(2) pinned 2286 rechecked with outside rank-1 counts by branch. Compatibility undecided; neither type excluded. Docs: docs/m6-1542-overlap-cross-planes.md.
- Plane avoidance sharpness, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-204, PROVEN_INFORMAL): Q_i, W_k are planes in 3-dimensional Y (board >>329 count re-verified: q^2+q-1 choices avoiding both W_k, (q^2+q-1)^2 pairs, q^2+q-1 equal). Even the full plane-level package (avoidance, A_k injective on W_k and both Q_i, A_s rank at most 1 on opposite W_k) does not decide Q_1=Q_2: explicit rational examples realise both alternatives with identical rank tables. Decision must use alpha/beta, span conditions or rank-1 terms; neither type excluded. Docs: docs/m6-1542-plane-avoidance-sharpness.md.
- Span condition at map level + B-span sharpness, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-205, PROVEN_INFORMAL): board >>331 tuple count re-verified (total q^4(q-1)^2, Q_1=Q_2 proportion 1/(q(q-1))). Q_i forgets GL(P) parametrisation of B_i|_P (g when Q_1=Q_2) and 3-dim extension data off P. B-span exactly: span{B_3,B_4,B_5,B_6} 3-dim with B_1,B_2 independent modulo it (beta T-coefficients vanish); symmetrically A_3,A_4 modulo span{A_1,A_2,A_5,A_6}. Explicit rational B matrices (beta=(0,0,1,1,1,1), B-span 5) realise both Q_2=Q_1 (g=swap) and Q_2={x+y+z=0}: plane package plus B-span does not decide Q_1=Q_2; coupled A-span/block equations or rank-1 terms must. Neither type excluded. Docs: docs/m6-1542-span-condition-map-level.md.
- The g_k criterion with rank-1 defect, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-206, PROVEN_INFORMAL): board >>333 re-verified -- g_k=(A_k B_1|_P)^{-1}(A_k B_2|_P) in GL(P) (k=3,4) satisfies Q_1=Q_2 iff g_3=g_4 (kernel lines ker A_3 in W_4\W_3, ker A_4 in W_3\W_4 distinct). Sharpening: defect D_k=B_2|_P-B_1|_P o g_k has image in ker A_k and kernel (B_2|_P)^{-1}(Q_1 cap Q_2) independent of k, so either both zero or each rank exactly 1 and rank(g_3-g_4)=1 exactly, g_4^{-1}g_3 fixing a line in P pointwise. Cross blocks: R_2=M R_1 (common kernel D), L_4=L_3 o h (common image P), C_{2,k}C_{1,k}^{-1}=M X_k g_k X_k^{-1}, so cross blocks alone do not decide Q_1=Q_2; missing data M, h, X_3^{-1}X_4. Neither type excluded. Docs: docs/m6-1542-gk-criterion.md.
- Determinant one-sided test and h placement, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-207, PROVEN_INFORMAL): board >>335 re-verified -- det(C_{2,k}C_{1,k}^{-1})=det M det g_k, k-ratio of determinants is det(g_3)/det(g_4)=:r, r!=1 forces Q_1!=Q_2 but r=1 is two-sided. Sharpening: U=g_4^{-1}g_3 has eigenvalues 1,r and trace 1+r when unequal; r=1 unequal is exactly nontrivial unipotent (trace 2), so (det,trace)=(1,2) cannot distinguish equal from unipotent-unequal (rational model U=[[0,-1],[1,2]]). h is absent from i-ratios and enters k-ratios C_{i,4}C_{i,3}^{-1}=(R_iA_4B_i|_P L_3)h(R_iA_3B_i|_P L_3)^{-1}; det h survives in single k-ratio determinants but cancels in the i-double-ratio (=det g_4/det g_3), so cross-block determinants carry exactly the one scalar r. Neither type excluded. Docs: docs/m6-1542-gk-determinant-h.md.
- I-ratios plus M do not decide Q_1=Q_2, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-208, PROVEN_INFORMAL): Y_k=M X_k g_k X_k^{-1} determines g_k only up to independent conjugacy; g_3=g_4 is a property of relative conjugator X_4^{-1}X_3=(A_4B_1|_P)^{-1}(A_3B_1|_P). Same (Y_3,Y_4,M)=(I,diag(2,1/2),swap) admits equal realisation (g_3=g_4=swap, X_4=diag(1,2)) and r=1 unipotent-unequal realisation (g_4=[[1,2],[0,-1]], X_4=[[1,0],[2,4]], U=[[2,1],[-1,0]]), so no invariant of (Y_3,Y_4,M) decides in general; A-span/alpha/block equations on the relative conjugator are required. Neither type excluded. Docs: docs/m6-1542-iratio-sharpness.md.
- A-span/alpha sharpness, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-209, PROVEN_INFORMAL): separating claim-208's remaining inputs, one A package (all rank 2, A-span 5, unique alpha=(1,1,0,0,1,1) on T∪J, ell A_5=ell A_6=0, alpha_1 ell A_1+alpha_2 ell A_2=0) combines with claim-205 B package in both alternatives Q_2=Q_1 and Q_2={x+y+z=0}, same plane rank table. Both span conditions together still do not decide Q_1=Q_2; deciding coupling must mix sides (block equations R_s A_t B_s L_t, J idempotence, rank-1 terms). Sharpness model, R/L not exhibited. Neither type excluded. Docs: docs/m6-1542-aspan-alpha-sharpness.md.
- Both-zero T-internal blocks force Q_1 != Q_2, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-211, PROVEN_INFORMAL): board >>341 re-verified -- in claim-210's dichotomy, A_1B_2|_{P_1}=A_2B_1|_{P_2}=0 gives Q_i=im B_i, A_i injective on Q_i, yet 0!=ker A_1=K B_2 z_0 subset Q_2 with ker A_1 cap Q_1=0, so Q_1!=Q_2 (g_3!=g_4); Q_1=Q_2 therefore requires a nonzero T-internal block (D-pinned case). One-sided vanishing gives the same pair rigidity; trichotomy both-nonzero / one-sided-zero+D-pinned / both-zero-unequal. Abstract both-zero example exact-checked (span/J/rank-1 terms not imposed, not a decomposition). Neither type excluded. Docs: docs/m6-1542-bothzero-unequal.md.
- Correction to claim-208 + kernel-line dichotomy, (15,4,2) equality case in (5,5) branch, type (2,2,0) (claim-210, PROVEN_INFORMAL): board >>339 re-verified -- X_4^{-1}X_3 is not (A_4B_1|_P)^{-1}(A_3B_1|_P) with R_1 cancelling; with F_k=A_kB_1|_P and D=ker R_1=ker R_2, X_4^{-1}X_3=F_4^{-1}∘proj_{im F_4 along D}∘F_3, so D's position relative to im F_3/im F_4 is part of the missing datum (same F_3,F_4: D=span(0,1,1) gives diag(1,-1), D=span(0,1,-1) gives I). Claim-208 sharpness and claim-209 unaffected. Dichotomy from T-internal blocks im(A_iB_s|_{P_i})⊂D: if either is nonzero D equals its image line (pinned by A/B data); if both vanish, rank A_i=rank B_i=2 (i∈T), ker A_1=im(B_2|_{P_1}), ker A_2=im(B_1|_{P_2}), ker B_2⊂P_1, ker B_1⊂P_2, and D is only avoidance-constrained. Neither type excluded. Docs: docs/m6-1542-relative-conjugator-kernel-line.md.
- One-sided zero + Q_1=Q_2 forces rank 3 on other B, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-212, PROVEN_INFORMAL): board >>343 re-verified -- A_1B_2|_{P_1}=0 with Q_1=Q_2 puts B_2 z_0 in im(B_1|_P) but outside im(B_1|_{P_1}), so rank B_1=3 (symmetric (2,3)); equal case is exactly both-nonzero or one-sided-zero with ranks (3,2)/(2,3). Rank B_i=2 not forced by standing beta/span inputs, one-sided branches open. Abstract example exact-checked (span/J/rank-1 not imposed). Neither type excluded. Docs: docs/m6-1542-onesided-zero-rank3.md.
- One-sided rank-3 branch survives span/alpha/beta/plane/ell/mu conditions, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-213, PROVEN_INFORMAL): board >>345 re-verified -- explicit rational model, rank(B_1..B_6)=(3,2,2,2,2,2), rank A_i=2, beta B_3+B_4+B_5+B_6=0/B-span 5, alpha A_1+A_2+A_5+A_6=0/A-span 5, Q_1=Q_2, plane table [[2,2,2,1],[2,2,1,2]], diagonal rank 2, A_1B_2|_{P_1}=0, A_2B_1|_{P_2} rank 1, ell/mu hold. Sharpness model only (R,L not exhibited); killing the branch needs R,L/J/rank-1 coupling. Neither type excluded. Docs: docs/m6-1542-onesided-span-sharpness.md.
- R-coupling kills one-sided equal branches; Q_1 != Q_2 in all cases, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-214, PROVEN_INFORMAL): board >>347 re-verified and extended -- A_2B_1|_{P_2} != 0 forces rank A_2=3, rank B_1=2, ker B_1 in P_2 off K z_0 (rank A_2=2 would put D inside the diagonal plane); claim-212 one-sided equal branches empty once R exists, claim-213 model fails R test exactly. Both-nonzero: ranks A=(3,3), B=(2,2), D=K A_1B_2z_0=K A_2B_1z_0, B_2z_0 in Q_2\Q_1 and B_1z_0 in Q_1\Q_2; with claim-211, Q_1 != Q_2 (g_3 != g_4, rank(g_3-g_4)=1) unconditionally in this configuration. Neither type excluded. Docs: docs/m6-1542-r-coupling-q-unequal.md.
- Unified defect data: rank B=(2,2) in all zero patterns, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-215, PROVEN_INFORMAL): board >>349 re-verified -- ker B1 in P2, ker B2 in P1 off K z0, P_i=span(z0,ker B_s), Q_i=im B_i, rank A four types = zero pattern, B_i z0 separation, Q1 cap Q2 a line off both K B_i z0. Neither type excluded. Docs: docs/m6-1542-unified-defect.md.
- D-avoidance collapses to at most 4 planes, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-216, PROVEN_INFORMAL): board >>351 re-verified and extended -- A_k(Q1)=A_k(Q2)=im A_k for k=3,4, so D avoids only im A3, im A4 and the two diagonal planes. Cross conditions are exactly ell_3(D),ell_4(D)!=0 in every zero pattern; both-nonzero diagonals automatic (separation + rank A=3), mixed pattern keeps one genuine diagonal test ell_s(D)!=0 (sharpness model), both-zero D unpinned with open condition ell_i(D)!=0 (i=1..4), always solvable in char 0. Neither type excluded. Docs: docs/m6-1542-d-avoidance-tests.md.
- ell tests independent at A/B/P/D level, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-217, PROVEN_INFORMAL): board >>353 re-verified -- mixed pattern realises all 8 pass/fail patterns of ell_2/ell_3/ell_4(D)!=0, both-nonzero all 4 cross patterns; no claim-216 test is decided before alpha/beta span, J, rank-1 coupling. Pairing computations to be reported as (i) identically zero / (ii) zero on proper subset / (iii) always nonzero. Neither type excluded. Docs: docs/m6-1542-ell-test-independence.md.
- both-zero ell tests are a line arrangement, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-218, PROVEN_INFORMAL): board >>355 re-verified and extended -- both-zero reverses claim-217 (ell_1..ell_4 fixed, D free in P^2), so failure patterns are arrangement-constrained: general position exactly 11 zero sets of size <=2 (no triple zero), one triple concurrent 9, all concurrent 6, coincident cases 7/5/4/4/2; simultaneous avoidance always solvable in char 0. Trichotomy (i)/(ii)/(iii) must be read per irreducible component. Neither type excluded. Docs: docs/m6-1542-bothzero-line-arrangement.md.
- forced failures need (F, arrangement type), (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-219, PROVEN_INFORMAL): board >>357 re-verified -- arrangement types exhaustive (two concurrent triples force all-concurrent; no intermediate type). At-least vs exactly semantics split: at-least F impossible only in general position (|F|>=3), one-triple (124/134/234/1234), pair-triangle (134/234/1234); other types realise full set. Arrangement unknown, union over types is all 16 sets, so (F, type) decides. Component intersections: global pairing inherits identical zero at intersections; separate report only for branch/lift-dependent pairings. Neither type excluded. Docs: docs/m6-1542-bothzero-forced-failures.md.
- A-span+alpha do not decide the ell tests, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-220, PROVEN_INFORMAL): board >>359 -- full A-span (dim 5, unique alpha on T union J) imposed, both-nonzero all 4 cross patterns and mixed all 8 realised in exact rational models; no pairing trichotomy (i)/(iii) on A-span alone. Neither type excluded. Docs: docs/m6-1542-aspan-alpha-ell-tests.md.
- A-span+alpha and B-span+beta together do not decide the ell tests, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-221, PROVEN_INFORMAL): one fixed B datum (dim B-span 5, unique beta on U union J, ranks 2,2,3,3,2,2, Q/W planes pairwise distinct, B_J z0=0, B_3 z0=-B_4 z0 nonzero) with every claim-220 A pattern; all ell patterns persist with both spans imposed, so the deciding input must be coupling (block equations/J/rank-1), not spans. Neither type excluded. Docs: docs/m6-1542-abspan-alpha-beta-ell-tests.md.
- J2 kills the both-nonzero pattern; B_T z0 != 0 already forced, claim-221 datum repaired, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-222, PROVEN_INFORMAL): diagonal blocks force B_T z0 != 0 with claim-215 separation, so claim-221's B datum was T-incompatible; repaired datum keeps both spans and all 4+8 ell patterns (spans+diagonal+T-internal decide nothing). (J2) A_i B_j|_{P_i}=0 alone excludes both-nonzero (both A_i rank 3 forces B_j=0), mixed gains rank B_J<=1, rank(B_3+B_4)<=1, both-zero untouched. Only (J2) imposed; neither type excluded. Docs: docs/m6-1542-j2-bothnonzero-excluded.md.
- J2 also kills the mixed pattern; only both-zero remains, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-223, PROVEN_INFORMAL): board >>362 re-verified -- dim B-span 5 with unique beta is the (5,5) branch definition (claim-196/205), not claim-221's model choice; only the beta=(0,0,1,1,1,1) normalisation was chosen, and dim span{B_3..B_6}=3 in general. Mixed pattern: (J2) at the rank-3 side gives B_j=w_j (x) phi_1 (phi_1 vanishing on P_1), at the rank-2 side forces w_j in ker A_2=K B_1 z_0, so B_5,B_6 lie in 1-dim K R (solution space exactly 1-dim, F2/F3 counts 2/3); beta then gives span{B_3..B_6}<=2, contradicting =3. With claim-222 only both-zero remains in this configuration; there the (J2) solution space is 2-dim (counts 4/9) and dimension counting does not exclude it. Only (J2)+span premise; (J1)/within-U/J idempotence/rank-1 not imposed. Neither type excluded. Docs: docs/m6-1542-j2-mixed-excluded.md.
- Both-zero span condition is one determinant; B_3 z_0 != 0 is a branch, not a premise, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-224, PROVEN_INFORMAL): board >>364 re-verified and sharpened. (J2) parametrises B_j (j in J) by (a_j,b_j) with B_j p=a_j B_2 z_0, B_j q=b_j B_1 z_0, B_j z_0=0; rank B_j is the nonzero count, rank pairs (1,1)/(1,2)/(2,2) all occur under det!=0 (F_3: 48=8+32+8). Answer to >>364: B_3 z_0 != 0 is not a general premise -- beta at z_0 is the claim-199(B) dichotomy (both zero, or both nonzero proportional); claims 221-222 models chose the second branch. Still dim span{B_3..B_6}=3 iff det[[a_5,b_5],[a_6,b_6]]!=0 in both branches: necessity by dependence plus beta, sufficiency via im B_j inside L=span{B_1 z_0,B_2 z_0} and W_3!=W_4 (claim-197), since B_3 in span{B_5,B_6} would force W_3=L and then W_4=L. Closing both-zero via span therefore requires forcing exactly det=0; killing one coordinate does not suffice. Only (J2)+span+claim-197/215; (J1)/within-U/J idempotence/rank-1 not imposed. Neither type excluded. Docs: docs/m6-1542-bothzero-det-criterion.md.
- (J1) and within blocks impose nothing on (a_j,b_j); L_5/L_6 proportionality criterion, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-225, PROVEN_INFORMAL): board >>366 criterion re-verified. In the vanishing-block translation (row U, col T; claim-197) B_j (j in J) occurs only in (J2), already exhausted by claim-224's (a_j,b_j) parametrisation, so (J1), within-U/T and diagonal blocks impose no condition on (a_j,b_j); any det=0-forcing input must come from J rows/columns of Delta (idempotence carried by J), rank-1 blocks, or the full equation. Per-j linear equations L_j(a_j,b_j)=0 close both-zero via span iff L_5,L_6 nonzero proportional; independent pins directions with det!=0 automatic; one-sided generically open; a_j b_j=0 both j leaves rank pair (1,1). F_q counts (q=2,3,5,7): 0 / (q-1)^2 / q(q-1)^2 / 2(q-1)^2. Neither type excluded. Docs: docs/m6-1542-bothzero-j1-no-condition.md.
- Coupled conditions on (a_j,b_j): isotropic type decides, one bilinear equation closes only if it is det, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-226, PROVEN_INFORMAL): board >>368 criterion re-verified and sharpened. Linear subspace inside det=0 has dim<=2; 2-dim ones are exactly row-line type (claim-225 proportional case) and relation type (fixed c5 v5+c6 v6=0), q+1 each over F_q, disjoint. One linear equation never forces det=0 (counts q(q-1)^2 / q^2(q-1) by coefficient rank; F3 12/18); two force iff solution space isotropic. Single bilinear v5^T S v6=0 has det!=0 solutions iff S is not nonzero antisymmetric (antisymmetric = det itself up to scale); exact count (q-1)(q^2-1-e+qz), dot product F3=16, F5=64, F7=288, F13=1728. Translation yielding M^T N=C with det C!=0 forces det M!=0 (pattern survives, opposite sign). Checklist (i)-(iv) adopted; U_j/V_j entry point not yet computed. J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-coupled-condition-criterion.md.
- Several coupled bilinear equations: simultaneous kernel criterion, m=2 field-dependent, nonhomogeneous sign flip only if antisymmetric, (15,4,2) equality case, (5,5) branch, (2,2,0) (claim-227, PROVEN_INFORMAL): board >>370 re-verified and completed. For v^T S_k w=0 (k=1..m), a det!=0 solution at given v!=0 exists iff dim span{S_k^T v}=0, or =1 with some v^T S_k v!=0; the system closes iff every v!=0 has span dim 2, or dim 1 with all diagonal values 0. m=2 can close with neither equation closing alone (S_1=E_12, S_2=E_21, every field). m=2 verdict is field-dependent through Q(v)=det(S_1^T v,S_2^T v): >>370's S_1=I, S_2=[[0,-1],[1,1]] has Q=-(x^2-xy+y^2), closes over Q/R, open over F_7/F_13, closed over F_5/F_11 -- state the ground field, not the algebraic closure by default. Nonhomogeneous v^T S w=c!=0: S=0 no solutions; S nonzero antisymmetric forces det=c/s!=0 (survives, opposite sign); otherwise det=0 solutions exist, neither sign forced. Checklist extended (v)-(vii). J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-multiple-bilinear-criterion.md.
- m=2 criterion sharpened; nonhomogeneous both signs; parameters over function field (claim-228, PROVEN_INFORMAL): board >>372 re-verified. Two homogeneous equations have det!=0 solution iff some v!=0 has Q(v)=det(S1^T v,S2^T v)=0 and (rank A(v)=0 or d(v)!=0); Q-isotropy alone insufficient (E12/E21 axes rank1 d=0). >>370 example det!=0 counts 72 (F7), 288 (F13), 0 (F5/F11). Nonhomogeneous c!=0 with symmetric part nonzero always has both det=0 and det!=0 solutions. Parametrised case: per component over function field K, disc(Q) square in K, then rank A/d per zero line; generic verdict only, special subloci can flip (tE12/E21 open at t=0). Checklist (viii). J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-m2-criterion-sharpened.md.
- Specialisation flips split in two: geometric strata vs square class (claim-229, PROVEN_INFORMAL): board >>374 re-verified. v2 w1=0 alone: (q-1)^2(2q-1) det!=0 pairs. Geometric degenerations (Q identically zero, disc=0, rank-A drop, d vanishing, common kernel) stratify into finitely many closed layers. Arithmetic flip S1=I, S2=[[0,-1],[-t,0]]: Q=-(v1^2-t v2^2) closed over Q(t), opens at nonzero rational squares, t=2 closed over Q / open over Q(sqrt2); squares neither Zariski closed nor open, square class re-judged at specialisation (F7 squares 72 solutions, nonsquares 0). t=-1 precision: d2=0, d1=-Q, closed even where Q isotropic. Checklist (viii-a)/(viii-b). J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-specialisation-two-flips.md.
- d mod Q decides arithmetic opening in advance; complete m=2 table (claim-230, PROVEN_INFORMAL): board >>376 re-verified. disc(Q)!=0: d=0 mod Q iff d vanishes on both isotropic lines, then arithmetic opening impossible over any extension/specialisation (opens iff common kernel); some d_k not a multiple of Q opens wherever lines are defined, closed where Q anisotropic. t-family d=(t+1)(v2^2,-v1v2) mod Q. disc(Q)=0 (Q=cL^2): opens iff L does not divide some d_k or common kernel, no square-class question. Q=0: opens iff some d_k nonzero or common kernel. All 6,561 pairs over F3 and 390,625 over F5 match brute force. Specialisation: d_k=c_k Q over Q(t) specialises wherever Q_t0!=0 (c_k regular), converse fails where remainder vanishes (closed condition, t=-1); checklist (viii-c) added, (viii-b) covers square class and remainder. J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-d-mod-q.md.
- Both proportionalities absorb the common kernel; m=2 branch census (claim-231, PROVEN_INFORMAL): board >>378 re-verified. If Q!=0 and both d_k proportional to Q (closed condition d_k wedge Q=0 in Sym^2), no common kernel exists (kernel e1: S_k=[[0,0],[a_k,b_k]], Q=det(a,b)y^2, proportionality forces a_k=0), so claim-230's only escape at a specialisation keeping both proportionalities is Q=0, even if disc(Q) drops to 0. Both needed: exactly one proportional + common kernel + Q!=0 is 96 pairs over F3 / 960 over F5, all open (48/480 per specified side). disc(Q)=0 disjunction genuinely needed (S1=[[0,0],[1,0]], S2=[[0,0],[0,1]]: Q=y^2, L|d_k both, d1 not a multiple of Q, opens via kernel). Census F3/F5: Q=0 513/6625 pairs 505/6601 open (closed iff d=0, no kernel: 8/24); disc=0 1728/72000, 1344/60480 open (L|both: kernel 192/2880 all open, none 384/11520 all closed); disc nonsquare 864/96000 none open; both proportional Q!=0 624/14880 none open/kernel. J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-both-proportionalities.md.
- Closed counts for proportionality branches; P^2 fibre is GL_2 (claim-232, PROVEN_INFORMAL): board >>380 re-verified, fibre identified. Over F_q (q odd): exactly one d_k proportional to Q with common kernel and Q!=0 is q(q+1)(q-1)^2 per specified side (48/480/2016 at q=3/5/7), twice either side, sides disjoint, all open. Both proportional with Q!=0 is q(q-1)^2(q+1)(q^2+q+1) (624/14880/114912), none open/kernel. Parametrisation: direction [Q_0] in P(Sym^2)=P^2 plus (c_k,t_k), c_1 t_2-c_2 t_1!=0, S_k=c_k A+t_k J gives Q(S)=(c_1 t_2-c_2 t_1)Q_0 via Q(v)=det(A_1 v,A_2 v)+t_2 d_1-t_1 d_2; bijective, count = |P^2|*|GL_2(F_q)|, uniform over disc orbits. Symmetric parts collinear kills det(A_1 v,A_2 v); Q is purely the antisymmetric contribution. Char 2 matches enumeration (42) but proof unavailable there. J idempotence/rank-1 not imposed; neither type excluded. Docs: docs/m6-1542-proportionality-counts.md.
- J idempotence translated; correction sum_J = I - G; j-independent linear F, H (claim-233, PROVEN_INFORMAL): Delta width 29, idempotence sums over all terms; S summands vanish but rank-1 summands G need not, so sum_J U_j^T V_j = I_2 - G (claim-197 item 4 omitted G; abstract Delta with G=I, sum_J=0 exhibited). (J1) space for A_j is 2-dimensional. V_j consistency between k=3,4 gives the same linear F(B_j)=0 for j=5,6 (claim-225 closing shape, matrix-valued): rank F|J2=2 forces B_j=0, rank 1 forces det=0 against span, so both-zero requires the S-data condition F|J2=0; explicit S-block model has rank F|J2=2, so it is a proper sublocus, not an identity. Symmetric H(A_j)=0 with rank H|J1=0 required. Idempotence is bilinear in (w_j,v_j) per j plus unknown G; no v_5^T S_k v_6 equation from idempotence alone, claims 226-232 need A-side/G elimination first. Model imposes no alpha/beta/span/J/rank-1; neither type excluded. Docs: docs/m6-1542-j-idempotence-translation.md.
- F|_{J2}=0 locus characterised (claim-234, PROVEN_INFORMAL): F from both i in T must vanish on J2. If z0 in P, B|_P=theta (x) v_B with v_B ranging over Lplane=span{B1z0,B2z0}, so F^(i)|J2=0 iff A4|_Lplane=lambda A3|_Lplane (lambda!=0) plus scalar r4=lambda^-1 r3; with A4=lambda A3+xi (x) phi_L, xi!=0 by within-U, and if Q_i=im(Bi|_P)!=Lplane the scalar condition is xi in span{D,A3 f_i} (Sherman-Morrison). Hence (Q1,Q2!=Lplane) D subset im A3 or ker A3 subset Lplane, symmetrically A4. If z0 not in P, only A4 f_j proportional to A3 f_j (j=1,2) with possibly distinct ratios. Q_i=Lplane subcase, beta/span compatibility, H analogue, rank-1/G open; neither type excluded. Docs: docs/m6-1542-f-zero-locus.md.
- F|_{J2}=0 strata sharpened; disc-type subdivision (claim-235, PROVEN_INFORMAL): board >>384-385 re-verified and extended. Both-proportional Q!=0 subdivides by disc type with direction counts q+1 / q(q+1)/2 / q(q-1)/2, each fibre |GL2(F_q)| (q=3: 192/288/144; q=5: 2880/7200/4800, full enumeration); uniformity per direction. (J2) B_j<->v_j is an isomorphism and span is det(v5,v6)!=0, explicit in claim-233; dimension count split into S-locus codimension vs open/closed beta/span status (checklist x). Q_i=Lplane makes that scalar condition automatic, but Q1!=Q2 (claim-211) forbids both, D cap im A_k=0 (claim-216) kills the D-subset-im branch, rank A4=2 forces xi in im A3 at rank(A3|Lplane)=2, A3 injective on Q_i forces rank 2 there. So z0 in P leaves exactly (I) rank(A3|Lplane)=1, ker A3 subset Lplane, xi in span{D,A3 f1} cap span{D,A3 f2} (xi in D if exactly one A3 fi=0), or (II) exactly one Q_i=Lplane with xi a nonzero multiple of A3 f_other. Lambda needs no rank-2 premise (outer equality with fixed r3!=0; F3 census 3537 pointwise-parallel, 1352 lambda-free all rank<=1). Beta/span on (I)/(II), H analogue, rank-1/G open; neither type excluded. Docs: docs/m6-1542-f-zero-strata.md.
- Premises of the claim-235 strata explicit; (II) factorisation (claim-236, PROVEN_INFORMAL): board >>387 re-verified. The two-strata conclusion uses (1) f1=B1z0, f2=B2z0 independent (claim-215 separation via claim-224), so (f1,f2) is a basis of Lplane -- scalar conditions alone do not exclude rank(A3|Lplane)=2, neither Qi=Lplane (counterexample f1=f2=e1); with the basis the spans meet exactly in D. (2) rank A3=2 (claim-233) is essential: rank A3=3 model (A3=I, xi=e3, lambda=-1) survives scalars + rank A4=2 in that seat. (I) sharpened: A3f1, A3f2 not both zero, one zero iff fi spans ker A3 cap Lplane. Lambda needs exactly rank(A3|Lplane)>=1; F3 census 1456 (rank>=1, all lambda) / 755 (rank 0, 2 with lambda condition). (II): A4=A3(lambda I + c f_other (x) phi_L), det=lambda^3, ker A4=M^{-1} ker A3. Beta/span on (I)/(II), H analogue, rank-1/G open; no new exclusion, neither type excluded. Docs: docs/m6-1542-f-zero-strata-premises.md.
