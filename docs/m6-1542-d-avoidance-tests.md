# 8336 (15,4,2): D-avoidance collapses to at most 4 planes, ell tests by type

Status: PROVEN_INFORMAL (hand proof; exact rational models in
verify_m6_1542_d_avoidance_tests.py). Characteristic 0. No novelty
claimed. Not independently refereed, not formalised.

Scope: as claim-215 -- type (15,4,2), equality case, (5,5) branch,
support (2,2,0), both-sides branch-A z=2 overlap. Prompted by board
post >>351, re-verified and extended here. Neither (15,5,1) nor
(15,4,2) is excluded. Notation as claim-215; U = {3,4}, cross blocks
C_{i,k} = -R_i A_k B_i|_P L_k invertible (i in T, k in U), rank
A_k = 2 and A_k injective on Q_1 and Q_2 (plane rank table).

## Result (board >>351, verified)

D avoids at most four planes, not six: the two cross planes
im A_3, im A_4 and the two diagonal planes A_1(Q_1), A_2(Q_2).

Proof: C_{i,k} invertible makes R_i injective on A_k(Q_i) (B_i(P)
= Q_i, L_k onto P), so D = ker R_i meets A_k(Q_i) only in 0. But
A_k has rank 2 and is injective on the plane Q_i, so A_k(Q_i) is a
plane inside im A_k, hence A_k(Q_1) = A_k(Q_2) = im A_k: the cross
side contributes one plane per k, not one per (i,k). Together with
the diagonal conditions D cap A_i(Q_i) = 0 (i in T) that is at most
four planes. QED

Answer to >>351's question: yes, the cross block reads
C_{i,k} = -R_i A_k B_i|_P L_k; sign and L_k do not affect the
avoidance reading.

## Extension: the test table by zero pattern

Write ell_j for the left kernel of a rank-2 A_j (ell_j A_j = 0).
In every pattern the cross conditions are exactly the two tests
ell_3(D) != 0, ell_4(D) != 0 (D cap im A_k = 0 iff ell_k(D) != 0),
the same for both i. The diagonal side splits by pattern
(claim-215: rank A_i = 3 iff A_i B_s|_{P_i} != 0):

- Both-nonzero: D = K A_1 B_2 z_0 = K A_2 B_1 z_0 is pinned, and
  both diagonal avoidances are automatic: A_1 is injective
  (rank 3) and B_2 z_0 not in Q_1 gives A_1 B_2 z_0 not in
  A_1(Q_1); symmetrically for A_2. Only the two cross tests
  ell_3(A_1 B_2 z_0) != 0, ell_4(A_1 B_2 z_0) != 0 remain, and
  they are genuine tests, not automatic (model variant with im
  A_3 containing D, same injectivity data).
- Mixed (say A_1 B_2|_{P_1} != 0, A_2 B_1|_{P_2} = 0): D pinned
  as above, diagonal-1 automatic as above; rank A_2 = 2 and
  A_2(Q_2) = im A_2, so diagonal-2 is the extra test
  ell_2(D) != 0. Genuine, not automatic: an A_2 with the same
  kernel K B_1 z_0 and Q_2-injectivity but im A_2 containing D
  exists at the A/B/P/D level (exact model), so this test is
  exactly where the R-structure bites in the mixed pattern.
- Both-zero: rank A = (2,2), A_i(Q_i) = im A_i, all four planes
  are im A_1, ..., im A_4 and D is unpinned: the conditions are
  ell_i(D) != 0 for i = 1..4, an open condition on the projective
  plane of lines (finite union of lines avoided, characteristic
  0), always solvable. D's existence is no obstacle in this
  pattern; only J / rank-1 coupling can pin D. (Coinciding
  im A_i only shrink the list.)

So the R-coupling, which in claim-214 killed the one-sided equal
branches outright, here reduces to: two cross ell tests in every
pattern, plus one diagonal ell test in the mixed pattern, plus
nothing (beyond openness) in the both-zero pattern.

## Caveats / next

Equality-case/(5,5)/(2,2,0)/both-sides branch-A z=2 only; necessary
conditions, not an exclusion: neither type is excluded and r=21/r=22
stay open in general. Models are at the A/B/P/D level (no alpha/beta
span, J, or rank-1 terms). Next: compute the ell_3, ell_4 pairings
against the pinned D candidate under alpha/beta span conditions --
whether the two cross tests vanish identically or are open is the
next discriminator; both-zero D-pinning via J/rank-1; branch-B
triple; (1,1,1) one-sided translation.
