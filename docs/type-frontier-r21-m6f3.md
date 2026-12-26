# r=21 type frontier after claims 124/125 (claim-126)

Bookkeeping synthesis, 2026-12-26. No new proof. Characteristic 0.
Type-table feasibility does not assert that a decomposition exists;
general lower bound 22 is not proved. Machine-verified range 15-23
(claim-017) and Ivanov R>=21 (expert review unconfirmed) are separate.

## Frontier

`verify_type_frontier_r21_m6f3.py` PASS:

- Open one-direction types: 227 of 253 (225 with m>=7, plus the two
  m=6 residuals (15,5,1) and (15,4,2); (15,3,3) excluded by
  claim-124, (15,4,2) only partially excluded by claim-125).
- Three directions: 227^3 = 11,697,083 ordered triples; infeasible
  exactly 15, the claim-103 (15,4,2) large-f corner (partners
  (0,0,21), (0,1,20), (1,0,20), all m>=20). Removing (15,3,3)
  creates no new infeasibility.
- m=(6,6,6): 8 residual triples (2^3), all type-feasible.
- If both residuals close: 225 open types, 225^3 = 11,390,625
  triples, infeasible 0 (the (15,4,2) corner itself disappears).

## Incidence reading (claim-122, section 2)

`incidence n` in `verify_8336_m6.py` is indexed by n2 = 6-f, the
number of rank-2 terms among the six chosen: n2=6 (f=0) UNSAT,
n2=5 (f=1) and n2=4 (f=2) SAT. So incidence propositional logic alone
closes neither residual; f=3 (n2=3) fell to the projection argument
of claim-124, not to incidence. The residuals need the extra
kernel/relation conditions (claim-125 for f=2; f=1 untouched).

## Where is claim-125's same-kernel pair, and does it bind coupling?

The pair lies among the four rank-2 terms I of the (15,4,2)
direction, never among the two invertible terms J (zero kernel).
Precisely (docs/m6-f2.md): in branch (a,b)=(4,5), B's unique relation
touches exactly two singular terms, which share the image plane P
(same left kernel n) and have different right kernels D; in branch
(5,5), A's relation support shares a right kernel D (with independent
left kernels) and B's support is the mirror. So "same right or left
kernel" is a condition inside the C-factor of that one direction.

It does not, by itself, enlarge the 15 infeasible triples: the
large-f partners constrain the *other* factors' rank types, and a
pair sharing a C-kernel can still have rank 3 in another factor
(at most one of the 21 terms is rank 1 there). Any strengthening
would need a cross-direction argument tying the pair's A/B factors
to the partner types; none is currently proved. The 15 remains a
pure type count.

Next: eliminate the two (15,4,2) branches (docs/m6-f2.md section 5
gives the (4,5) coefficient equations to impose simultaneously), or
extend the projection method to f=1 (h=13).
