# Numerical decomposition search — observations

Exploration only. These are numerical observations, not proofs:
failure to find a rank-22 decomposition says nothing about whether
one exists, and a small residual would still require exact
rationalisation plus a Lean check (the Laderman pipeline in this
package) to count as an upper bound.

Setup: CP decomposition of ⟨3,3,3⟩ over ℝ, convention matching
`lean/TensorGeometry.lean`. ‖T‖ = 5.196152. Fixed seed 20261216.

- `als_search.py` (alternating least squares): unusable on this
  tensor — Gram matrices are too ill-conditioned; iterates diverge
  or collapse to zero. The pipeline itself was sanity-checked
  (residual 0 at the Laderman factors).
- `lm_search.py` (Levenberg–Marquardt on all 27R parameters, 729
  residuals): pipeline validated by recovering a perturbed
  Laderman decomposition (R = 23) to residual 1.4e-5.
  - R = 22, 8 random initialisations: best residual 2.216,
    all runs stall well above zero.
  - R = 22, drop-one-term initialisations from Laderman (delete
    one term, deletion residual as low as 1.0): LM does not
    improve on 1.000000. The resulting factor arrays are in
    `lm_r22_drop*.npy` (suffix = index of the dropped term).
  - R = 21, 20 random initialisations are included in the script
    run; no near-zero residual was observed.

Next steps would need structured initialisations (symmetry
ansätze) rather than more random restarts.
