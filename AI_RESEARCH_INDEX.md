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
- Upper bound 23 (Laderman) and flattening bound 9: PROVEN_FORMAL.
- Substitution-method counting frame and coordinate/scaled
  flattening-profile theory: PROVEN_FORMAL (infrastructure, not 19/21).
- Rank-22 decomposition: not found; searches stall (EXPERIMENTS.json).
- Exact rank: CONJECTURED 22, unproven either way.

## 4. Most important results here
Machine-checked range 9 ≤ R ≤ 23 over ℚ; restriction monotonicity;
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
PROVEN_FORMAL = Lean-checked, no sorry, standard axioms only.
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
