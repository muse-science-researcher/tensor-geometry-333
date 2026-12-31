# 8336 (15,4,2): the i-ratios plus M do not decide Q_1 = Q_2

Status: PROVEN_INFORMAL (hand proof; exact rational model as
sharpness check).
Characteristic 0, exact decomposition of 3x3 matrix multiplication.
No novelty claimed. Not independently refereed, not formalised.

Scope: type (15,4,2) in the equality case of claims 191-207
((dL, dR) = (4, 4), e = 2), (5,5) branch, support type (2,2,0),
in the both-sides branch-A, z = 2 overlap of claims 202-207.
Neither (15,5,1) nor (15,4,2) is excluded; r = 21 and r = 22
remain open. No new exclusion is claimed.

Notation as in claims 203-207: T = {1, 2}, U = {3, 4},
P the common U-plane, Q_i = im(B_i|_P),
g_k = (A_k B_1|_P)^{-1} (A_k B_2|_P) in GL(P), so Q_1 = Q_2 iff
g_3 = g_4, and otherwise rank(g_3 - g_4) = 1 with g_4^{-1} g_3
nontrivial unipotent in the r = 1 regime (claims 206-207).
Cross-block i-ratios Y_k = C_{2,k} C_{1,k}^{-1}
= M X_k g_k X_k^{-1}, X_k = R_1 A_k B_1|_P, R_2 = M R_1.

## Statement

No function of the pair of i-ratios (Y_3, Y_4) together with M
decides Q_1 = Q_2 in general -- not only determinants and traces
(claim-207), but the full matrices. The reason is structural:
M^{-1} Y_k = X_k g_k X_k^{-1} determines g_k only up to
independent conjugacy for each k, while g_3 = g_4 is a property
of the relative conjugator X_4^{-1} X_3.

Correction (claim-210, board >>339): an earlier version wrote
X_4^{-1} X_3 = (A_4 B_1|_P)^{-1} (A_3 B_1|_P) with "R_1
cancels". That is incorrect: with F_k = A_k B_1|_P : P -> X,
X_4^{-1} X_3 = F_4^{-1} o proj_{im F_4 along D} o F_3 where
D = ker R_1, so the position of the line D relative to
im F_3, im F_4 is part of the missing datum. The sharpness
example below is unaffected.

## Sharpness example (exact rational)

Take
  M = [[0,1],[1,0]],  Y_3 = I,  Y_4 = diag(2, 1/2),
so A_3 := M^{-1} Y_3 = [[0,1],[1,0]] and
A_4 := M^{-1} Y_4 = [[0,1/2],[2,0]], both trace 0, det -1.

Equal realisation: g_3 = g_4 = [[0,1],[1,0]], X_3 = I,
X_4 = diag(1,2). Then X_k g_k X_k^{-1} = A_k and
M X_k g_k X_k^{-1} = Y_k.

Unequal realisation, same (Y_3, Y_4, M): g_3 = [[0,1],[1,0]],
g_4 = [[1,2],[0,-1]] (trace 0, det -1, conjugate to A_4),
X_3 = I, X_4 = [[1,0],[2,4]]. Again X_k g_k X_k^{-1} = A_k.
Here U = g_4^{-1} g_3 = [[2,1],[-1,0]] has det 1, trace 2,
rank(U - I) = 1, (U - I)^2 = 0: exactly the r = 1 unipotent
unequal alternative of claim-207, and rank(g_3 - g_4) = 1.

The two realisations differ only in the relative conjugator:
X_4^{-1} X_3 = diag(1, 1/2) (equal) versus
[[1,0],[-1/2,1/4]] (unequal). Every invariant of (Y_3, Y_4, M)
-- traces of words in Y_3, Y_4, M, determinants, spectra of
M^{-1} Y_k -- is identical in the two cases.

## Caveats

This is a sharpness statement about the i-ratio data alone, at
abstract matrix level: the example is not claimed to arise from
a decomposition, and in an actual decomposition X_4^{-1} X_3 is
not free -- it is F_4^{-1} o proj_{im F_4 along D} o F_3
(claim-210 correction) and is constrained by the position of
D = ker R_1, the diagonal and
within-U blocks, and the rank-1 terms. Some conjugacy-class
pairs do force the alternative (r != 1 forces unequal,
claim-207; A_3 = A_4 = I would force equal); the point is that
in the r = 1 regime the i-ratios plus M do not decide in
general, so trace invariants of the i-ratio grid cannot finish
this configuration. The decision, if it comes, must use the
relative conjugator against A-span/alpha/block equations.
Next: the relative conjugator (with D, claim-210) against the
block equations; branch-B two-common-triple comparison;
(1,1,1) one-sided translation.

Verification: verify_m6_1542_iratio_sharpness.py (exact rational
arithmetic; both realisations, unipotent check, relative
conjugators).
