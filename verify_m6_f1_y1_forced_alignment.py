"""Verify claim-151: forced-zero coordinates are C_s alignments, and the
distinct coefficient-pattern count behind claim-150's 192 cases.

Case A1 of the (15,5,1) y=1 branch (claims 146-150).  Two checks.

1. Distinct patterns (8336 >>238): claim-150 counted 192 parameter cases
   (24 beta supports touching >=2 groups x beta_6 in {0,1} x alpha_6
   generic/parallel-to-one-u_g).  When beta_6=0 the four alpha_6 choices
   give the same coefficient pattern of (**), so the distinct patterns
   number 24*5=120 and the forced-count distribution over them is
   0:84, 1:28, 2:8 (vs 114/46/32 over parameter cases).  The script
   deduplicates the actual rational row matrices and recounts.

2. Alignment dictionary: for a singular term s with beta_s != 0, group
   h=h(s), other groups g,g', write xi_s = x_g e_g + x_{g'} e_{g'}
   modulo K d_h (e_g the d-basis, d_h = e_h), with C_s xi_s = z_1 != 0,
   ker C_s = K e_h, rank C_s = 2.  Then
       x_g = 0   iff   C_s e_{g'} is parallel to z_1 (and nonzero),
   and in that case x_{g'} != 0.  Proof: if x_g=0 then
   z_1 = x_{g'} C_s e_{g'} with x_{g'} != 0 by pair-nonvanishing
   (claim-149); conversely if C_s e_{g'} || z_1 and x_g != 0 then
   C_s e_g = (z_1 - x_{g'} C_s e_{g'})/x_g || z_1 as well, so
   im C_s = K z_1, contradicting rank 2.
   Hence a forced-zero coordinate (s,A) of claim-150 (R_B=2, s the sole
   support term in B, C untouched) is exactly the alignment
   C_s e_C || z_1, with the partner coordinate (s,C) != 0; when two
   coordinates are forced (beta_6=0, one support term in each touched
   group) both terms satisfy C e_C || z_1 for the same untouched
   direction e_C.  The script checks the equivalence on random rational
   rank-2 C_s with prescribed kernel, including constructed aligned
   cases, and checks the forced-coordinate conclusion over all 120
   distinct patterns.

Abstract rational linear algebra only; not a decomposition construction.
"""
import itertools
import random
from fractions import Fraction

GROUPS = [0, 0, 1, 1, 2]
COORDS = [(s, g) for s in range(5) for g in range(3) if g != GROUPS[s]]
COORDS += [(5, g) for g in range(3)]
IDX = {c: i for i, c in enumerate(COORDS)}


def rows(beta, beta6, alpha6):
    mat = [[Fraction(0)] * len(COORDS) for _ in range(3)]
    for s in range(5):
        for g in range(3):
            if g != GROUPS[s]:
                mat[g][IDX[(s, g)]] = beta[s]
    for g in range(3):
        if alpha6 is None or alpha6 != g:
            mat[g][IDX[(5, g)]] = beta6
    return mat


def forced(mat):
    out = []
    for g in range(3):
        nz = [COORDS[i] for i, x in enumerate(mat[g]) if x != 0]
        if len(nz) == 1:
            out.append(nz[0])
    return sorted(out)


def check_distinct_patterns():
    patterns = {}
    for mask in range(32):
        supp = {s for s in range(5) if mask >> s & 1}
        if len({GROUPS[s] for s in supp}) < 2:
            continue
        beta = [Fraction(1) if s in supp else Fraction(0) for s in range(5)]
        for beta6 in (Fraction(0), Fraction(1)):
            for alpha6 in (None, 0, 1, 2):
                mat = rows(beta, beta6, alpha6)
                key = tuple(tuple(r) for r in mat)
                patterns.setdefault(key, (supp, beta6, mat))
    assert len(patterns) == 120, len(patterns)
    dist = {}
    for supp, beta6, mat in patterns.values():
        f = forced(mat)
        dist[len(f)] = dist.get(len(f), 0) + 1
        # Forced coordinates: partner coordinate is in the untouched
        # group's row and is never forced (claim-150 / >>238).
        touched = {GROUPS[s] for s in supp}
        for s, g in f:
            assert len(touched) == 2
            untouched = ({0, 1, 2} - touched).pop()
            partner = (s, untouched)
            assert partner in COORDS and partner not in f
            assert GROUPS[s] in touched and g in touched
    assert dist == {0: 84, 1: 28, 2: 8}, dist
    return dist


def parallel(v, w):
    return all(v[i] * w[j] == v[j] * w[i]
               for i in range(3) for j in range(3))


def check_alignment(trials=600):
    rng = random.Random(20261228)
    z1 = [Fraction(1), Fraction(2), Fraction(-1)]
    aligned = 0
    for trial in range(trials):
        h = trial % 3
        g, gp = [x for x in range(3) if x != h]
        # Columns of C in the d-basis: C e_h = 0; C e_g, C e_gp random
        # in a plane through z_1, spanning it (rank 2).
        w = [Fraction(rng.randint(-3, 3)) for _ in range(3)]
        if parallel(w, z1):
            continue
        def combo(a, b):
            return [a * z1[i] + b * w[i] for i in range(3)]
        a = Fraction(rng.randint(-2, 2))
        if trial % 3 == 0:
            # Aligned case: C e_gp || z_1.
            col_gp = combo(Fraction(rng.randint(1, 3)), Fraction(0))
            col_g = combo(a, Fraction(1))
        elif trial % 3 == 1:
            col_g = combo(Fraction(rng.randint(1, 3)), Fraction(0))
            col_gp = combo(a, Fraction(1))
        else:
            # det = 2a - (2a+1) = -1 != 0, so rank 2.
            col_g = combo(a, Fraction(1))
            col_gp = combo(2 * a + 1, Fraction(2))
        cols = {h: [Fraction(0)] * 3, g: col_g, gp: col_gp}
        # Solve x_g col_g + x_gp col_gp = z_1 in basis (z_1, w):
        # col = a z_1 + b w; recover (a,b) from two independent coords.
        def ab(col):
            for i, j in itertools.combinations(range(3), 2):
                det = z1[i] * w[j] - z1[j] * w[i]
                if det != 0:
                    a = (col[i] * w[j] - col[j] * w[i]) / det
                    b = (z1[i] * col[j] - z1[j] * col[i]) / det
                    assert combo(a, b) == col
                    return a, b
            raise AssertionError
        ag, bg = ab(col_g)
        agp, bgp = ab(col_gp)
        det = ag * bgp - agp * bg
        assert det != 0  # rank 2
        x_g = bgp / det
        x_gp = -bg / det
        assert [x_g * col_g[i] + x_gp * col_gp[i] for i in range(3)] == z1
        assert not (x_g == 0 and x_gp == 0)  # pair-nonvanishing
        assert (x_g == 0) == (parallel(col_gp, z1) and any(col_gp)), trial
        assert (x_gp == 0) == (parallel(col_g, z1) and any(col_g)), trial
        if x_g == 0:
            aligned += 1
            assert x_gp != 0
    assert aligned > 0
    return aligned


def main():
    dist = check_distinct_patterns()
    aligned = check_alignment()
    print(f"PASS claim-151: 120 distinct coefficient patterns, "
          f"forced-count distribution {dist}; coordinate x_g=0 iff "
          f"C_s e_g' parallel z_1 (aligned cases seen: {aligned}); "
          "forced (s,A) is the alignment C_s e_C || z_1 with partner "
          "(s,C) != 0")


if __name__ == "__main__":
    main()
