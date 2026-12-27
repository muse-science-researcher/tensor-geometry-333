"""Verify claim-150: which of the 13 coordinates of (**) can be forced zero.

Case A1 of the (15,5,1) y=1 branch (claims 146-149).  The three equations
(**) have pairwise disjoint supports over the 13 coordinates, so a
coordinate is forced zero on the solution space V iff it carries the
unique nonzero coefficient of its row.  The script enumerates, over the
rationals, every beta support touching >=2 of the groups 2+2+1
(24 supports), beta_6 in {0,1} and alpha_6 generic or parallel to one
u_g (4 cases), 192 cases in all, and checks:

1. The forced-zero coordinates are exactly those predicted by the
   row-wise sole-coefficient criterion, and they match the closed form:
   - R_B = 3 (beta support touches all three groups): none forced.
   - R_B = 2 (touched groups A, B; untouched C): a forced coordinate
     can only sit in row A (resp. B), only when |supp cap B| = 1
     (resp. |supp cap A| = 1), and only when the beta_6 term is absent
     from that row (beta_6 = 0 or alpha_6 parallel to u_row).
     Row C never forces (its singular coefficients are the whole
     support, of size >= 2).  Hence at most 2 forced coordinates, and
     2 occurs only for beta_6 = 0 with exactly one support term in
     each touched group.
   - No xi_6 coordinate is ever forced; no beta_s != 0 pair has both
     coordinates forced.
2. In every case V contains a rational point where every non-forced
   coordinate is nonzero (generic-point search over a nullspace basis;
   the hand proof is the finite union of proper hyperplanes, char 0).
   In particular for R_B = 3 all 13 coordinates can be nonzero at once.

Abstract rational linear algebra only; not a decomposition construction.
"""
import itertools
from fractions import Fraction

GROUPS = [0, 0, 1, 1, 2]
COORDS = [(s, g) for s in range(5) for g in range(3) if g != GROUPS[s]]
COORDS += [(5, g) for g in range(3)]
IDX = {c: i for i, c in enumerate(COORDS)}


def rows(beta, beta6, alpha6):
    """alpha6: None = generic, else g with alpha_6 parallel to u_g."""
    mat = [[Fraction(0)] * len(COORDS) for _ in range(3)]
    for s in range(5):
        for g in range(3):
            if g != GROUPS[s]:
                mat[g][IDX[(s, g)]] = beta[s]
    for g in range(3):
        if alpha6 is None or alpha6 != g:
            mat[g][IDX[(5, g)]] = beta6
    return mat


def nullspace(mat):
    m = [row[:] for row in mat]
    pivots = []
    r = 0
    for c in range(len(m[0])):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(len(mat[0])) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * len(mat[0])
        v[f] = Fraction(1)
        for i, p in enumerate(pivots):
            v[p] = -m[i][f]
        basis.append(v)
    return basis


def forced_by_matrix(mat):
    out = []
    for g in range(3):
        nz = [COORDS[i] for i, x in enumerate(mat[g]) if x != 0]
        if len(nz) == 1:
            out.append(nz[0])
    return sorted(out)


def forced_closed_form(supp, beta6, alpha6):
    touched = sorted({GROUPS[s] for s in supp})
    if len(touched) == 3:
        return []
    a, b = touched
    out = []
    for row, other in ((a, b), (b, a)):
        inside = [s for s in supp if GROUPS[s] == other]
        beta6_absent = beta6 == 0 or alpha6 == row
        if len(inside) == 1 and beta6_absent:
            out.append((inside[0], row))
    return sorted(out)


def main():
    cases = 0
    dist = {}
    for mask in range(32):
        supp = {s for s in range(5) if mask >> s & 1}
        if len({GROUPS[s] for s in supp}) < 2:
            continue
        beta = [Fraction(1) if s in supp else Fraction(0) for s in range(5)]
        for beta6 in (Fraction(0), Fraction(1)):
            for alpha6 in (None, 0, 1, 2):
                cases += 1
                mat = rows(beta, beta6, alpha6)
                forced = forced_by_matrix(mat)
                assert forced == forced_closed_form(supp, beta6, alpha6), (
                    supp, beta6, alpha6, forced)
                assert all(s < 5 for s, _ in forced)
                for s in supp:
                    pair = [(s, g) for g in range(3) if g != GROUPS[s]]
                    assert not all(c in forced for c in pair)
                dist[len(forced)] = dist.get(len(forced), 0) + 1
                # Generic point of V: all non-forced coordinates nonzero.
                basis = nullspace(mat)
                assert len(basis) == 10
                forced_idx = {IDX[c] for c in forced}
                found = False
                for coeffs in itertools.product(range(1, 8), repeat=3):
                    # vary first 3 basis coefficients, fix the rest at 1
                    full = list(coeffs) + [1] * (len(basis) - 3)
                    v = [sum(full[k] * basis[k][i] for k in range(len(basis)))
                         for i in range(len(COORDS))]
                    if all(v[i] != 0 for i in range(len(COORDS))
                           if i not in forced_idx):
                        assert all(v[i] == 0 for i in forced_idx)
                        found = True
                        break
                assert found, (supp, beta6, alpha6)
    assert cases == 192, cases
    assert dist == {0: 114, 1: 46, 2: 32}, dist
    print(f"PASS claim-150: {cases} cases, forced-count distribution {dist}; "
          "R_B=3 none forced, R_B=2 at most 2; generic point of V has "
          "every non-forced coordinate nonzero")


if __name__ == "__main__":
    main()
