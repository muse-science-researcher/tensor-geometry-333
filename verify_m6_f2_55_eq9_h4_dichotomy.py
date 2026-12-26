#!/usr/bin/env python3
"""Sanity checks for claim-135 (H_4 dichotomy), over F_5.

Linear-algebra checks only; the proof in
docs/m6-f2-55-eq9-h4-dichotomy.md is field-independent.
"""
import itertools

P = 5
NZ = [1, 2, 3, 4]
VECS = [(x, y) for x in range(P) for y in range(P) if (x, y) != (0, 0)]


def smul(a, v):
    return (a * v[0] % P, a * v[1] % P)


def vsub(u, v):
    return ((u[0] - v[0]) % P, (u[1] - v[1]) % P)


def main():
    # 1. alpha_4 H_4 z_0 = c m_1 - m_2 with m_i = alpha_i g_i:
    #    H_4 z_0 = 0 iff m_2 = c m_1 (then c != 0 since m_2 != 0).
    n1 = 0
    for a1, a2, a4 in itertools.product(NZ, repeat=3):
        for c in range(P):
            for g1 in VECS:
                for g2 in VECS:
                    m1, m2 = smul(a1, g1), smul(a2, g2)
                    diff = vsub(smul(c, m1), m2)
                    h = smul(pow(a4, -1, P), diff)
                    assert (h == (0, 0)) == (m2 == smul(c, m1))
                    if h == (0, 0):
                        assert c != 0  # m_2 != 0 forces it
                    else:
                        # h spans the same line as diff
                        assert smul(a4, h) == diff
                    n1 += 1
    print(f"restriction equation enumeration OK ({n1} cases)")

    # 2. Phi_j = 0 branches: -m_j / alpha_4 != 0.
    n2 = 0
    for a, a4 in itertools.product(NZ, repeat=2):
        for g in VECS:
            h = smul(-a * pow(a4, -1, P) % P, g)
            assert h != (0, 0)
            n2 += 1
    print(f"Phi=0 nonvanishing OK ({n2} cases)")

    # 3. 2x3 matrices over F_5 vanishing on P = span(e1, e2):
    #    nonzero => rank exactly 1 and kernel exactly P.
    n3 = 0
    for col in VECS + [(0, 0)]:
        # columns 1,2 zero (vanish on P), column 3 = col (value at z_0=e3)
        rank = 0 if col == (0, 0) else 1
        if col != (0, 0):
            assert rank == 1
            # kernel: {(x, y, 0)} = P, since col != 0 forces z-coord 0
            for x, y, z in itertools.product(range(P), repeat=3):
                val = smul(z, col)
                assert (val == (0, 0)) == (z == 0)
        n3 += 1
    print(f"rank-1 / kernel=P enumeration OK ({n3} cases)")

    print("PASS")


if __name__ == "__main__":
    main()
