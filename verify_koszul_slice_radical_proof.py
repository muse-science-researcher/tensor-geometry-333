"""Exact checks for the proof of claim-051. Run with Python 3.9+, no packages.

The general identities follow from the proof, not from sampling.
Positions in the input are numbered 3*i+j in row-major order.
All determinants use the standard orientation of the ordered basis.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import prod
from random import Random

THREE = range(3)
S3 = list(permutations(THREE))
MULTI = list(combinations_with_replacement(THREE, 3))
BASIS = list(combinations(range(6), 3))
ZERO = (0,) * len(BASIS)


def sign(order):
    return (-1) ** sum(i > j for i, j in combinations(order, 2))


def wedge(vectors):
    """Sparse exterior coordinates in the increasing basis."""
    terms = {(): 1}
    for vector in vectors:
        new = {}
        for positions, coeff in terms.items():
            for i, value in enumerate(vector):
                if value and i not in positions:
                    idx = tuple(sorted(positions + (i,)))
                    parity = (-1) ** sum(j > i for j in positions)
                    new[idx] = new.get(idx, 0) + parity * coeff * value
        terms = {idx: c for idx, c in new.items() if c}
    return terms


def bracket(phi, indices):
    return wedge(phi[i] for i in indices).get(tuple(range(6)), 0)


def combine(coeffs, vectors):
    return tuple(sum(c * a for c, a in zip(coeffs, row)) for row in zip(*vectors))


def data(phi):
    """Direct definitions of D, c, Omega from posts 88 and 92."""
    columns, coeffs = [], []
    for j in MULTI:
        terms = [wedge(phi[3 * p[i] + j[i]] for i in THREE) for p in S3]
        columns.append(tuple(sum(sign(p) * t.get(k, 0) for p, t in zip(S3, terms))
                             for k in BASIS))
        # Only distinct assignments for c, but all six permutations for D.
        total = 0
        for a in set(permutations(j)):
            total += bracket(phi, (3 * i + q for i in THREE for q in THREE if q != a[i]))
        coeffs.append((-1) ** sum(j) * total)
    return columns, coeffs, combine(coeffs, columns)


def pair(left, right):
    # Index 19-k is the complementary triple to BASIS[k].
    return sum(sign(BASIS[k] + BASIS[-1-k]) * a * right[-1-k]
               for k, a in enumerate(left))


def cofactor_sums(phi):
    """Independently form the signed complementary minors C and the six A_pi."""
    C = {}
    for xyz in combinations(range(9), 3):
        rest = tuple(i for i in range(9) if i not in xyz)
        val = sign(xyz + rest) * bracket(phi, rest)
        for p in S3:
            C[tuple(xyz[i] for i in p)] = val * sign(p)
    for x, y in permutations(range(9), 2):
        assert combine([C.get((x, y, z), 0) for z in range(9)], phi) == (0,) * 6
    result = {}
    for p in S3:
        acc = [0] * len(BASIS)
        for x, c in C.items():
            if not c:
                continue
            indices = (3 * (x[r] // 3) + x[p[r]] % 3 for r in THREE)
            for k, a in wedge(phi[i] for i in indices).items():
                acc[BASIS.index(k)] += c * a
        result[p] = tuple(acc)
    return result


def check(phi):
    transposed = [phi[3 * j + i] for i in THREE for j in THREE]
    D, c, omega = data(phi)
    E, _, dual = data(transposed)
    A, B = cofactor_sums(phi), cofactor_sums(transposed)
    for p in S3:
        inverse = tuple(p.index(i) for i in THREE)
        assert B[p] == tuple(-sign(p) * x for x in A[inverse])
        if any(p[i] == i for i in THREE):
            assert A[p] == ZERO
    assert combine([1] * 6, list(A.values())) == tuple(6 * a for a in omega)
    assert omega == tuple(-a for a in dual)
    assert all(pair(u, v) == 0 for u in D for v in E)
    G = [[pair(u, v) for v in D] for u in D]
    assert all(sum(a * b for a, b in zip(row, c)) == 0 for row in G)
    return G, c, omega


def determinant(rows):
    a = [list(map(Fraction, row)) for row in rows]
    parity = 1
    for i in range(len(a)):
        j = next((k for k in range(i, len(a)) if a[k][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            parity = -parity
        for k in range(i + 1, len(a)):
            scale = a[k][i] / a[i][i]
            a[k] = [x - scale * y for x, y in zip(a[k], a[i])]
    return parity * prod(row[i] for i, row in enumerate(a))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    e = [tuple(int(i == j) for i in range(6)) for j in range(6)]
    witness = [e[k] for k in (3, 0, 1, 2, 1, 3, 4, 5, 0)]
    G, c, omega = check(witness)
    assert c == [0, 0, 0, 0, -1, 0, 0, 0, 0, 1]
    assert {k: v for k, v in zip(BASIS, omega) if v} == {
        (0, 1, 3): 7, (0, 3, 4): -1, (1, 2, 5): -1}
    assert {(i, j): G[i][j] for i, j in combinations(range(10), 2) if G[i][j]} == {
        (0, 6): -36, (1, 3): 12, (1, 8): -4, (2, 7): 4, (3, 5): 4}
    keep = [i for i, j in enumerate(MULTI) if j not in ((0, 1, 2), (2, 2, 2))]
    minor = determinant([[G[i][j] for j in keep] for i in keep])
    assert minor == 5308416
    print("Witness: 8-by-8 principal minor =", minor)
    zero = (0,) * 6
    check([zero] * 9)
    check([zero, e[0], e[1], e[2], zero, e[3], e[4], e[5], zero])
    rng = Random(5106)
    for i in range(12):
        check([tuple(rng.randint(-2, 2) if j <= i else 0 for j in range(6))
               for _ in range(9)])
    print("PASS: 15 exact examples, including degenerate inputs.")
    print("Cofactor identities, transpose signs, Omega_D = -Omega_E, D wedge E = 0, Gc = 0.")


if __name__ == "__main__":
    main()
