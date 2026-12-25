"""Elementary checks accompanying 8336_defect_one.md. Run without -O.
No dependencies. These are checks of the boundary examples and the profile
counts, not a search for decompositions or a proof of the geometric lemma.
"""
from itertools import product


def tr(A):
    return list(map(list, zip(*A)))


def mul(A, B):
    assert len(A[0]) == len(B)
    return [[sum(x*y for x, y in zip(r, c)) for c in tr(B)] for r in A]


def chain(*factors):
    out = factors[0]
    for f in factors[1:]:
        out = mul(out, f)
    return out


def add(A, B):
    assert len(A) == len(B) and len(A[0]) == len(B[0])
    return [[x+y for x, y in zip(r, s)] for r, s in zip(A, B)]


def rank(A):
    rows = [row[:] for row in A]
    k = 0
    for c in range(len(A[0])):
        pos = next((i for i in range(k, len(A)) if rows[i][c]), None)
        if pos is None:
            continue
        rows[k], rows[pos] = rows[pos], rows[k]
        b = rows[k]
        for i in range(k+1, len(A)):
            a = rows[i]
            rows[i] = [b[c]*x-a[c]*y for x, y in zip(a, b)]
        k += 1
    return k


I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
A1 = [[0, 0, 0], [0, 0, -1], [0, 1, 0]]
A2 = [[0, 0, -1], [0, 0, 0], [1, 0, 0]]
B1 = tr([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
B2 = tr([[0, 0, 1], [0, 0, 0], [1, 0, 0]])
C1 = [[1, 0, 0], [0, -1, 0], [0, 0, 1]]
C2 = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]]
# Each entry is (A, B, L, R, v, u), with C=LR; v column and u row.
anchors = [
    (A1, B1, C1, I, tr(I[:1]), I[:1]),
    (A2, B2, C2, I, tr(I[1:2]), I[1:2]),
]
J = [[0, -1, 0], [-1, 0, 0], [0, 0, 0]]


def check(a, b):
    # L0 = [e1+a e3, e2], R0 has rows e1^T, e2^T+b e3^T.
    # The lower triangular correction to L0 makes the local diagonal I.
    L0 = [[1, 0], [0, 1], [a, 0]]
    R = [[1, 0, 0], [0, 1, b]]
    L = mul(L0, [[1, 0], [-a*b, 1]])
    item = (J, J, L, R, [[0], [b]], [[a, 0]])
    terms = anchors+[item]
    assert [rank(mul(x[2], x[3])) for x in terms] == [3, 3, 2]
    assert all(rank(x[0]) == rank(x[1]) == 2 for x in terms)
    for s, t in product(range(3), repeat=2):
        A, _, L, _, _, u = terms[s]
        _, B, _, R, v, _ = terms[t]
        value = add(chain(R, A, B, L), mul(v, u))
        target = [[int(t == s and i == j) for j in range(len(u[0]))]
                  for i in range(len(v))]
        assert value == target, (a, b, s, t, value, target)


def profiles(r):
    return [
        (r-n2-f, n2, f)
        for f in range(4) for n2 in range(r-f+1)
        if r+n2+2*f == 28
        and (f < 2 or n2 <= 1)
        and (f < 3 or n2 == 0)
    ]


if __name__ == '__main__':
    assert __debug__
    for pair in product((0, 1), repeat=2):
        check(*pair)
    print('PASS: 4 local examples, 9 ordered blocks each')
    assert profiles(21) == [(14, 7, 0), (15, 5, 1)]
    assert profiles(22) == [(16, 6, 0), (17, 4, 1), (19, 0, 3)]
    for r in (21, 22, 23, 24):
        print('r =', r, 'rank sum 28, unexcluded profiles:', profiles(r))
