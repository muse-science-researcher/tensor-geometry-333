"""claim-156: allowed-line maximum L=3 at the two F_307 specialisations
of claim-155, and the exception-margin arithmetic 16-e<=L+M.
Allowed line = line r.xi=0 with xi_3 != 0, i.e. not through [0:0:1].
Run without -O. Floating point is not used."""
from itertools import combinations
import numpy as np
assert __debug__
P = 307

def candidates(data):
    typ, k, m, n, l, h, a, b, c, d = data
    Q, W = np.indices((P, P), dtype=np.int64)
    def forms(p, q, w):
        A = (a*q + m*w) % P; B = (b*p + n*w) % P
        C = (c*q + l*w) % P; D = (d*p + h*w) % P
        return [((p+q)*(p*C+q*B) - (k*p+q)*B*C) % P,
                ((p+q)*(p*A+q*D) - (k*p+q)*A*D) % P,
                (p*A - q*B) % P, (p*C - q*D) % P]
    vals = forms(1, Q, W)
    zero = np.sum([v == 0 for v in vals], axis=0)
    cand = {(1, int(t), int(s)) for t, s in zip(*np.where(zero >= 2))}
    # the eight one-zero points of claim-155 section 3.3
    inv = lambda x: pow(int(x) % P, -1, P)
    for t, u, v, z in [(b, n, c, l), (d, h, a, m)]:
        cand |= {(1, P-1, -t*inv(u) % P), (1, P-1, v*inv(z) % P),
                 (1, t*z*inv(u*v) % P, -t*inv(u) % P)}
    for t, u, v, z in [(b, n, a, m), (d, h, c, l)]:
        cand.add((1, t*z*inv(u*v) % P, -t*inv(u) % P))
    cand -= {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    assert len(cand) == 26, len(cand)
    return sorted(cand)

for data in ([2, 293, 1, 73, 184, 253, 45, 33, 217, 217],
             [3, 296, 1, 158, 258, 303, 100, 226, 185, 7]):
    pts = candidates(data)
    arr = np.array(pts)
    allowed_max = 0; big_lines = {}
    for i, j in combinations(range(26), 2):
        line = np.cross(arr[i], arr[j]) % P
        if not line.any():
            continue
        hit = tuple(np.where(arr @ line % P == 0)[0])
        if line[2] % P != 0:            # not through [0:0:1]
            allowed_max = max(allowed_max, len(hit))
        if len(hit) >= 4:
            # every 4+-point line passes through [0:0:1]
            assert line[2] % P == 0, (data[0], hit, line)
            big_lines[hit] = tuple(int(x) for x in line)
    assert allowed_max == 3, allowed_max
    print(f"Form {data[0]}: 26 candidates, allowed-line max L=3, "
          f"lines with >=4 points: {sorted(len(s) for s in big_lines)} "
          f"(all through [0:0:1])")

# Exception margin: generic (e,L,M)=(9,3,1) gives L+M=4 < 16-e=7.
# An exceptional parameter inside the finite-candidate framework needs
# (e-9)+(L-3)+(M-1) >= 3, i.e. the three quantities must grow by 3 total.
assert 3 + 1 < 16 - 9
routes = [(e, L, M) for e in range(9, 13) for L in range(3, 8)
          for M in range(1, 6) if 16 - e <= L + M
          and (e - 9) + (L - 3) + (M - 1) == 3]
print("minimal exception routes (e,L,M) with total growth exactly 3:",
      routes)
assert (9, 6, 1) in routes and (9, 3, 4) in routes and (12, 3, 1) in routes
print("PASS")
