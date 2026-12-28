"""Checks for docs/r22-1750-universal-kernels.md (claim-176).

For the claim-173 explicit family and the primal residual system F(l)
(claim-174), the eight universal candidate points of claim-175 are
classified by the kernel of F(l) at generic parameters:

* the six finite points (l2=1) have 1-dimensional kernel;
* four of them ([1/2:0:1], [-1:3/2:1] and the quadratic pair) have
  kernel spanned by a rank-1 matrix A = D0 w^T, D0 = (-1,2,1)^T;
* the other two ([-1:0:1], [1/2:3/2:1]) have kernel spanned by a
  rank-2 matrix (a 2x2 minor is a nonzero polynomial in the
  parameters), so no rank-1 residual A-factor can sit at those l
  for generic parameters;
* the two points at infinity have 3-dimensional kernel and contain
  the explicit rank-1 matrices D0(1,2,-1) resp. D0(3,1,-1).

Kernel dimension is certified by an exhibited kernel basis together
with a minor of F(l) of the complementary size that is a nonzero
polynomial in the parameters (for the quadratic pair, nonzero modulo
24t^2-35t-33, t=l1).  All statements are for generic parameters
(the displayed minors/minor-conditions nonzero); special parameters
are not classified.  Extendability and the dual pairing are not
decided by this.
"""
import sympy as s

p, q, r, uu, vv = s.symbols('p q r u v')
x, y, z = s.eye(3).columnspace()
o = 0 * x
M = s.Matrix.hstack
d, a, b, c, e = 2 * y - x + z, y + z, x + z, y + 2 * z, x + 3 * z
D = [d, a, b, c, e]
B = [M(x + p * y, q * x + r * y, uu * x + vv * y),
     M(o, a, y - a), M(b, o, x), M(2 * c, o, y - 2 * c),
     M(o, 2 * e, x - 4 * e)]
Am = s.Matrix(3, 3, s.symbols('A:9'))
lv = s.Matrix(s.symbols('l:3'))
rows = []
for i in range(5):
    P = s.Matrix.hstack(*s.Matrix(D[i].T).nullspace()).T
    assert P * D[i] == s.zeros(2, 1)
    rows.extend(list(P * Am * (B[i] * lv)))
F = s.Matrix(rows).jacobian(list(Am))
assert F.shape == (10, 9)
D0 = s.Matrix([-1, 2, 1])


def vec(A):
    return s.Matrix(A).reshape(9, 1)


def check_kernel(pt, basis, minor_rows, minor_cols, minor_value):
    Fp = F.subs(dict(zip(lv, pt)))
    for A in basis:
        assert s.simplify(Fp * vec(A)) == s.zeros(10, 1), (pt, A)
    det = s.factor(Fp.extract(list(minor_rows), list(minor_cols))
                   .det(method='domain-ge'))
    assert s.simplify(det - minor_value) == 0, (pt, det)
    return det


# --- finite rational points: kernel dimension 1 ---
# [1/2:0:1], generator D0 e_y^T, rank 1
check_kernel((s.Rational(1, 2), 0, 1), [D0 * s.Matrix([[0, 1, 0]])],
             (0, 1, 2, 3, 4, 5, 7, 9), (0, 1, 2, 3, 4, 5, 6, 8),
             27 * (p + 2 * vv) ** 2 / 4)
# [-1:3/2:1], generator D0 e_x^T, rank 1
check_kernel((-1, s.Rational(3, 2), 1), [D0 * s.Matrix([[1, 0, 0]])],
             (0, 1, 2, 3, 4, 5, 6, 7), (0, 1, 2, 3, 4, 5, 7, 8),
             -189 * (3 * q + 2 * uu - 2) ** 2 / 16)
print('rank-1 rational universal points PASS')

# [-1:0:1], generator rank 2 for p != v (minor (p-v)/(8(u-1)))
A = s.Matrix([[(p - vv) / (4 * (uu - 1)), 0, 0],
              [0, s.Rational(1, 2), 0],
              [3 * (p - vv) / (4 * (uu - 1)), 1, 0]])
check_kernel((-1, 0, 1), [A],
             (0, 1, 2, 3, 4, 6, 7, 8), (0, 1, 2, 3, 4, 5, 6, 8),
             -108 * (uu - 1) ** 2)
assert s.simplify(A[0,0]*A[1,1]-A[0,1]*A[1,0]-(p-vv)/(8*(uu-1)))==0
# [1/2:3/2:1], generator rank 2 for p+3r+2v != 0
alpha = -(p + 3 * r + 2 * vv) / (2 * (3 * q + 2 * uu + 1))
A = s.Matrix([[alpha, 0, 0], [0, 1, 0], [alpha, 1, 0]])
check_kernel((s.Rational(1, 2), s.Rational(3, 2), 1), [A],
             (0, 1, 2, 3, 4, 5, 6, 7), (0, 1, 2, 3, 4, 5, 6, 8),
             27 * (3 * q + 2 * uu + 1) * (p + 3 * q + 3 * r + 2 * uu + 2 * vv + 1) / 8)
assert s.simplify(A[0,0]*A[1,1]-A[0,1]*A[1,0]-alpha)==0
print('rank-2 rational universal points PASS (no rank-1 A generically)')

# --- quadratic pair: t=l1, 24t^2-35t-33=0, l0=(12t-10)/13 ---
t = s.symbols('t')
quad = 24 * t ** 2 - 35 * t - 33
Fq = F.subs({lv[0]: (12 * t - 10) / 13, lv[1]: t, lv[2]: 1})
w = s.Matrix([[(10 - 12 * t) / (12 * t + 3), (1 - t) / t, 1]])
resid = Fq * vec(D0 * w)
for entry in resid:
    num, _ = s.together(entry).as_numer_denom()
    assert s.rem(s.Poly(num, t), s.Poly(quad, t)) == 0, entry
# an 8x8 minor nonzero modulo quad (as a polynomial in parameters and t)
det = s.together(Fq.extract([0, 1, 2, 3, 4, 5, 7, 9],
                            [0, 1, 2, 3, 4, 5, 6, 7]).det(method='domain-ge'))
num, _ = det.as_numer_denom()
rem = s.rem(s.Poly(num, t), s.Poly(quad, t))
assert rem != 0
print('quadratic universal pair: rank-1 generator D0 w^T, kernel dim 1 PASS')

# --- points at infinity: kernel dimension 3, explicit rank-1 member ---
basis1 = [s.Matrix([[(2 * p - 1) / (2 * p + 1), -4 / (2 * p + 1), 2 / (2 * p + 1)],
                    [2 / (2 * p + 1), 4 / (2 * p + 1), -2 / (2 * p + 1)],
                    [1, 0, 0]]),
          s.Matrix([[-p / (2 * p + 1), -2 * p / (2 * p + 1), p / (2 * p + 1)],
                    [3 * p / (2 * (2 * p + 1)), (8 * p + 1) / (2 * (2 * p + 1)),
                     -3 * p / (2 * (2 * p + 1))],
                    [0, 1, 0]]),
          s.Matrix([[2 * p / (2 * p + 1), -2 / (2 * p + 1), 1 / (2 * p + 1)],
                    [-p / (2 * p + 1), 1 / (2 * p + 1), p / (2 * p + 1)],
                    [0, 0, 1]])]
check_kernel((1, 0, 0), basis1 + [D0 * s.Matrix([[1, 2, -1]])],
             (0, 1, 4, 5, 6, 7), (0, 1, 2, 3, 4, 5), -8 * (2 * p + 1) ** 2)
basis2 = [s.Matrix([[-(9 * q - r) / (3 * (3 * q + r)), -4 * q / (3 * (3 * q + r)),
                     4 * q / (3 * (3 * q + r))],
                    [6 * q / (3 * q + r), 2 * q / (3 * q + r), -2 * q / (3 * q + r)],
                    [1, 0, 0]]),
          s.Matrix([[-3 * r / (3 * q + r), -r / (3 * q + r), r / (3 * q + r)],
                    [3 * r / (3 * q + r), (3 * q + 2 * r) / (3 * q + r),
                     -r / (3 * q + r)],
                    [0, 1, 0]]),
          s.Matrix([[r / (3 * q + r), -q / (3 * q + r), q / (3 * q + r)],
                    [-3 * r / (3 * q + r), 3 * q / (3 * q + r), r / (3 * q + r)],
                    [0, 0, 1]])]
check_kernel((0, 1, 0), basis2 + [D0 * s.Matrix([[3, 1, -1]])],
             (0, 1, 2, 3, 8, 9), (0, 1, 2, 3, 4, 5), -12 * (3 * q + r) ** 2)
print('infinity points: kernel dim 3 with explicit rank-1 member PASS')
print('ALL PASS')
