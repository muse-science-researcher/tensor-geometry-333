"""Checks for docs/r22-1750-beyond-coincidence-primal.md (claim-174).

Exact parts (SymPy): for the explicit 5-parameter family of claim-173,
the primal residual condition C_i A B_i l = 0 (i=0..4) is a 10x9 linear
system F(l) in the unknown matrix A.  Two maximal minors of F have
constant gcd over QQ(p,q,r,u,v)[l0,l1,l2], so for generic parameters
the candidate locus {l : ker F(l) != 0} in P^2 has no curve component
(it is finite).  Four rational points are candidates for all parameters
(all ten maximal minors vanish identically there).

Numeric part (NumPy, observation only): for the member
(p,q,r,u,v)=(1,2,3,4,5), candidate points in the chart l2=1 are
recovered from the elimination polynomial for l1 obtained by a Groebner
computation (degree 29, factored in the doc), each kernel is
1-dimensional, and the simple tensors A (x) l span a 17-dimensional
space numerically.  This is not a proof of extendability: the dual
pairing between the primal and transpose bases is not checked.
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
    # P_i: 2x3 annihilator of D_i, so P_i A B_i l = 0 iff A B_i l in span D_i
    P = s.Matrix.hstack(*s.Matrix(D[i].T).nullspace()).T
    assert P * D[i] == s.zeros(2, 1)
    rows.extend(list(P * Am * (B[i] * lv)))
F = s.Matrix(rows).jacobian(list(Am))
assert F.shape == (10, 9)


def minor(drop):
    idx = [j for j in range(10) if j != drop]
    return F.extract(idx, list(range(9))).det(method='domain-ge')


# Exact: two maximal minors with constant gcd -> no curve component
# for generic parameters.
g = s.gcd(minor(2), minor(8))
assert g.is_number and g != 0, g
print('gcd of minors (drop 2, drop 8) =', g, 'PASS')

# Exact: four universal candidate points, all minors identically zero.
pts = [(s.Rational(1, 2), 0, 1), (-1, 0, 1),
       (s.Rational(1, 2), s.Rational(3, 2), 1),
       (-1, s.Rational(3, 2), 1)]
for pt in pts:
    Fp = F.subs(dict(zip(lv, pt)))
    for drop in range(10):
        idx = [j for j in range(10) if j != drop]
        det = Fp.extract(idx, list(range(9))).det(method='domain-ge')
        assert s.expand(det) == 0, (pt, drop, det)
print('four universal candidate points PASS')

# Numeric observation for the member (p,q,r,u,v) = (1,2,3,4,5).
import numpy as np

Dn = [np.array(v, float) for v in
      [(-1, 2, 1), (0, 1, 1), (1, 0, 1), (0, 1, 2), (1, 0, 3)]]
xn, yn, zn = np.eye(3)
on = np.zeros(3)
dn, an, bn, cn, en = Dn
Bn = [np.column_stack(v) for v in
      [(xn + yn, 2 * xn + 3 * yn, 4 * xn + 5 * yn),
       (on, an, yn - an), (bn, on, xn), (2 * cn, on, yn - 2 * cn),
       (on, 2 * en, xn - 4 * en)]]


def annihilator(di):
    out = []
    for basis in np.eye(3):
        row = np.cross(di, basis)
        if np.linalg.norm(row) > 0 and (
                not out or np.linalg.matrix_rank(np.array(out + [row])) > len(out)):
            out.append(row)
        if len(out) == 2:
            break
    return np.array(out)


Ps = [annihilator(di) for di in Dn]


def Fnum(l):
    blocks = []
    for i in range(5):
        v = Bn[i] @ l
        Mi = np.zeros((2, 9))
        for rr in range(2):
            for r_ in range(3):
                for s_ in range(3):
                    Mi[rr, r_ * 3 + s_] = Ps[i][rr, r_] * v[s_]
        blocks.append(Mi)
    return np.vstack(blocks)


assert np.linalg.matrix_rank(Fnum(np.array([1.0, 2.0, 3.0]))) == 9

# Elimination polynomial for l1 in the chart l2=1 (Groebner, factored).
l1 = s.symbols('l1')
poly = (l1 * (l1 + 1) * (2 * l1 - 3) * (2 * l1 + 3) * (6 * l1 + 11)
        * (24 * l1**2 - 35 * l1 - 33)
        * (36 * l1**4 + 50 * l1**3 - 181 * l1**2 - 106 * l1 + 33)
        * (42 * l1**4 + 132 * l1**3 + 41 * l1**2 - 70 * l1 - 33)
        * (72 * l1**4 - 230 * l1**3 - 13 * l1**2 + 414 * l1 - 99)
        * (432 * l1**4 - 2096 * l1**3 + 2028 * l1**2 + 3105 * l1 - 4455)
        * (324 * l1**6 - 2074 * l1**5 - 166 * l1**4 + 9885 * l1**3
           - 5433 * l1**2 - 9744 * l1 + 6732))
roots = [complex(v) for v in s.nroots(s.Poly(poly, l1), n=50, maxsteps=200)]
assert len(roots) == 29 and all(abs(v.imag) < 1e-30 for v in roots)

cand = []
for root in roots:
    l1v = root.real
    # Recover l0 from the drop-0 minor as a polynomial in l0.
    xs = np.linspace(-3, 3, 13)
    vals = [np.linalg.det(Fnum(np.array([l0, l1v, 1.0]))[1:, :]) for l0 in xs]
    coeff = np.polyfit(xs, vals, 9)
    for l0 in np.roots(coeff):
        if abs(l0.imag) > 1e-6:
            continue
        pt = np.array([l0.real, l1v, 1.0])
        sv = np.linalg.svd(Fnum(pt), compute_uv=False)
        if sv[-1] < 1e-6 and all(np.linalg.norm(pt - w) > 1e-6 for w in cand):
            cand.append(pt)
print('numeric candidate points in chart l2=1:', len(cand))
cols = []
for pt in cand:
    _, sv, vt = np.linalg.svd(Fnum(pt))
    assert sv[-1] < 1e-6 and sv[-2] > 1e-3, (pt, sv[-2:])
    cols.append(np.kron(pt, vt[-1]))
span = np.column_stack(cols)
sing = np.linalg.svd(span, compute_uv=False)
print('numeric span singular values 16..18:', sing[15:18])
assert sing[16] > 0.1 and sing[17] < 1e-5
print('numeric span dimension 17 PASS (observation, not a proof)')
print('ALL PASS')
