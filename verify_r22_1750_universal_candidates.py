"""Checks for docs/r22-1750-universal-candidates.md (claim-175).

Exact (SymPy): for the claim-173 explicit family, the primal residual
system F(l) of claim-174 (10x9 in A, parameters p,q,r,u,v).  A point
[l] in P^2 is a candidate for ALL parameter values iff every maximal
minor of F(l), as a polynomial in the parameters, has all coefficients
zero.  The coefficient ideal in l is computed exactly; its Groebner
bases in the charts l2=1 and l2=0 show the universal candidate locus
is exactly 8 points: the four rational points of claim-174, two
quadratic points with 24*l1^2-35*l1-33=0 and l0=(12*l1-10)/13 (l2=1),
and [1:0:0], [0:1:0].  Also: in normal form III the conics H,I are
nonsingular (det H=-mn(a-b)/4, det I=-ell*h*(c-d)/4, all factors
nonzero under the normal-form hypotheses), so I=0 does not occur and
proportionality I=uH forces u!=0: no gap between claims 171 and 172.
"""
import sympy as s

# --- H, I nonsingular in normal form III ---
pp, qq, ww, a, b, c, d, m, n, ell, h = s.symbols('p q w a b c d m n ell h')
A = a*qq + m*ww; B = b*pp + n*ww; C = c*qq + ell*ww; D = d*pp + h*ww
for name, Q, expect in [('H', pp*A - qq*B, -m*n*(a-b)/4),
                        ('I', pp*C - qq*D, -ell*h*(c-d)/4)]:
    Q = s.expand(Q)
    M = s.Matrix(3, 3, lambda i, j: Q.coeff([pp, qq, ww][i]*[pp, qq, ww][j])
                 * (1 if i == j else s.Rational(1, 2)))
    assert s.expand(M.det() - expect) == 0, (name, M.det())
print('det H=-mn(a-b)/4, det I=-ell*h*(c-d)/4 PASS (H,I nonsingular, I=0 impossible)')

# --- F(l) as in claim-174 ---
p, q, r, uu, vv = s.symbols('p q r u v')
x, y, z = s.eye(3).columnspace()
o = 0 * x
Mh = s.Matrix.hstack
dd, aa, bb, cc, ee = 2*y-x+z, y+z, x+z, y+2*z, x+3*z
Dv = [dd, aa, bb, cc, ee]
Bv = [Mh(x+p*y, q*x+r*y, uu*x+vv*y), Mh(o, aa, y-aa), Mh(bb, o, x),
      Mh(2*cc, o, y-2*cc), Mh(o, 2*ee, x-4*ee)]
Am = s.Matrix(3, 3, s.symbols('A:9'))
lv = s.Matrix(s.symbols('l:3'))
rows = []
for i in range(5):
    P = s.Matrix.hstack(*s.Matrix(Dv[i].T).nullspace()).T
    assert P * Dv[i] == s.zeros(2, 1)
    rows.extend(list(P * Am * (Bv[i] * lv)))
F = s.Matrix(rows).jacobian(list(Am))
assert F.shape == (10, 9)

minors = []
for drop in range(10):
    idx = [j for j in range(10) if j != drop]
    minors.append(s.expand(F.extract(idx, list(range(9))).det(method='domain-ge')))

# Coefficient ideal: coefficients of the minors as polynomials in parameters.
params = [p, q, r, uu, vv]
coeffs = set()
for mi in minors:
    for mon, coef in s.Poly(mi, *params).as_dict().items():
        if coef != 0:
            coeffs.add(s.expand(coef))
l0, l1, l2 = lv

# Chart l2=1: Groebner basis (lex) must be the three stated polynomials
# up to nonzero rational multiples / ideal equality both ways.
chart = [s.expand(cf.subs(l2, 1)) for cf in coeffs]
G = s.groebner(chart, l0, l1, order='lex')
g1 = 1014*l0**2 + 507*l0 - 240*l1**3 - 298*l1**2 + 987*l1 - 507
g2 = l1*(2*l1-3)*(13*l0-12*l1+10)
g3 = l1*(2*l1-3)*(24*l1**2-35*l1-33)
for g in (g1, g2, g3):
    assert G.reduce(s.expand(g))[1] == 0, g
G2 = s.groebner([g1, g2, g3], l0, l1, order='lex')
for cf in chart:
    assert G2.reduce(cf)[1] == 0, cf
print('chart l2=1 coefficient ideal = <g1,g2,g3> PASS')

# Solve: l1 in {0,3/2} gives g1=507(l0+1)(2l0-1) (four rational points);
# else 13l0-12l1+10=0 and 24l1^2-35l1-33=0, and g1 vanishes there since
# g1|line = -(10l1-9)(24l1^2-35l1-33) up to the substitution scaling.
assert s.expand(g1.subs(l1, 0) - 507*(l0+1)*(2*l0-1)) == 0
assert s.expand(g1.subs(l1, s.Rational(3, 2)) - 507*(l0+1)*(2*l0-1)) == 0
line = s.expand(g1.subs(l0, (12*l1-10)/13))
assert s.expand(line + (10*l1-9)*(24*l1**2-35*l1-33)) == 0, s.factor(line)
print('chart l2=1 solutions: 4 rational + 2 quadratic PASS')

# Chart l2=0: ideal contains l0^3*l1^3*(l0,l1)^3 monomials, so l0=0 or l1=0.
chart0 = [s.expand(cf.subs(l2, 0)) for cf in coeffs]
G0 = s.groebner(chart0, l0, l1, order='lex')
basis0 = [g.as_expr() for g in G0.polys]
assert set(basis0) == {l0**6*l1**3, l0**5*l1**4, l0**4*l1**5, l0**3*l1**6}, basis0
print('chart l2=0: only [1:0:0] and [0:1:0] PASS')

# Direct check: all 8 points kill every minor identically in parameters.
pts = [(s.Rational(1, 2), 0, 1), (-1, 0, 1),
       (s.Rational(1, 2), s.Rational(3, 2), 1), (-1, s.Rational(3, 2), 1),
       (1, 0, 0), (0, 1, 0)]
for pt in pts:
    for mi in minors:
        assert s.expand(mi.subs(dict(zip(lv, pt)))) == 0, pt
for drop, mi in enumerate(minors):
    expr = s.expand(mi.subs({l2: 1, l0: (12*l1-10)/13}) * 13**9)
    rem = s.Poly(expr, l1).rem(s.Poly(24*l1**2-35*l1-33, l1))
    assert all(s.expand(cf) == 0 for cf in rem.all_coeffs()), drop
print('all 8 universal points kill every minor identically PASS')
print('ALL PASS')
