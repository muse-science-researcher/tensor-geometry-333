"""Symbolic checks for claim-169 (normal form III chart complement).

Checks, with SymPy over the rationals in the parameters:
1. F - G = alpha*H + beta*I for explicit linear forms alpha, beta.
2. The fourth H/I intersection point r* = [XY:XZ:YZ] lies on H and I,
   where X = l*n - m*h, Y = h*(a-b) - n*(c-d), Z = l*(a-b) - m*(c-d).
3. F(r*) = -X*Y*Z*Phi, and the k-coefficient of Phi is
   Y*(b*X + n*Z)*(d*X + h*Z).
4. The Pluecker-type relations n*Z - m*Y = X*(a-b) and
   l*Y - h*Z = -X*(c-d) (so two of X,Y,Z cannot vanish without the third,
   given a != b and m*n != 0).
5. In chart coordinates m=Q(1/s-a), n=1/s-b, l=Q(1/t-c), h=1/t-d,
   F(r*) vanishes exactly when k = (1+Q)(s+t)-Q (away from Q=0, Y=0).
"""
import sympy as sp

a, b, c, d, m, n, l, h, k, p, q, w = sp.symbols("a b c d m n l h k p q w")
A = a * q + m * w
B = b * p + n * w
C = c * q + l * w
D = d * p + h * w
F = (p + q) * (p * C + q * B) - (k * p + q) * B * C
G = (p + q) * (p * A + q * D) - (k * p + q) * A * D
H = p * A - q * B
I = p * C - q * D

alpha = (d * k - 1) * p + (c - 1) * q + (h * k + l) * w
beta = (1 - b * k) * p + (1 - a) * q - (m + k * n) * w
assert sp.expand(F - G - alpha * H - beta * I) == 0
print("1. F-G = alpha*H + beta*I  OK")

X = l * n - m * h
Y = h * (a - b) - n * (c - d)
Z = l * (a - b) - m * (c - d)
sub = {p: X * Y, q: X * Z, w: Y * Z}
assert sp.expand(H.subs(sub)) == 0
assert sp.expand(I.subs(sub)) == 0
print("2. r*=[XY:XZ:YZ] lies on H and I  OK")

Fr = sp.expand(F.subs(sub))
Phi, rem = sp.div(sp.Poly(Fr, k), sp.Poly(-X * Y * Z, k))
assert rem == 0
Phi = Phi.as_expr()
assert sp.expand(Phi.coeff(k, 1) - Y * (b * X + n * Z) * (d * X + h * Z)) == 0
assert sp.expand(Phi.coeff(k, 2)) == 0
print("3. F(r*) = -XYZ*Phi, Phi linear in k with coeff Y(bX+nZ)(dX+hZ)  OK")

assert sp.expand(n * Z - m * Y - X * (a - b)) == 0
assert sp.expand(l * Y - h * Z + X * (c - d)) == 0
print("4. nZ-mY = X(a-b), lY-hZ = -X(c-d)  OK")

Q, s, t = sp.symbols("Q s t")
chart = {m: Q * (1 / s - a), n: 1 / s - b, l: Q * (1 / t - c), h: 1 / t - d}
Fr_chart = sp.together(Fr.subs(chart))
num, den = Fr_chart.as_numer_denom()
assert sp.factor(num / (Q**4 * (Q * s + Q * t - Q - k + s + t))) is not None
# exact factorisation: numerator = Q^4 * (k-chart value) * (Y-numerator)^6
Ynum = a * d * s * t - a * s - b * c * s * t + b * s + c * t - d * t
assert sp.expand(num - Q**4 * (Q * s + Q * t - Q - k + s + t) * Ynum**6) == 0
assert sp.expand(den - s**7 * t**7) == 0
print("5. chart coordinates: F(r*) = 0 iff k = (1+Q)(s+t)-Q  OK")
print("PASS")
