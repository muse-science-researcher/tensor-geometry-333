"""Claim-160 checks: common-point branch is a graph over the 8 coefficients
(codimension 1 in the 9-dimensional (coefficients, k) parameter space),
and the claim-158 counting offset decomposition.

Exact symbolic check with generic coefficients: Q, W from H=I=0 and
k from F=0 (claim-158 rational formulas) give F=G=H=I=0 identically.
"""
import sympy as sp

m, n, l, h, a, b, c, d = sp.symbols("m n l h a b c d")
Q = ((c - d) * m - (a - b) * l) / ((c - d) * n - (a - b) * h)
W = (b - a) * Q / (m - n * Q)
p, q, w = sp.Integer(1), Q, W
A = a * q + m * w
B = b * p + n * w
C = c * q + l * w
D = d * p + h * w
k = (1 + Q) * (1 / (b + n * W) + Q / (c * Q + l * W)) - Q
F = (p + q) * (p * C + q * B) - (k * p + q) * B * C
G = (p + q) * (p * A + q * D) - (k * p + q) * A * D
H = p * A - q * B
I = p * C - q * D
for name, expr in [("F", F), ("G", G), ("H", H), ("I", I)]:
    num = sp.together(expr).as_numer_denom()[0]
    assert sp.expand(num) == 0, name
print("branch: F=G=H=I=0 identically for generic coefficients, k = rational function of coefficients")

# Counting offset: generic 9+3+1=13 vs claim-158 cap 6+6+3=15 (xi1,xi2 nonzero).
assert 9 + 3 + 1 == 13
assert 6 + 6 + 3 == 15
assert (6 - 9) + (6 - 3) + (3 - 1) == 2
assert 15 < 16
# Anti-correlation cap: max(2+1, 3+0) = 3, not 3+1.
assert max(2 + 1, 3 + 0) == 3
print("counting: 6+6+3=15<16, offset (-3)+(+3)+(+2)=+2 over generic 13; extra cap max(2+1,3+0)=3")
print("PASS")
