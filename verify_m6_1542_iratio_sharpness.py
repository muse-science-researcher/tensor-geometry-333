"""claim-208: i-ratios plus M do not decide Q1=Q2 (exact rational sharpness)."""
from fractions import Fraction as F

def mat(rows): return [[F(x) for x in r] for r in rows]
def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def inv(A):
    d=A[0][0]*A[1][1]-A[0][1]*A[1][0]; assert d!=0
    return [[A[1][1]/d,-A[0][1]/d],[-A[1][0]/d,A[0][0]/d]]
def sub(A,B): return [[A[i][j]-B[i][j] for j in range(2)] for i in range(2)]
def det(A): return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def tr(A): return A[0][0]+A[1][1]
def rank(A):
    if all(x==0 for r in A for x in r): return 0
    return 2 if det(A)!=0 else 1

I=mat([[1,0],[0,1]])
M=mat([[0,1],[1,0]])
Y3=I
Y4=mat([[2,0],[0,F(1,2)]])
# A_k = M^{-1} Y_k = X_k g_k X_k^{-1}
A3=mul(inv(M),Y3); A4=mul(inv(M),Y4)
assert A3==M and A4==mat([[0,F(1,2)],[2,0]])

# Equal realisation: g3=g4=swap, X3=I, X4=diag(1,2)
g_eq=mat([[0,1],[1,0]]); X3=I; X4_eq=mat([[1,0],[0,2]])
for X,g,A in [(X3,g_eq,A3),(X4_eq,g_eq,A4)]:
    assert mul(mul(X,g),inv(X))==A
# Y_k reconstructed
assert mul(M,mul(mul(X3,g_eq),inv(X3)))==Y3
assert mul(M,mul(mul(X4_eq,g_eq),inv(X4_eq)))==Y4

# Unequal realisation: same M,Y3,Y4; g3=swap, g4=[[1,2],[0,-1]], X4=[[1,0],[2,4]]
g3=g_eq; g4=mat([[1,2],[0,-1]]); X4_un=mat([[1,0],[2,4]])
assert mul(mul(X3,g3),inv(X3))==A3
assert mul(mul(X4_un,g4),inv(X4_un))==A4
assert mul(M,mul(mul(X4_un,g4),inv(X4_un)))==Y4
U=mul(inv(g4),g3)
assert U==mat([[2,1],[-1,0]]) and det(U)==1 and tr(U)==2
assert rank(sub(g3,g4))==1 and rank(sub(U,I))==1
assert mul(sub(U,I),sub(U,I))==mat([[0,0],[0,0]])
# conjugacy-class data identical: tr/det of A_k, hence of g_k in both realisations
assert (tr(A3),det(A3),tr(A4),det(A4))==(0,-1,0,-1)
assert (tr(g_eq),det(g_eq))==(tr(g4),det(g4))==(0,-1)
# relative conjugators differ
print("X4_eq^-1 X3 =",inv(X4_eq))
print("X4_un^-1 X3 =",inv(X4_un))
print("ALL PASS claim-208: same (Y3,Y4,M), equal and unipotent-unequal realisations")
