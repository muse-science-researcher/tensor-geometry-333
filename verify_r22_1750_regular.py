"""Symbolic identities for docs/r22-1750-regular-codim2.md. Python 3 + SymPy."""
import sympy as S
assert __debug__
a,b,c,d,k,T,p,q,w,m,n,l,h=S.symbols('a b c d k T p q w m n l h')
X,Y,Z,W=S.symbols('X Y Z W')
U,V,O=[S.eye(3)[:,j] for j in range(3)]
M=S.Matrix.hstack
B1=M(0*U,U-O,O); B2=M(k*U-O,0*U,O)
B4=M(O-V,0*U,V); B5=M(0*U,O-k*V,k*V)
B3=M(-Y*U-Z*V+O,X*U+W*V-O,(Z-W)*V)
g=S.Matrix([[k*T*T,1,k*T]])
L=S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)])
J=S.cancel((g*B3*L)[0]/T)
assert S.expand(J-(k*k*T-k*T+k*T*(1-k*T)*X+k*T*(T-1)*Y+k*(T-1)*Z+(1-k*T)*W))==0
assert S.factor(J.subs({Y:k*X,W:k*Z}))==-k*T*(k-1)*(X+Z-1)
assert S.expand(J.subs({Z:1-X,W:k-Y})-(Y-k*X)*(k*T*T-1))==0
assert S.expand(J.subs({X:1,Z:1,W:k-Y})+k*(k-Y)*T*T-k*T+Y)==0
f=[S.Matrix([[b,0,1]]),S.Matrix([[0,d,1]]),S.Matrix([[1,1,k]])]
E=U+V+O
P=[M(U,O),M(V,E),M(U,V)]
B=[B2,B5,B3.subs({X:1/a,Y:1/b,Z:1/c,W:1/d})]
for i in range(3):
 for j in range(3):
    if i!=j: assert (f[i]*B[j]*P[i]).applyfunc(S.cancel)==S.zeros(1,2)
v2=U+(1-k*b)*O;v5=V+(k*d-1)*E
for i,v in enumerate([v2,v5]):
 assert S.expand((f[i]*B[i]*v)[0])==0
 det=S.factor(M(B1*v,B4*v,B[2]*v).det())
 print('second row determinant',det)
 assert S.cancel(det/(k*[b,d][i]-1))==[k,-k][i]
assert S.factor((g*O)[0]*(L[0]-L[1]))==T**2*k*(k-1)
A,B,C,D=a*q+m*w,b*p+n*w,c*q+l*w,d*p+h*w
F=(p+q)*(p*C+q*B)-(k*p+q)*B*C
G=(p+q)*(p*A+q*D)-(k*p+q)*A*D
assert S.expand(F.subs(q,-k*p)-(1-k)*p*p*(C-k*B).subs(q,-k*p))==0
assert S.expand(G.subs(q,-k*p)-(1-k)*p*p*(A-k*D).subs(q,-k*p))==0
print("PASS")
