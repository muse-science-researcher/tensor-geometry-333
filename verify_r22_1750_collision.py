"""Python 3 + SymPy. Symbolic checks for docs/r22-1750-common-point-chart-exclusion.md."""
import sympy as S
assert __debug__
a,b,c,d,k,m,n,l,h,T,x,y,z,u,w=S.symbols('a b c d k m n l h T x y z u w')
U,V,O=[S.eye(3)[:,i] for i in range(3)]
M=S.Matrix.hstack
E=U+V+O
B=[M(0*U,U-O,O),M(k*U-O,0*U,O),
   M(-y*U-z*V+O,x*U+u*V-O,(z-u)*V),M(O-V,0*U,V),M(0*U,O-k*V,k*V)]
g=S.Matrix([[k*T*T,1,k*T]])
L=S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)])
for i in [0,1,3,4]:assert S.expand((g*B[i]*L)[0])==0
J=k*(k-1)*T+k*T*(1-k*T)*x+k*T*(T-1)*y+k*(T-1)*z+(1-k*T)*u
assert S.expand((g*B[2]*L)[0]-T*J)==0
assert S.expand(J.subs({y:k*x,u:k*z})-k*T*(k-1)*(1-x-z))==0
assert B[3]*O==V and B[4]*O==k*V
assert B[0]*E==U and B[1]*E==k*U
coef=M(*[L.applyfunc(lambda e:e.expand().coeff(T,i)) for i in range(3)])
assert S.expand(coef.det()-k*(1-k))==0
for A,B0,M0,N0 in [(a,b,m,n),(c,d,l,h)]:
 Q=M0*w/(B0-A+N0*w)
 lam=S.cancel((k+Q)/(1+Q))
 den=(B0-A)+(N0+M0)*w
 assert S.expand(S.cancel(lam*den)-(k*(B0-A)+(k*N0+M0)*w))==0
 assert S.expand(N0*den.subs(w,-B0/N0)+A*N0+B0*M0)==0
# Endpoint tangency and independence of tangent forms at the other endpoint.
for v in [(1-k*b)*d+b,(1-k*d)*b+d,(1-c)*a+c,(1-a)*c+a]:
 assert S.cancel(v.subs({d:b/(k*b-1),c:a/(a-1)}))==0
for lam,P,R in [(1,x,z),(k,y,u)]:
 KH=(k*T*T-1)*P+lam-k*T
 KI=k*T*T*lam+(1-k*T*T)*R-k*T
 assert S.expand(KH-KI-(k*T*T-1)*(P+R-lam))==0
print('PASS')
