"""Python 3 + SymPy. Symbolic checks for docs/r22-1750-hi-nonproportional.md (claim-172), not a formal proof."""
import sympy as S
assert __debug__
a,b,c,d,k,m,n,l,h,T,p,q,w=S.symbols('a b c d k m n l h T p q w')
x,y,z=[S.eye(3)[:,i] for i in range(3)]
U,V,O=x,y,z
M=S.Matrix.hstack
E=x+y+z
X,Y,Z,D=1/a,1/b,1/c,1/d
As=[M(m*z+a*y,0*x,y),M(n*z+b*x,0*x,x),M(x+y,x+y,k*x+y),M(0*x,l*z+c*y,y),M(0*x,h*z+d*x,x)]
Bs=[M(0*U,U-O,O),M(k*U-O,0*U,O),M(-Y*U-Z*V+O,X*U+D*V-O,(Z-D)*V),M(O-V,0*U,V),M(0*U,O-k*V,k*V)]
Ls=[M(y,z),M(x,z),M(x,y),M(x,E),M(y,E)]
Cs=[(L*M(A*B*L,K).inv()[:2,:]).applyfunc(S.cancel) for A,B,L,K in zip(As,Bs,Ls,[x,y,z,x,y])]
P=S.Matrix(S.symbols('P1:4'))
for side,v,j in [('H',z,U),('I',E,V)]:
 R=z*O.T+P*j.T
 slices=[(R*i)*v.T-sum(((A*i)*(C*R*B*v).T for A,B,C in zip(As,Bs,Cs)),S.zeros(3)) for i in [U,V,O]]
 assert slices[int(side=='H')].applyfunc(S.cancel)==S.zeros(3)
 assert slices[2][2,:]==v.T
 det=S.factor(slices[2].det())
 print(side,det)
 assert S.cancel(det*(k*m*n if side=='H' else k*l*h)) in (1,-1)
g=S.Matrix([[k*T**2,1,k*T]])
L=S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)])
J=k*(k-1)*T+k*T*(1-k*T)*X+k*T*(T-1)*Y+k*(T-1)*Z+(1-k*T)*D
assert S.cancel((g*Bs[2]*L)[0]-T*J)==0
for t,v in [(1/k,x),(1,y)]:
 for i,j in [(0,3),(1,4)]:
    r=Bs[i]*v+Bs[j]*v
    cross=r.cross(Bs[2]*v)
    assert any(S.cancel(val) in [X,-X,Y,-Y,Z,-Z,D,-D] for val in cross)
for A,B,C,N,L0 in [(a,b,m,n,l),(c,d,l,h,m)]:
 q0=C*w/(B-A+N*w)
 lam=S.cancel((k+q0)/(1+q0))
 den=B-A+(C+N)*w
 assert S.cancel(lam*den-(k*(B-A)+(k*N+C)*w))==0
 assert S.cancel(N*den.subs(w,-B/N)+A*N+B*C)==0
for s in [(1-k*b)*d+b,(1-k*d)*b+d,(1-c)*a+c,(1-a)*c+a]:
 assert S.cancel(s.subs({d:b/(k*b-1),c:a/(a-1)}))==0
print('PASS')
