"""Symbolic checks, Python 3 + SymPy."""
import sympy as S
a,b,c,k,m,n,l,h,r,Q,w,d,T=S.symbols('a b c k m n l h r Q w d T')
x,y,z=[S.eye(3)[:,i] for i in range(3)]
U,V,O=x,y,z
E=x+y+z
M=S.Matrix.hstack
A4=M(0*x,l*z+c*y,y); A5=M(0*x,h*z+c*x,x)
B1=M(0*x,U-O,O);B2=M(k*U-O,0*x,O)
B4=M(O-V,0*x,V);B5=M(0*x,O-k*V,k*V)
B3=M(-c*U-b*(V-c*O),-r*c*U-r*a*(V-c*O),0*x)
for A,B,L,v,j in [(A4,B4,M(x,E),x,((1-c)*E-x)/l),(A5,B5,M(y,E),y,((1-k*c)*E-y)/(k*h))]:
 C=L*M(A*B*L,v).inv()[:2,:]
 assert (C*z-j).applyfunc(S.cancel)==S.zeros(3,1)
 assert B*E==O
assert B1*E==U and B2*E==k*U
for t,v in [(1/k,x),(1,y)]:
 g=S.Matrix([[k*t*t,1,k*t]])
 for P,R in [(B2,B5),(B1,B4)]:
    assert (g*P*v)[0]==(g*R*v)[0]==0
    W=(P*v+R*v).cross(B3*v)
    print('cross',W.applyfunc(S.factor).T)
    if t==1/k and P==B2: assert S.expand(W[1]-k*c*W[0])==c
    elif t==1 and P==B1: assert S.expand(W[1]-c*W[0])==c*r
    else: assert S.simplify(W[1]) in (-c,-c*r)
A,B,D=a*Q+m*w,b+n*w,c+h*w
F=(1+Q)*(D+B)-(k+Q)*B*D
G=(1+Q)*(A+Q*D)-(k+Q)*A*D
assert S.expand(G-Q*F-(A-Q*B)*((1+Q)-(k+Q)*D))==0
assert S.expand(F.subs({Q:-k,b:-c,n:-h}))==0
assert S.expand(G.subs({Q:-k,a:-c,m:k*h}))==0
R=M(-((1-c)*E-x)/l,-((1-k*c)*E-y)/(k*h),E)
assert S.cancel(R.det()-1/(k*l*h))==0
print("PASS")
