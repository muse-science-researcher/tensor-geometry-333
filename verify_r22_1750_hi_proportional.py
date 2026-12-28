"""Symbolic checks for docs/r22-1750-hi-proportional.md (claim-171), Python 3 + SymPy."""
import sympy as S
a,b,c,d,m,n,k,u,v,T,t,p,q,w=S.symbols('a b c d m n k u v T t p q w')
A=a*q+m*w;B=b*p+n*w;C=u*A+v*q;D=u*B+v*p
F=(p+q)*(p*C+q*B)-(k*p+q)*B*C
G=(p+q)*(p*A+q*D)-(k*p+q)*A*D
H=p*A-q*B
assert S.expand(F-G-((u-1)*(p+q)+v*(k*p+q))*H)==0
P=n*(t-a);Q=m*(t-b);W=(t-b)*(t-a)
h={p:P,q:Q,w:W}
for e in [H,A-q*t,B-p*t]: assert S.expand(e.subs(h))==0
Y=S.Matrix([u*t+v,t,-t*(u*t+v)])
g=S.Matrix([[k*T*T,1,k*T]])
assert S.degree((g*Y)[0],t)==2
R=(P+Q)*(u*t+v+t)-(k*P+Q)*t*(u*t+v)
assert S.degree(R,t)==3
assert S.expand(R.subs(t,0)-v*(P+Q).subs(t,0))==0
L=S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)])
V=S.Matrix([0,1,0]);U=S.Matrix([1,0,0])
for N,r in [(S.Matrix.hstack(0*U,U,0*U),k*T*T*(1-k*T)),(S.Matrix.hstack(0*U,V,-V),T*(1-k*T)),(S.Matrix.hstack(U,0*U,0*U),k*T*T*(1-T)),(S.Matrix.hstack(V,0*U,-V),k*T*(1-T))]:
 assert S.expand((g*N*L)[0]-r)==0
alpha,beta,ga,de=S.symbols('alpha beta ga de')
N=S.Matrix.hstack(S.Matrix([beta,ga,-1]),-S.Matrix([alpha,de,-1]),(de-ga)*V)
r=(k-1)*(beta+ga-k*T)-k*(1-T)**2*beta+(1-k*T)**2*alpha
assert S.expand(((g*N*L)[0]-T*r).subs(de,beta+ga-alpha))==0
print('PASS')
