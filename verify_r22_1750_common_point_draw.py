"""Python 3 + SymPy, exact arithmetic. Run normally (assertions enabled)."""
import sympy as S
q,w,k,T=S.symbols('q w k T')
def forms(m,n,l,h,a,b,c,d):
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 F=(1+q)*(C+q*B)-(k+q)*B*C
 G=(1+q)*(A+q*D)-(k+q)*A*D
 H=A-q*B
 I=C-q*D
 return F,G,H,I,A,B,C,D
from itertools import combinations
def local(data):
 typ,k,m,n,l,h,a,b,c,d=map(S.Rational,data)
 x,y,z=[S.eye(3)[:,i] for i in range(3)]
 o=0*x;M=S.Matrix.hstack
 A=[M(m*z+a*y,o,y),M(n*z+b*x,o,x),M(x+y,x+y,k*x+y),M(o,l*z+c*y,y),M(o,h*z+d*x,x)]
 if typ==2:
    t=-c
    J=M(t*x-b*(y+t*z),t*x-a*(y+t*z),o)
 else:
    r=-1/b;s=-1/c;u=1/a+r;v=1/c-1/d
    J=M(r*x+s*y+z,(u-r)*x-(v+s)*y-z,v*y)
 B=[M(o,x-z,z),M(k*x-z,o,z),J,M(z-y,o,y),M(o,z-k*y,k*y)]
 L=[M(y,z),M(x,z),M(x,y),M(x,x+y+z),M(y,x+y+z)]
 C=[f*M(g*j*f,d0).inv()[:2,:] for g,j,f,d0 in zip(A,B,L,[x,y,z,x,y])]
 for i in range(5):
    for j in range(5):
        assert C[j]*A[i]*B[j]*C[i]==(C[i] if i==j else S.zeros(3))
 print('rational local CAB 25/25')

import random
assert __debug__
seed=9570124979999142321
data=random.Random(seed).sample(range(1,51),8)
assert data==[11,24,31,42,3,32,1,34]
m,n,l,h,a,b,c,d=map(S.Integer,data)
Q=((c-d)*m-(a-b)*l)/((c-d)*n-(a-b)*h)
W=(b-a)*Q/(m-n*Q)
k=(1+Q)*(1/(b+n*W)+Q/(c*Q+l*W))-Q
print(data,'q,w,k',Q,W,k)
assert k not in (0,1) and k*b*d!=b+d and a*c!=a+c
assert 1/a-1/b!=1/c-1/d
local([3,k]+data)
F,G,H,I,A,B,C,D=forms(*data)
f=[F,G,H,I]
assert all(r.subs({q:Q,w:W})==0 for r in f)
assert all(r.subs({q:Q,w:W})!=0 for r in [A,B,C,D])
# Check cubic line components and the 8 single points.
E=[]
for R,t,u,v,z in [(F,b,n,c,l),(G,d,h,a,m)]:
    E.extend([(-1,-t/u),(-1,v/z),(t*z/(u*v),-t/u)])
    assert R.subs({q:-k,w:0})!=0
    for i in [0,(1/k-t)/u]:
        for j in [0,(1-v)/z]:
            assert S.expand(R.subs(w,i+j*q))!=0
for t,u,v,z in [(b,n,a,m),(d,h,c,l)]:E.append((t*z/(u*v),-t/u))
assert len(set(E))==8 and all(v!=0 for _,v in E)
assert a*l!=c*m and b*h!=d*n and (1-a)*l!=(1-c)*m
for Q1,W1 in E:
    assert sum(r.subs({q:Q1,w:W1})==0 for r in (A,B,C,D,1+q))==2
    assert sum(r.subs({q:Q1,w:W1})==0 for r in f)==1
# Pair intersections. Recover w as a function of q in each pair.
def poly(e):
    return S.Poly(e,q,domain=S.QQ)
def num(e):
    return S.cancel(e).as_numer_denom()[0]
def coprime(r,s):
    return r.gcd(s).degree()==0
common=poly(q-Q)
rest=poly(1)
P=S.Poly(1,T,domain=S.QQ)
for (i,j),size in zip(combinations(range(4),2),[5,3,3,3,3,1]):
    x,y=f[i],f[j]
    assert S.Poly(x,q,w).gcd(S.Poly(y,q,w)).total_degree()==0
    R=poly(S.cancel(S.resultant(x,y,w)/(q*(k+q) if j==1 else q)))
    assert R.degree()==size and coprime(R,R.diff()) and R.eval(Q)==0
    L=S.Poly(n*l*G-m*h*F if j==1 else y,w)
    assert L.degree()==1 and coprime(R,poly(L.nth(1)))
    w1=-L.nth(0)/L.nth(1)
    for t in [x,y]:assert poly(num(t.subs(w,w1))).rem(R).is_zero
    for t in (q,1+q,k+q,A,B,C,D):assert coprime(R,poly(num(t.subs(w,w1))))
    R=R.exquo(common)
    assert coprime(R,rest)
    rest*=R
    if not R.degree():continue
    if j==1: quadratic=(k-1)*(1/B+q/C-k*T)-k*(1-T)**2/B+(1-k*T)**2*q/A
    elif i==0: quadratic=k*T*T/B+q/C-k*T
    else: quadratic=k*T*T*q/A+1/D-k*T
    g,den=S.cancel(quadratic.subs(w,w1)).as_numer_denom()
    assert coprime(R,poly(den))
    P*=S.Poly(S.resultant(R.as_expr(),g,q),T,domain=S.QQ)
Y=S.Poly((k*T*T/B+q/C-k*T).subs({q:Q,w:W}),T,domain=S.QQ)
assert rest.degree()==12 and P.degree()==24 and coprime(P,P.diff()) and coprime(P,Y)
print('12 ordinary points, 1 common point, 8 singles')
print('degree 24; gcd(P,dP) = gcd(P,Y) = 1')
print('PASS')
