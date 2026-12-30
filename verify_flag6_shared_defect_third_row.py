"""Run with Python 3 + SymPy, without -O. Symbolic checks for docs/flag6-shared-defect-third-row.md."""
import sympy as s
from itertools import combinations
assert __debug__
k,a,b,c,p,q,r,t,h=s.symbols('k a b c p q r t h')
x,y,z=s.eye(3).columnspace()
o=x*0
M=s.Matrix.hstack
B=[M(o,x-z,z),M(k*x-z,o,z),M(z-y,o,y),M(o,z-k*y,k*y)]
def proj(g):return s.Matrix.vstack(*[g*v for v in B])
v=proj(s.Matrix([[a,b,c]]))
f=c**2-k*a*b
assert [s.expand(v[list(ids),:].det()) for ids in combinations(range(4),3)]==[s.expand(w*f) for w in [a-c,k*a-c,c-b,c-k*b]]
print('minors',[s.factor(v[list(ids),:].det()) for ids in combinations(range(4),3)])
def plane(p,q):return s.Matrix([[0,k*p],[k*p,0],[q,0],[0,k*q]])
g=s.Matrix([[k*p*p,q*q,k*p*q]])
coef=s.Matrix([[k*p-q,0,q],[0,p-q,q]])
assert (proj(g)-plane(p,q)*coef).applyfunc(s.expand)==s.zeros(4,3)
L=s.Matrix([q*(q-p),q*(q-k*p),(q-p)*(q-k*p)])
assert (coef*L).applyfunc(s.expand)==s.zeros(2,1)
assert s.factor(M(plane(p,q),plane(r,t)).det()) in [k**3*(p*t-q*r)**2,-k**3*(p*t-q*r)**2]
print('disjoint planes PASS')
# 27 x 9 matrix of the third row after regrouping
def rowcut(A,B,L,R):
    # rows indexed by input X coordinate, output Y and Z
    # columns by input Y and Z
    cut=s.zeros(27,9)
    cut[18:,:]=s.eye(9)
    for a0,b0,l0,r0 in zip(A,B,L,R):
        z0=l0*r0
        cut-=s.Matrix.vstack(*[s.kronecker_product(a0[2,:].T,z0[:,u0])
                                  for u0 in range(3)])*b0.reshape(1,9)
    return cut
for typ in [2,3]:
    k,m,n,l,h,a,b,c,d,rho=map(s.Integer,[2,1,2,3,4,1,2,3,3 if typ==2 else 4,5])
    A=[M(m*z+a*y,o,y),M(n*z+b*x,o,x),M(x+y,x+y,k*x+y),M(o,l*z+c*y,y),M(o,h*z+d*x,x)]
    w=y-c*z
    J=M(-c*x-b*w,rho*(-c*x-a*w),o) if typ==2 else M(-x/b-y/c+z,x/a+y/d-z,(1/c-1/d)*y)
    B=[M(o,x-z,z),M(k*x-z,o,z),J,M(z-y,o,y),M(o,z-k*y,k*y)]
    L=[M(y,z),M(x,z),M(x,y),M(x,x+y+z),M(y,x+y+z)]
    R=[M(ai*bi*li,di).inv()[:2,:] for ai,bi,li,di in zip(A,B,L,[x,y,z,x,y])]
    for i,j in combinations(range(5),2):
        assert R[j]*A[i]*B[j]*L[i]==R[i]*A[j]*B[i]*L[j]==s.zeros(2)
    for i in range(5):assert R[i]*A[i]*B[i]*L[i]==s.eye(2)
    Q=rowcut(A,B,L,R)
    assert Q[:18,:].rank()==4 and Q.rank()==9
    print('form',typ,'third row ranks 4,9 PASS')
print('ALL PASS')
