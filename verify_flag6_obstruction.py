"""Python 3 + SymPy. Run without -O. Exact checks for docs/flag6-obstruction.md (claim-187)."""
import sympy as S
from itertools import combinations,product
assert __debug__
M=S.Matrix.hstack
x,y,z=S.eye(3).columnspace()
o=0*x
s,t,u=S.symbols('s t u')
p=S.Matrix([s,t,u])
def check(cols):
    N=M(*cols)
    eq=[N.extract(i,j).det() for i in combinations(range(3),2)
        for j in combinations(range(N.cols),2)]
    for a in p:
        assert list(S.groebner(eq+[a-1],s,t,u))==[1]
for typ in [2,3]:
    k,m,n,l,h,a,b,c,d,rho=map(S.Integer,[2,1,2,3,4,1,2,3,3 if typ==2 else 4,5])
    A=[M(m*z+a*y,o,y),M(n*z+b*x,o,x),M(x+y,x+y,k*x+y),M(o,l*z+c*y,y),M(o,h*z+d*x,x)]
    W=y-c*z
    J=M(-c*x-b*W,rho*(-c*x-a*W),o) if typ==2 else M(-x/b-y/c+z,x/a+y/d-z,(1/c-1/d)*y)
    B=[M(o,x-z,z),M(k*x-z,o,z),J,M(z-y,o,y),M(o,z-k*y,k*y)]
    L=[M(y,z),M(x,z),M(x,y),M(x,x+y+z),M(y,x+y+z)]
    R=[M(ai*bi*li,di).inv()[:2,:] for ai,bi,li,di in zip(A,B,L,[x,y,z,x,y])]
    for i,j in product(range(5),repeat=2):
        assert R[j]*A[i]*B[j]*L[i]==(S.eye(2) if i==j else S.zeros(2))
    for ids in [(2,3,5),(1,3,4),(1,2,4,5)]:
        check([B[i-1].T*p for i in ids])
    for ids in [(2,3,4),(1,3,5),(1,2,4,5)]:
        check([A[i-1]*p for i in ids])
    print(typ,'25 blocks and 18 affine charts PASS')
# Exact symbolic check of the two crucial specializations in the left test
X,Y,Z,D,k=S.symbols('X Y Z D k')
J=M(-Y*x-Z*y+z,X*x+D*y-z,(Z-D)*y)
for g in [1,k]:
    assert S.expand(sum((J.T*S.Matrix([1,1,g]))[:2])-(X-Y-Z+D))==0
    # end of symbolic checks
assert B[0].T*y==o
print('PASS')
