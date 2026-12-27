"""Exact checks for 8336_next.md. Python 3, SymPy. Run without -O."""
import sympy as s
from itertools import combinations,product
assert __debug__
M=s.Matrix.hstack
def sym(name,r,c):
    return s.Matrix(r,c,s.symbols(f"{name}0:{r*c}"))
# §1.6, rank-two correction to two diagonal entries
F=s.Matrix([[1,2,3,4],[2,-3,5,-1]])
V=s.Matrix([[3,1],[1,-2],[2,4],[7,5]])
a,b=s.symbols('a b')
for k in [1,2,3]:
    j,l=[t for t in [1,2,3] if t!=k]
    E=s.zeros(4)
    E[j,2]=a
    E[l,3]=b
    assert s.expand((E-F.T*V.T).det()-(-1)**(k+1)*a*b*F[:,[0,k]].det()*V[:2,:].det())==0
# generic case with common diagonal positions 3,4
F,V=sym('f',2,4),sym('g',4,2)
assert s.expand((s.diag(0,0,a,b)-F.T*V.T).det(method="berkowitz")-a*b*F[:,:2].det()*V[:2,:].det())==0
print('§1 mixed minors OK')
low=[0,2,3]
cases=[(i,j,m,n) for i in range(3) for j in range(i+1)
       for m in range(low[i],6) for n in range(low[j],6)
       if m+n<=2*(i+j)-1-int(i==j==2)]
assert cases==[(2,0,3,0),(2,1,3,2),(2,2,3,3)]
print('§2 integer bounds',cases)
I=s.eye(3)
x,y,z=[I[:,j] for j in range(3)]
o=0*x
h=x+y+z
M=s.Matrix.hstack
A=[M(o,z,y),M(o,z,x),M(x+y,y-x,o),M(x+z,o,y-x-z),M(z,o,x-z)]
B=[M(o,x+z-y,y),M(x+z+y,o,y),M(y,x,o),M(z,o,x+z),M(o,-z,x+z)]
D=[x,y,z,x,y]
L=[M(y,x-z),M(x,y+z),M(x,y),M(x,z),M(y,z)]
C=[l*M(a*b*l,d).inv()[:2,:] for a,b,l,d in zip(A,B,L,D)]
R=[M(a*b*l,d).inv()[:2,:] for a,b,l,d in zip(A,B,L,D)]
assert all(t.rank()==2 for t in A+B+C)
for i,j in product(range(5),repeat=2):
    assert C[j]*A[i]*B[j]*C[i]==(C[i] if i==j else s.zeros(3))
H=M(*[s.kronecker_product(a.reshape(9,1),l) for a,l in zip(A,L)])
J=s.Matrix.vstack(*[s.kronecker_product(r,b.reshape(1,9)) for r,b in zip(R,B)])
assert J*H==s.eye(10)
T=s.eye(27)-H*J
assert T*T==T and T.rank()==17 and T[18:,:].rank()==5
print('§3 CAB 25/25, residual 17, projected 5')
u,v,w=s.symbols('u v w')
t=s.Matrix([u,v,w])
N=M(*[B[j]*t for j in [0,1,3,4]])
assert N==s.Matrix([[v,u,w,w],[w-v,u+w,0,0],[v,u,u+w,w-v]])
q=s.expand(N[:2,:2].det())
r=s.expand(N[[0,2],2:].det())
assert q==2*u*v+v*w-u*w and r==s.expand(-w*(u+v))
assert q.subs(w,0)==2*u*v and s.expand(q.subs(v,-u)+2*u*(u+w))==0
# Every 3-minor is a product of one pair determinant and a linear form
assert [s.expand(N[:,list(c)].det()) for c in combinations(range(4),3)]==[s.expand(g) for g in (q*u,-q*v,-(w-v)*r,-(u+w)*r)]
rows=[]
for p in (x,y,z,x-y-z):
    Np=N.subs(dict(zip(t,p)))
    assert Np.rank()==2
    rows.append(s.kronecker_product(Np.T.nullspace()[0],p))
S=M(*rows)
assert S.rank()==4 and M(T[18:,:],S).rank()==5
print('§3 attainable row span 4 < 5. PASS')
