"""Run with Python 3 and SymPy. Exact rational checks for direction0.md."""
from itertools import combinations, combinations_with_replacement
import sympy as s
H=list(combinations_with_replacement(range(3),2))
P=list(combinations(range(6),2))
Q=list(combinations(range(6),3))
def sign(t):
    return (-1)**sum(a>b for a,b in combinations(t,2))
def wedge(r):
    return s.Matrix(20,15,lambda i,j: sign((r,)+P[j]) if tuple(sorted((r,)+P[j]))==Q[i] else 0)
W=list(map(wedge,range(6)))
h=lambda i,j:H.index(tuple(sorted((i,j))))
T=s.Matrix.vstack(*(s.Matrix.hstack(*(W[h(i,j)] for j in range(3))) for i in range(3)))
for w,m,d in [((4,1,0),1,1),((3,2,0),2,3),((3,1,1),4,4),((2,2,1),5,9)]:
    I=[15*j+t for j in range(3) for t,(a,b) in enumerate(P)
       if tuple((H[a]+H[b]+(j,)).count(i) for i in range(3))==w]
    B=T[:,I]
    assert len(I)==m and (B.T*B).det()==d
assert T.rank()==45
x=s.symbols('x0:3')
V=s.zeros(6,3)
for i in range(3):
    for j in range(3):V[h(i,j),j]+=x[i]
q=[]
for t in Q:
    c=tuple(i for i in range(6) if i not in t)
    q.append(s.expand(sign(t+c)*V[list(c),:].det()))
coeff=s.Matrix([[s.Poly(p,*x).coeff_monomial(s.prod(x[i] for i in u)) for p in q]
                for u in combinations_with_replacement(range(3),3)])
assert coeff.rank()==10
assert all(s.expand(p)==0 for p in (s.Matrix(1,60,[a*b for a in x for b in q])*T))
D=s.diag(T,T)
e=s.eye(6)
for name,indices,expected in [
 ('zero',[],0),('one',[0],10),('split',[0,4],20),
 ('concentrated',[0,1],26),('rotated',[e[:,0]+e[:,3],e[:,1]+e[:,4]],26),
 ('coprime',[0,e[:,1]+e[:,3],4],33),('linear gcd',[0,1,5],36),
 ('common factor',[0,3,e[:,1]+e[:,5]],36),('one row',[0,1,2],45)]:
    U=s.Matrix.hstack(*(e[:,i] if isinstance(i,int) else i for i in indices)) if indices else s.zeros(6,0)
    R=s.Matrix.hstack(*U.T.nullspace()).T
    k=90-(s.kronecker_product(R,s.eye(20))*D).rank()
    print(name,k)
    assert k==expected
print('PASS')
