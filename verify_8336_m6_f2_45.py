"""Exact checks for 8336_m6_f2_45.md. Python 3 and SymPy. No random samples."""
from itertools import product
import sympy as s
x,y,z=s.symbols('x y z')
I=s.eye(3)
e=[I[:,i] for i in range(3)]
def E(i,j):
    return e[i-1]*e[j-1].T

def control():
    # Rebuild the (4,5) example in the preceding note.
    D=I-E(1,1)
    G=E(2,1)+E(3,3)
    H=I-E(2,2)
    alpha=s.Matrix([[1,0],[0,1],[1,0],[0,1],[1,0],[0,1]])
    beta=s.Matrix([1,1,0,0,1,1])
    C=[D,G,E(1,1)+E(3,2),H,(E(1,1)+2*E(3,3)-D).inv(),(E(2,1)-G.T).inv()]
    g=[c.T for c in C[:4]]+[c.inv() for c in C[4:]]
    assert all(c*t*c==c for c,t in zip(C,g))
    d=[c.nullspace()[0] for c in C[:4]]
    n=[c.T.nullspace()[0] for c in C[:4]]
    def prod(V):
        return s.Matrix.hstack(*(s.kronecker_product(alpha[i,:].T,v)
                                  for i,v in enumerate(V)))
    L,R=prod(n),prod(d)
    assert (L.rank(),R.rank())==(4,3)
    T=[sum((beta[i]*alpha[i,j]*g[i] for i in range(6)),s.zeros(3)) for j in range(2)]
    P=I[:,1:]
    assert R.row_join(s.Matrix.vstack(*T)*P).rank()==3
    # k=1 and k'=0.
    assert (e[2].T*s.Matrix.hstack(*T)*s.Matrix.hstack(*L.T.nullspace())).rank()==1
    assert d[1]==d[3] and s.Matrix.hstack(*d[:3]).rank()==3
    print('kernel reduction: RA=4 SA=3 k=1 kprime=0, pair (2,4) before swap')

def pencil():
    # H maps W=span(e1,e2) into D=e1.
    A=s.Matrix([[x,y,0],[0,0,x],[0,0,y]])
    C2=E(3,1)+E(2,3)
    C3=E(1,1)+E(3,2)
    C5=s.Matrix([[0,1,1],[1,0,0],[0,-1,0]])
    B2=s.Matrix([[1,0,1],[0,0,1],[0,1,0]])
    B3=s.Matrix([[0,0,0],[1,0,0],[-1,0,-1]])
    B5=s.Matrix([[0,1,0],[0,0,0],[1,0,0]])
    assert C2.nullspace()==[e[1]] and C3.nullspace()==[e[2]]
    assert C5.det()!=0
    M=C2*A*B2
    N=(x+y)*I-M
    assert C3*A*B3==y*I-M
    assert C5*A*B5==N
    assert s.expand((z*I-M).det()-z*(z-y)*(z-x-y))==0
    assert (M.subs(y,0).rank(),(y*I-M).subs(x,0).rank())==(1,1)
    assert N.subs(x,0).rank()==1
    assert s.Matrix.vstack(B2[2,:],B5[2,:]).rank()==2
    print('reduced pencil: lambda=y, mu=x+y; final row proportionality fails')

def normalize():
    # Equal C case: relation coefficients (2,3), (3,-2).
    a=s.Matrix([2,3])
    b=s.Matrix([3,-2])
    R=a.row_join(s.Matrix([1,0]))
    assert R.inv()*a==s.Matrix([1,0]) and R.T*b==s.Matrix([0,3])
    A=s.Matrix([[1,2],[3,4],[5,6]])
    B=s.Matrix([[3,1],[2,4],[0,1]])
    assert (A*R)*(B*R.inv().T).T==A*B.T
    profiles=set()
    for bits in product(range(4),repeat=4):
        t,u,h=[bits.count(k) for k in [1,2,3]]
        if min(t,u)>=1 and min(t+h,u+h)>=2:
            profiles.add((max(t,u),min(t,u),h))
    assert profiles=={(2,2,0),(1,1,1),(2,1,1),(1,1,2)}
    print('support profiles:',sorted(profiles))
if __name__=='__main__':
    control()
    pencil()
    normalize()
    print('PASS')
