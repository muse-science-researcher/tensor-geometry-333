"""8336 (5,5). Python 3 + SymPy. Exact controls, not a search for decompositions."""
import sympy as s
from itertools import product
I=s.eye(3)
def E(i,j):
    return I[:,i-1]*I[:,j-1].T
def vec(A):
    return A.reshape(9,1)
def flat(terms):
    return sum((s.kronecker_product(vec(a)*vec(b).T,c)
                for a,b,c in terms),s.zeros(27))
P=flat((E(i,j),E(j,k),E(k,i)) for i,j,k in product((1,2,3),repeat=3))
assert P.T*P==s.eye(27)

def factors(rel):
    L=s.Matrix.hstack(*s.Matrix([rel]).nullspace()).T
    assert L.rank()==5 and L*s.Matrix(rel)==s.zeros(5,1)
    return [s.Matrix(list(L[:,i])+[0]*4).reshape(3,3) for i in range(6)]

def example(u):
    A=factors([1,1,0,0,1,1])
    B=factors([0,0,1,1,1,1])
    C=[I-E(1,1), E(1,2)+E(3,3), E(1,2)+E(2,3),
       E(1,1)+E(2,3), I, -I+2*(u-12)*E(3,3)]
    assert [c.rank() for c in C]==[2,2,2,2,3,3]
    assert C[0].nullspace()==C[1].nullspace()==[I[:,0]]
    assert C[2].T.nullspace()==C[3].T.nullspace()==[I[:,2]]
    assert (C[0]-C[1]).rank()==1
    Q=flat(zip(A,B,C))*P.T
    v=flat(zip(A,B,[c.T for c in C])).rank()
    assert (Q.rank(),v)==(u,10)
    assert (Q*Q-Q).rank()>u-12
    print('rank-only control',u,v,'projection error',(Q*Q-Q).rank())

def factorization():
    # The first two determinants are the diagonal scalar entries.
    a,b=s.symbols('a b')
    F=s.Matrix(2,4,s.symbols('f:8'))
    V=s.Matrix(4,2,s.symbols('v:8'))
    M=s.diag(0,0,a,b)-F.T*V.T
    assert s.expand(M.det(method='berkowitz')-a*b*F[:,:2].det()*V[:2,:].det())==0
    x,y,p,q,r,t=s.symbols('x y p q r t')
    d=s.Poly(x*(q*x+t*y)-y*(p*x+r*y),x,y)
    assert d.coeffs()==[q,t-p,-r]
    print('symbolic mixed 4x4 determinant and proportionality OK')

def abstract_checks():
    # L,R on 14 and 27 dimensions. These abstract pairs model only (1)-(5).
    for case in ('12','13a','13b'):
        L=s.eye(27)[:,:14]
        N=s.eye(14)
        if case=='12':
            L[:,0]=s.zeros(27,1)
            N[0,0]=N[1,1]=0
            N[0,1]=1
        elif case=='13a':
            L[:,0]=s.zeros(27,1)
            N[0,0]=0
            N[1,1]=2
        else:
            N[0,0]=0
            N[1,1]=2
        R=N.row_join(s.zeros(14,13))
        if case=='12':
            R[0,14]=1
        Q=L*R
        delta=s.eye(14)-R*L
        u=Q.rank()
        assert delta.rank()==2 and u==int(case[:2])
        assert (Q*Q-Q).rank()==u-12
        assert (s.eye(27)-Q).rank()==15
        print('abstract',case,'L,R ranks',L.rank(),R.rank(),'error',(Q*Q-Q).rank())
if __name__=='__main__':
    factorization()
    abstract_checks()
    for u in [12,13]:
        example(u)
    print('PASS')
