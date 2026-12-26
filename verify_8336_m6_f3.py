"""Exact local control and checks for 8336_m6_f3.md. Python 3 + SymPy."""
import sympy as s
from itertools import product, combinations
I=s.eye(3)
e=[I[:,i] for i in range(3)]
def E(i,j):
    return e[i]*e[j].T
def vec(A):
    return A.reshape(9,1)
def flatten(A,B,C):
    return sum((s.kronecker_product(vec(a)*vec(b).T,c)
                for a,b,c in zip(A,B,C)),s.zeros(27))
def general_inverse_control():
    # Entries use zero-based subscripts.
    M=E(2,0)+E(1,2)
    D=s.diag(0,1,1)
    g=[D,E(1,0)+E(2,2),s.diag(1,0,1),2*I,-D-2*I,M-2*I]
    C=[D,g[1].T,g[2]]+[t.inv() for t in g[3:]]
    S=[E(i,j) for i,j in product(range(3),repeat=2)]
    a1,a4,a5,a6=S[:4]
    A=[a1,-a1-a4-a5,-a4-a6,a4,a5,a6]
    b2,b3,b4,b5,b6=S[:5]
    B=[-b4-b5-b6,b2,b3,b4,b5,b6]
    alpha=s.Matrix([[1,0],[1,0],[0,1],[1,1],[1,0],[0,1]])
    beta=s.Matrix([1,0,0,1,1,1])
    for V,R in [(A,alpha),(B,beta)]:
        L=s.Matrix.hstack(*map(vec,V))
        assert L.rank()==6-R.cols and L*R==s.zeros(9,R.cols)
        assert L[:,3:].rank()==3
    assert [c.rank() for c in C]==[2]*3+[3]*3
    assert all(c*t*c==c for c,t in zip(C,g))
    assert all(C[i]*d==s.zeros(3,1) and n.T*C[i]==s.zeros(1,3)
               for i,(d,n) in enumerate(zip([e[0],e[0],e[1]],[e[0],e[1],e[1]])))
    T=[sum((alpha[i,j]*beta[i]*g[i] for i in range(6)),s.zeros(3)) for j in range(2)]
    assert T==[s.zeros(3),M]
    assert M[:,1:].rank()==1 and M[1:,[0,2]].rank()==2
    F=flatten(A,B,C)
    G=flatten(A,B,[c.T for c in C])
    assert (F.rank(),G.rank())==(12,9)
    # Check the actual projection identity on the core, with the full
    # matrix multiplication permutation F_all used to align the indices.
    terms=[(E(i,j),E(j,k),E(k,i)) for i,j,k in product(range(3),repeat=3)]
    P=flatten(*zip(*terms))
    assert P*P.T==s.eye(27)
    Q=F*P.T
    assert (Q*Q-Q).rank()==12
    # Positive control from the first 12 standard products.
    R=flatten(*zip(*terms[:12]))*P.T
    assert R.rank()==12 and R*R==R and (s.eye(27)-R).rank()==15
    for a,z in product(A,e):
        lhs=Q*s.kronecker_product(vec(a),z)
        rhs=sum((s.kronecker_product(vec(v),c*a*b*z) for v,b,c in zip(A,B,C)),s.zeros(27,1))
        assert lhs==rhs
    for b,r in product(B,e):
        lhs=Q.T*s.kronecker_product(r,vec(b))
        rhs=sum((s.kronecker_product((a*b*c).T*r,vec(v)) for a,v,c in zip(A,B,C)),s.zeros(27,1))
        assert lhs==rhs
    print('local (11): (u,v)=(12,9), rank(T2)=2, rank(Q^2-Q)=', (Q*Q-Q).rank())
def symbolic():
    x,y=s.symbols('x y')
    A=s.Matrix([[x,y,0],[0,0,x],[0,0,y]])
    assert A.det()==0
    minors=[A.extract(i,j).det() for i,j in product(combinations(range(3),2),repeat=2)]
    assert {x*x,x*y,y*y}<=set(minors)
    # Section 4: unequal ranks on the (0,0,1) specialization.
    a=[0,0,1]
    assert [s.diag(*[u-v for v in a]).rank() for u in a]==[1,1,2]
    # Section 5: a 2 by 2 endomorphism preserving all directions is scalar.
    u,v,w,t=s.symbols("u v w t")
    L=s.Matrix([[u,v],[w,t]])
    h=s.Matrix([x,y])
    poly=s.Poly(h.row_join(L*h).det(),x,y)
    assert set(poly.coeffs())=={w,t-u,-v}
    # Two different eigenvalues with forced repetition amongst three forms.
    z=s.symbols('z')
    M=s.Matrix([[x,0,1],[0,y,2],[0,0,0]])
    assert s.expand((z*I-M).det()-z*(z-x)*(z-y))==0
    print('pencil minors and polynomial checks OK')
if __name__=='__main__':
    general_inverse_control()
    symbolic()
    print('PASS')
