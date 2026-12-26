"""Python 3 + SymPy. Exact controls for 8336_m6_f2.md."""
import sympy as s
from itertools import product
I=s.eye(3)
def E(i,j):
    return I[:,i-1]*I[:,j-1].T
def vec(A):
    return A.reshape(9,1)
def F(A,B,C):
    return sum((s.kronecker_product(vec(a)*vec(b).T,c)
                for a,b,c in zip(A,B,C)),s.zeros(27))
triples=[(E(i,j),E(j,k),E(k,i)) for i,j,k in product(range(1,4),repeat=3)]
P=F(*zip(*triples))
assert P*P.T==s.eye(27)
def factors(M):
    K=s.Matrix.hstack(*M.T.nullspace()).T
    assert K.rank()==6-M.cols and K*M==s.zeros(K.rows,M.cols)
    assert all(K[:,i]!=s.zeros(K.rows,1) for i in range(6))
    return [s.Matrix(list(K[:,i])+[0]*(9-K.rows)).reshape(3,3) for i in range(6)]
def check(alpha,beta,C,expected):
    A,B=factors(alpha),factors(beta)
    assert [c.rank() for c in C]==[2,2,2,2,3,3]
    d=[c.nullspace()[0] for c in C[:4]]
    n=[c.T.nullspace()[0] for c in C[:4]]
    def dim(R,V):
        return s.Matrix.hstack(*(s.kronecker_product(R[i,:].T,v)
                                 for i,v in enumerate(V))).rank()
    Q=F(A,B,C)*P.T
    out=(dim(alpha,n),dim(alpha,d),dim(beta,d),dim(beta,n),
         Q.rank(),F(A,B,[c.T for c in C]).rank())
    print('RA SA RB SB u v =',out,'rank(Q^2-Q) =',(Q*Q-Q).rank())
    assert out==expected and Q*Q!=Q
D=I-E(1,1)
G=E(2,1)+E(3,3)
H=I-E(2,2)
check(s.Matrix([[1,0],[0,1],[1,0],[0,1],[1,0],[0,1]]),
      s.Matrix([1,1,0,0,1,1]),
      [D,G,E(1,1)+E(3,2),H,(E(1,1)+2*E(3,3)-D).inv(),(E(2,1)-G.T).inv()],
      (4,3,2,1,12,9))
check(s.Matrix([1,1,0,0,1,1]),s.Matrix([0,0,1,1,1,1]),
      [D,G.T,D,G,I,-I],(2,1,2,1,12,10))
print('PASS')
