#!/usr/bin/env python3
"""Exact examples and finite case checks for 8336_f5.md. Python 3 + SymPy.
All small matrices are over Q. No numeric optimizer or SMT solver is used.
The general proof is in the accompanying Markdown file.
"""
from itertools import product
from random import Random
import sympy as s

def check(ok,what):
    if not ok: raise AssertionError(what)
I=s.eye(3)
def vec(A): return A.reshape(9,1)
def cols(xs): return s.Matrix.hstack(*xs)
def kron(A,B): return s.kronecker_product(A,B)
def ranks(A,B,C):
    # F_N has rows (ij,k) and columns (pq,h). F_T swaps k and h.
    L=kron(cols(A),I)
    R=kron(cols(B),I)
    D=s.diag(*C)
    return ((L*D*R.T).rank(),(L*D.T*R.T).rank())

def finite():
    # For a=b=4 we use |rank_N-rank_T| <= 5-f.
    # With just one relation, intersecting the support with the lone
    # rank-two term costs 2 instead of 3 columns, in both orientations.
    def possible(tail,f):
        out=[]
        for a,b in product(range(6),repeat=2):
            if 3*min(a,b)<27-tail: continue
            if a==b==5: pairs=[(10+f,10+f)]
            elif min(a,b)==4 and max(a,b)==5:
                pairs=[(10+f-h,10+f-h) for h in ([3] if f==5 else [2,3])]
            elif a==b==4:
                pairs=[(n,t) for n,t in product(range(13),repeat=2)
                       if abs(n-t)<=5-f]
            else: raise AssertionError('unhandled dimensions')
            for n,t in pairs:
                if n>=27-tail and t+18-a-b<=tail+3: out.append((a,b,n,t))
        return out
    for f in [4,5]: check(possible(16,f)==[],'tail <= 16')
    check(possible(17,5)==[(4,4,10,10)],'tail 17')
    print('PASS: tail <=16 excluded for f=4,5. Tail 17, f=5 forces (4,4,10,10)')

def examples():
    e=[s.eye(9)[:,i] for i in range(4)]
    A=e+[-sum(e,s.zeros(9,1))]
    B=e[:3]+[-sum(e[:3],s.zeros(9,1)),e[3]]
    for h in range(4):
        S=s.diag(*([1]*h+[0]*(3-h)))
        C=[I]*4+[(S-4*I).inv()]
        check(ranks(A,A,C)==(9+h,9+h),'inverse sum')
    C=[I]*3+[s.diag(-2,-2,-3).inv(),s.Matrix([[0,1,0],[0,0,1],[0,0,0]])]
    check(ranks(A,B,C)==(11,10),'gap one')
    check(ranks(B,A,C)==(10,11),'reverse gap')
    print('PASS: all four inverse-sum ranks, and sharp gaps +1 and -1')
    rng=Random(8336)
    def randinv():
        while True:
            x=s.Matrix(3,3,[rng.randint(-3,3) for _ in range(9)])
            if x.det(): return x
    for u,v in product([0,1],repeat=2):
        # nonzero relations even when the fifth coefficient vanishes
        alpha=s.Matrix([1,2,0,1,u])
        beta=s.Matrix([-1,0,3,1,v])
        def lift(c):
            return [e[0],e[1],e[2],-c[0]*e[0]-c[1]*e[1]-c[2]*e[2]-c[4]*e[3],e[3]]
        X,Y=lift(alpha),lift(beta)
        for _ in range(3):
            C=[randinv() for _ in range(4)]+[randinv()*s.diag(1,1,0)*randinv()]
            n,t=ranks(X,Y,C)
            S=sum((alpha[i]*beta[i]*C[i].inv() for i in range(4)),s.zeros(3))
            for Z,H,k in [(C[4],S,n),(C[4].T,S.T,t)]:
                W=Z.row_join(u*I).col_join((v*I).row_join(-H))
                check(k==6+W.rank(),'bordered rank')
            check(abs(n-t)<=1,'gap bound')
    print('PASS: 12 exact bordered-matrix examples across 4 zero patterns')

# Laderman coefficient triples, row-major and with the third factor transposed
# relative to output coefficients. Also verified below by the tensor identity.
data=[
    [[1, 1, 1, -1, -1, 0, 0, -1, -1], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0]],
    [[1, 0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 1, -1, -1, -1, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0]],
    [[-1, 0, 0, 1, 1, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0]],
    [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 1]],
    [[-1, 0, 0, 0, 0, 0, 1, 1, 0], [1, 0, -1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 1]],
    [[-1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 1, 1, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1]],
    [[1, 1, 1, 0, -1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1, 0], [-1, 0, 1, 1, -1, -1, -1, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, -1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0, 1, -1, 0], [0, 0, 1, 1, 0, 1, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, -1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 0, 1, 1, 1, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, -1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0]],
    [[0, 0, -1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, -1], [0, 1, 0, 0, 0, 0, 1, 1, 0]],
    [[0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]],
]
def six():
    # The inverse-weight formula with two relations on both sides, section 5.2.
    rng=Random(114)
    for a,b in [(4,4),(4,5),(5,4)]:
        def sample(r):
            E=s.eye(9)[:,:r]
            Z=E.row_join(E*s.Matrix(r,6-r,[rng.randint(1,4) for _ in range(r*(6-r))]))
            return Z,cols(Z.nullspace())
        A,PA=sample(a)
        B,PB=sample(b)
        C=[]
        while len(C)<6:
            c=s.Matrix(3,3,[rng.randint(-2,2) for _ in range(9)])
            if c.det(): C.append(c)
        n,t=ranks([A[:,i] for i in range(6)],[B[:,i] for i in range(6)],C)
        D=s.diag(*[c.inv() for c in C])
        Q=kron(PB.T,I)
        P=kron(PA,I)
        base=3*(a+b-6)
        check(n==base+(Q*D*P).rank() and t==base+(Q*D.T*P).rank(),'six blocks')
    print('PASS: six-block comparison with relation dimensions (2,2), (2,1), (1,2)')

def laderman():
    # Compute the two full tensor matrices directly by their indices.
    N=s.zeros(27)
    T=s.zeros(27)
    for i,j,k in product(range(3),repeat=3):
        N[9*i+3*j+k,9*j+3*k+i]=1
        T[9*i+3*j+i,9*j+3*k+k]=1
    check((N.rank(),T.rank())==(27,3),'base ranks')
    for axis in range(3):
        A,B,C=([s.Matrix(t[(axis+i)%3]) for t in data] for i in range(3))
        C=[v.reshape(3,3) for v in C]
        high=[i for i,c in enumerate(C) if c.rank()>1]
        tail=[i for i,c in enumerate(C) if c.rank()==1]
        check((len(high),len(tail))==(6,17),'Laderman type')
        for trans,target in [(False,N),(True,T)]:
            F=sum((kron(a*b.T,c.T if trans else c) for a,b,c in zip(A,B,C)),s.zeros(27))
            check(F==target,'all 729 coefficients')
        a,b,c=([v[i] for i in high] for v in [A,B,C])
        n,t=ranks(a,b,c)
        def quotient(W,dual):
            base=kron(cols([W[i] for i in high]),I)
            extra=[kron(W[i],C[i].T if dual else C[i]) for i in tail]
            return base.rank()//3,cols([base]+extra).rank()-base.rank()
        x,p=quotient(A,True)
        y,q=quotient(B,False)
        check((x,y,n,t,p,q)==(6,6,14,14,3,3),'exact equality')
        check(t+p+q==len(tail)+3,'saturation')
    print('PASS: Laderman, 729 entries in each cyclic direction, (a,b,N,T,p,q)=(6,6,14,14,3,3)')

if __name__=='__main__':
    print('SymPy',s.__version__)
    finite()
    examples()
    six()
    laderman()
