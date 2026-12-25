#!/usr/bin/env python3
"""Exact checks for 8336_312.md, using Python 3 and SymPy."""
from itertools import product, combinations
import sympy as sp

I = sp.eye(3)
e1,e2,e3 = I.columnspace()
def check(test, label):
    if not test:
        raise AssertionError(label)

def boundary():
    S=sp.Matrix.hstack(e2,e3,e1)
    T=S*sp.diag(1,2,3)
    W=sp.diag(0,1,2)
    A=[S*W*S.T,S,T]
    B=[I,T,S]
    V=[I,T,S]
    U=[W,S,T]
    D=[a*b-v*u for a,b,v,u in zip(A,B,V,U)]
    for s,t in product(range(3),repeat=2):
        check(A[s]*B[t]-V[t]*U[s]==(D[s] if s==t else sp.zeros(3)), 'anchor')
    dets=[d.det() for d in D]
    check(all(d!=0 for d in dets),'singular D')
    J=sp.Matrix.hstack(e1,e3)
    R=I[:2,:]
    Vs=e1[:2,:]*e1.T
    As=I
    Bs=(e2+e3)*e3.T
    for i in range(3):
        check(As*B[i]*J==V[i]*J, 'extra A')
        check(R*A[i]*Bs==Vs*U[i], 'extra B')
    E=R*As*Bs*J-Vs*J
    check(E==sp.diag(-1,1),'extra diagonal')
    print('PASS: (3,1,2) boundary, det D =',dets,'det E =',E.det())

    # Return to the original + sign, including the rectangular blocks.
    L=[d.inv() for d in D]+[J*E.inv()]
    Q=[-U[i]*L[i] for i in range(3)]+[-J*E.inv()]
    Rlist=[I,I,I,R]
    A.append(As)
    B.append(Bs)
    V.append(Vs)
    c=[3,3,3,2]
    for s,t in product(range(4),repeat=2):
        rhs=sp.eye(c[s]) if s==t else sp.zeros(c[t],c[s])
        check(Rlist[t]*A[s]*B[t]*L[s]+V[t]*Q[s]==rhs,'claim-103')
    check([(L[i]*Rlist[i]).rank() for i in range(4)]==c,'C ranks')
    check((As.rank(),Bs.rank(),(L[3]*R).rank())==(3,1,2),'extra ranks')
    check((sp.Matrix.vstack(*V)*sp.Matrix.hstack(*Q)).rank()==3,'local rank')
    print('PASS: all 16 original blocks, C ranks, local defect rank 3')

def finite_checks():
    # Independent coefficient sums on disjoint supports.
    sizes=set()
    for tags in product(range(3),repeat=4):
        if 1 not in tags or 2 not in tags: continue
        sizes.add(tuple(sorted([tags.count(1),tags.count(2)])))
    check(sizes=={(1,1),(1,2),(1,3),(2,2)},'support sizes')
    # For y_a+y_b+y_c=0, solve l_ij(y_t) = delta_it-delta_jt.
    Y=sp.Matrix([[1,0,-1],[0,1,-1]])
    rows=[]
    for i,j in [(0,1),(0,2),(1,2)]:
        target=I[i,:]-I[j,:]
        ell=target[:,:2]
        check(ell*Y==target,'ell_ij')
        rows.append(ell)
    check(sp.Matrix.vstack(*rows[:2]).det()==1,'independence')
    # Section 4.3. Rank-one B occurs at most once. If H are not all
    # equal, some unequal pair has a remaining index with rank two.
    for labels in product(range(3),repeat=3):
        if len(set(labels))==1: continue
        for low in [None,0,1,2]:
            check(any(labels[i]!=labels[j] and (3-i-j)!=low
                      for i,j in combinations(range(3),2)),'comparison pair')
    # Section 5.2. Case B or C forces B across the partition.
    pairs=[(i,j) for i,j in product('ABC',repeat=2)
           if (i=='A' or j=='B') and (j=='A' or i=='B')]
    check(pairs==[('A','A'),('B','B')],'remaining pairs')
    # 4.4: in coordinates (x1,x2), y_a=(alpha,gamma).
    # p_a-p_b=1/gamma, so (A_a-A_b)y_a=(alpha/gamma,0).
    alpha,gamma=sp.symbols('alpha gamma',nonzero=True)
    check(sp.Matrix([alpha,gamma])/gamma-sp.Matrix([0,1])
          ==sp.Matrix([alpha/gamma,0]),'special line')
    # 4.4: M_1 w'=t*x1, M_a w'=v, M_c w'=t*x2-v.
    t,r,s,u=sp.symbols('t r s u')
    v=sp.Matrix([r,s,u])
    check(sp.Matrix.hstack(t*e1,v,t*e2-v).det()==-t**2*u,'independence at w prime')
    # 5.4: for each group, the two kernels from the other group
    # are matched bijectively to its two intersection lines.
    # 0 denotes p (full on P), 1 denotes q. The intersection for p is Kx_d.
    matches=list(product([(0,1),(1,0)], repeat=2))
    admissible=[m for m in matches if all(m[d][1]!=0 for d in range(2))]
    check(admissible==[((0,1),(0,1))],'forced kernel locations')
    print('PASS: four support sizes, coefficient rows, special line and finite alternatives')

if __name__=='__main__':
    print('SymPy',sp.__version__)
    boundary()
    finite_checks()
