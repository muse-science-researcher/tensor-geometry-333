#!/usr/bin/env python3
"""Exact local check in Q[q]/(q^2+q+1) and finite checks for 8336_332.md.
Run with Python 3; no packages required. No floating point arithmetic.
"""
from itertools import combinations, product, permutations

# a+bq represented by an integer pair. Matrix entries never need division.
zero, one, q = (0,0), (1,0), (0,1)
def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])
def neg(x):
    return (-x[0],-x[1])
def times(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d, a*d+b*c-b*d)
def total(seq):
    r=zero
    for t in seq: r=plus(r,t)
    return r
def identity(n):
    return [[one if i==j else zero for j in range(n)] for i in range(n)]
def scale(x,A):
    return [[times(x,t) for t in row] for row in A]
def mul(A,*more):
    for B in more:
        assert len(A[0])==len(B)
        A=[[total(times(x,y) for x,y in zip(r,c)) for c in zip(*B)] for r in A]
    return A
def sub(A,B):
    assert (len(A),len(A[0]))==(len(B),len(B[0]))
    return [[plus(x,neg(y)) for x,y in zip(r,s)] for r,s in zip(A,B)]
def det(A):
    n=len(A)
    assert n==len(A[0])
    result=zero
    for p in permutations(range(n)):
        x=one
        for i,j in enumerate(p):
            x=times(x,A[i][j])
            if sum(k>j for k in p[:i])%2: x=neg(x)
        result=plus(result,x)
    return result

def boundary():
    qi=times(q,q)
    assert times(q,qi)==one and q!=one
    I=identity(3)
    P=[I[2],I[0],I[1]]
    D=[[one,zero,zero],[zero,q,zero],[zero,zero,qi]]
    Di=mul(D,D)
    assert mul(D,P)==scale(q,mul(P,D))
    T=mul(P,Di)
    Ti=mul(D,P,P)
    assert mul(T,Ti)==I
    A=[T,D,P,I]
    U=[mul(Di,P),D,P,I]
    B=[I,P,D,T]
    V=[I,P,D,scale(q,T)]
    for M in A+B+U+V: assert det(M)!=zero
    for i,j in product(range(4),repeat=2):
        diff=sub(mul(A[i],B[j]),mul(V[j],U[i]))
        if i==j:
            assert det(diff)!=zero
        else:
            assert diff==scale(zero,I)
    print('PASS: 4 full blocks, 12 off-diagonal zeros, 4 invertible differences')
    J=[row[:2] for row in I]
    R=mul(I[:2],Ti)
    Vs=scale(q,mul(R,T))
    for i in range(3):
        assert mul(I,B[i],J)==mul(V[i],J)
        assert mul(R,A[i],T)==mul(Vs,U[i])
    delta=sub(mul(R,I,T,J),mul(Vs,J))
    assert delta==scale(plus(one,neg(q)),identity(2)) and det(delta)!=zero
    print('PASS: exact local boundary with 3 full blocks and (3,3,2)')

def matchings():
    # Set checks only. The linear algebra behind each implication is in the text.
    S={frozenset([0,1]),frozenset([2,3])}
    m=[]
    for j in [1,2,3]:
        a=frozenset([0,j])
        b=frozenset(range(4))-a
        m.append({a,b})
    assert len(m)==3 and sum(T==S for T in m)==1
    for T in m:
        if T!=S: assert all(len(a&b)==1 for a in S for b in T)
    # At least one equal-image pair, and one such pair forces the other.
    choices=[(a,b) for a,b in product([False,True],repeat=2)
             if (a or b) and (not a or b) and (not b or a)]
    assert choices==[(True,True)]
    # In the crossed case, the off-diagonal rank-one incidences forced
    # for each column are the other entries of its row and its column.
    grid=list(product(range(2),repeat=2))
    forced={t:{s for s in grid if s!=t and (s[0]==t[0] or s[1]==t[1])}
            for t in grid}
    for r,d in grid:
        pair=forced[r,d]
        assert pair==forced[1-r,1-d] and len(pair)==2
        assert {s[1] for s in pair}=={0,1}
    print('PASS: 3 matchings, crossed image alternatives and kernel incidences')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    boundary()
    matchings()
