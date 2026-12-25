"""Run with Python 3 and NumPy, without -O. Integer operations only.
Laderman indexing follows https://stackoverflow.com/questions/10827209
Each list contains A_ij, B_jk and C_ki (transpose of output weights).
"""
import numpy as np
from itertools import combinations, permutations,product
from collections import Counter
T=np.array([
    [[1, 1, 1, -1, -1, 0, 0, -1, -1], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0]], # 1
    [[1, 0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0]], # 2
    [[0, 0, 0, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 1, -1, -1, -1, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0]], # 3
    [[-1, 0, 0, 1, 1, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0]], # 4
    [[0, 0, 0, 1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0]], # 5
    [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 1]], # 6
    [[-1, 0, 0, 0, 0, 0, 1, 1, 0], [1, 0, -1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 1]], # 7
    [[-1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1]], # 8
    [[0, 0, 0, 0, 0, 0, 1, 1, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1]], # 9
    [[1, 1, 1, 0, -1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0]], # 10
    [[0, 0, 0, 0, 0, 0, 0, 1, 0], [-1, 0, 1, 1, -1, -1, -1, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]], # 11
    [[0, 0, -1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0, 1, -1, 0], [0, 0, 1, 1, 0, 1, 0, 0, 0]], # 12
    [[0, 0, 1, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, -1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]], # 13
    [[0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 0, 1, 1, 1, 0]], # 14
    [[0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, -1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0]], # 15
    [[0, 0, -1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, -1], [0, 1, 0, 0, 0, 0, 1, 1, 0]], # 16
    [[0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 1, 0]], # 17
    [[0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0]], # 18
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0]], # 19
    [[0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]], # 20
    [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0]], # 21
    [[0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]], # 22
    [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], # 23
]).reshape(23,3,3,3)
I=np.eye(3,dtype=int)
def tensor(T):return np.einsum('aij,akl,amn->ijklmn',*T.transpose(1,0,2,3))
assert np.array_equal(tensor(T),np.einsum('jk,lm,ni->ijklmn',I,I,I))
from fractions import Fraction
def rank_exact(a):
    piv={}
    for row in a:
        v=[Fraction(int(y)) for y in row]
        for k,b in sorted(piv.items()):
            if v[k]:
                v=[x-v[k]*y for x,y in zip(v,b)]
        if any(v):
            k=next(i for i,x in enumerate(v) if x)
            piv[k]=[x/v[k] for x in v]
    return len(piv)
def check(ts):
    A,B,C=ts.transpose(1,0,2,3)
    d=sum(map(rank_exact,C))-27
    H=np.block([[ (C[t] if s==t else 0*C[t])-C[t]@A[s]@B[t]@C[s]
                  for s in range(len(ts))] for t in range(len(ts))])
    assert rank_exact(H)==d
    assert sum(np.trace(a@b@c) for a,b,c in ts)==27
    return d
V=np.vstack((-I.sum(axis=0),I))
F=np.vstack((np.zeros(3,dtype=int),I))
D=np.array([[np.outer(V[i],F[j]-F[i]) for i,j in zip(g,g[1:]+g[:1])] for g in permutations(range(4),3)])
simplex=np.concatenate([D,np.array([[I,I,I]])])
# Split one rank-one term in a way that leaves its tensor unchanged.
expanded=np.concatenate([simplex[:-1],simplex[-2:-1],simplex[-1:]])
expanded[-3,0]*=2
expanded[-2,0]*=-1
# The usual matrix-unit decomposition
naive=np.array([[np.outer(I[i],I[j]),np.outer(I[j],I[k]),np.outer(I[k],I[i])] for i,j,k in product(range(3),repeat=3)])
for name,t,expected in [('matrix units',naive,0),('simplex',simplex,0),('split simplex',expanded,1),('Laderman',T,4)]:
    assert np.array_equal(tensor(t),tensor(T))
    values=[check(np.roll(t,j,axis=1)) for j in range(3)]
    assert values==[expected]*3
    print(name,len(t),values)
