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
p=1009
def red(m):
 a=m.copy()%p
 piv=[]
 for j in range(a.shape[1]):
  n=len(piv)
  l=np.flatnonzero(a[n:,j])
  if not len(l):continue
  k=n+l[0]
  a[[n,k]]=a[[k,n]]
  b=a[n]*pow(int(a[n,j]),-1,p)%p
  a=(a-np.outer(a[:,j],b))%p
  a[n]=b
  piv.append(j)
 return a[:len(piv)],piv
def null(m):
 a,piv=red(m)
 f=sorted(set(range(m.shape[1]))-set(piv))
 b=np.eye(m.shape[1],dtype=int)[f]
 b[:,piv]=-a[:,f].T
 return b%p
from fractions import Fraction
def rational_rank(x):
    basis={}
    for row in x:
        v=[Fraction(int(a)) for a in row]
        for i,u in sorted(basis.items()):
            v=[a-v[i]*b for a,b in zip(v,u)]
        if any(v):
            i=next(h for h,a in enumerate(v) if a)
            basis[i]=[a/v[i] for a in v]
    return len(basis)
def rk(x):return len(red(x)[1])
def S(ids):
    return tensor(T[np.array(ids)-1]).reshape(9,9,9)
def K(x,P):
    a,b,c=(P@x.reshape(9,81)).reshape(3,9,9)%p
    z=0*a
    return np.block([[z,-c,b],[c,z,-a],[-b,a,z]])
def projections(seed):
    h=seed
    for _ in range(24):
        data=[]
        for i in range(27):
            h=(1664525*h+1013904223)%(2**32)
            data.append(h%p)
        yield np.array(data,dtype=np.int64).reshape(3,9)

def check(name,g,seed):
    ids=[1,3,6,10,11,14,19,20,21,22,23]+list(g)
    x=S(ids)
    t={i:T[i-1].reshape(3,9) for i in ids}
    U=[];active=[]
    for k in range(3):
        inside=np.any([t[i][k]!=0 for i in g],axis=0)
        assert inside.sum()==3
        U.append(~inside)
        active.append({i for i in ids if np.any(t[i][k,~inside])})
        assert len(active[-1])==8
    common=set.intersection(*active)
    assert len(common)==5
    for j in range(3):
        Y=np.moveaxis(x,j,0)
        eq=[[],[]]
        for P in projections(seed):
            M=K(Y,P)
            if rk(M)!=25:continue
            for rows,Q in zip(eq,(M.T,M)):
                for n in null(Q).reshape(2,3,9):
                    for h in range(3):
                        rows.append((np.outer(P[h-2],n[h-1])-np.outer(P[h-1],n[h-2])).ravel())
        for rows,k in zip(eq,[k for k in range(3) if k!=j]):
            R=np.array(rows)%p
            assert rk(R)==46
            assert not np.any(R.reshape(-1,9,9)[:,:,~U[k]])
            for i in ids:
                assert not np.any(R@np.outer(t[i][j],t[i][k]).ravel()%p)
            assert rk(np.array([t[i][j] for i in sorted(active[k])]))==8
            for a,b in combinations(sorted(active[k]),2):
                assert rk(np.array([t[i][k,U[k]] for i in (a,b)]))==2
    rem=set(ids)-common
    two=[i for i in rem if sum(i in J for J in active)==2]
    core=sorted(rem-set(two))
    assert len(two)==3 and len(core)==6
    for i in two:
        for k in range(3):
            if i in active[k]:
                others=np.array([t[h][k] for h in sorted(rem-{i})])
                assert rational_rank(np.vstack([others,t[i][k]]))==rational_rank(others)+1
    q=np.arange(1,28).reshape(3,9)**3%p
    r=rk(K(S(core),q))
    assert r>=11
    print(name,'forced',sorted(common),'peel',sorted(two),'core',core,'K',r)
groups=[(2,4,5),(7,8,9),(12,13,15),(16,17,18)]
for name,g in zip('ABCD',groups):check(name,g,8336)

# Check the remaining 216 cases. Smaller variable sets inherit the bound.
base=[1,3,6,10,11,14,19,20,21,22,23]
q=np.arange(1,28).reshape(3,9)**3%p
left=[]
for g in combinations(sorted(set(range(1,24))-set(base)),3):
    R=S(base+list(g))
    if not any(rk(K(np.moveaxis(R,j,0),q))==27 for j in range(3)):
        left.append(g)
assert left==groups
print('Full-rank K: 216; forced-term argument: 4; all 220 covered.')
