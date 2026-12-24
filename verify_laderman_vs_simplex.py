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
def norm(x):
    return tuple(x*np.sign(next(t for t in x if t)))
def im(x):return norm(next(t for t in x.T if any(t)))
ids=[i for i,t in enumerate(T) if all(not np.any(np.cross(x[:,[0,1,2]].T,x[:,[1,2,0]].T)) for x in t)]
def pair(t):
 return [(im(x),im(t[j-1].T)) for j,x in enumerate(t)]
def rel(x,y):
 return tuple((a==b,c==d,bool(np.dot(a,d)),bool(np.dot(b,c))) for (a,c),(b,d) in zip(x,y))
V=np.vstack((-I.sum(axis=0),I))
F=np.vstack((np.zeros(3,dtype=int),I))
trip=list(permutations(range(4),3))
def atom(g):
 return np.array([np.outer(V[i],F[j]-F[i]) for i,j in zip(g,g[1:]+g[:1])])
D=np.array([atom(g) for g in trip])
assert np.array_equal(tensor(D)+np.einsum('ij,kl,mn->ijklmn',I,I,I),tensor(T))
def det(x):return int(np.dot(x[0],np.cross(x[1],x[2])))
def rank(x):return 3 if det(x) else (1 if not np.any(np.cross(x,x[[1,2,0]])) else 2)
def profile(t):return tuple(map(rank,t))
assert Counter(map(profile,T))=={(1,1,1):13,(2,2,2):4,(3,1,1):2,(1,3,1):2,(1,1,3):2}
assert all(np.trace(a@b@c)==1 for a,b,c in D)
print('Laderman rank 111:',[i+1 for i in ids])
for j in range(3):
 print('Standard frame',j+1,[i+1 for i,t in enumerate(T) if sum(not any(np.cross(t[j]@v,v)) for v in V)>=3])
groups=[[2,4,5,1,3,6,19],[8,7,9,10,11,6,19],[13,12,15,1,11,14,19],[17,16,18,10,3,14,19]]
parts={i:[] for i in range(1,24)}
for g in groups:
 m=[np.diag(np.any(x,axis=1).astype(int)) for x in T[g[1]-1]]
 Z=np.array([[m[j]@x@m[(j+1)%3] for j,x in enumerate(T[s-1])] for s in g])
 target=np.einsum('jk,lm,ni->ijklmn',m[1],m[2],m[0])
 assert np.array_equal(target,tensor(Z))
 assert Counter(map(profile,Z))=={(1,1,1):6,(2,2,2):1}
 for s,z in zip(g,Z):parts[s].append(tensor(z[None]))
E=lambda i,j,k:np.einsum('ij,kl,mn->ijklmn',np.outer(I[i-1],I[j-1]),np.outer(I[j-1],I[k-1]),np.outer(I[k-1],I[i-1]))
edges={1:122,3:221,6:111,10:123,11:321,14:131}
corners={20:232,21:213,22:312,23:333}
for i,z in parts.items():
 t=tensor(T[i-1:i])
 if i in edges: assert len(z)==2 and np.array_equal(sum(z)-t,E(*map(int,str(edges[i]))))
 elif i in corners:assert not z and np.array_equal(t,E(*map(int,str(corners[i]))))
 elif i==19:assert len(z)==4 and all(np.array_equal(y,E(1,2,1)) for y in z)
 else:assert len(z)==1 and np.array_equal(z[0],t)
print('4 local decompositions and 6 edge fusions verified')
# Simultaneous matches. S4 is transitive on ordered distinct triples.
from collections import defaultdict
G=defaultdict(set)
Lad={i:pair(T[i]) for i in ids}
simp=list(map(pair,D))
S={(a,b):rel(x,y) for a,x in enumerate(simp) for b,y in enumerate(simp) if a!=b}
for i,j in combinations(ids,2):
 for (a,b),w in S.items():
    if rel(Lad[i],Lad[j])==w:
        G[i,a].add((j,b))
        G[j,b].add((i,a))
def walk(c,p):
 yield c
 for x in sorted(p):yield from walk(c+[x],{y for y in p & G[x] if y>x})
L=[c for i in ids for c in walk([(i,0)],{y for y in G[i,0] if y>(i,0)})]
print('Compatible subsets after normalization',Counter(map(len,L)))
assert Counter(map(len,L))=={1:13,2:12,3:4}
for c in L:
 if len(c)==3:
    print('Rejected:',[(i+1,trip[a]) for i,a in c])
    assert det([Lad[i][0][0] for i,a in c])==0
    assert det([simp[a][0][0] for i,a in c])!=0
R=np.array([[[-1,0,0],[0,1,0],[-1,0,1]],[[1,0,0],[-1,1,0],[0,-1,1]],[[0,1,0],[-1,1,0],[0,0,1]]])
def inverse(x):
 assert abs(det(x))==1
 return np.cross(x[[1,2,0]],x[[2,0,1]]).T*det(x)
for idx,g in [(2,(0,1,2)),(5,(2,0,1))]:
 z=np.array([R[j]@x@inverse(R[(j+1)%3]) for j,x in enumerate(atom(g))])
 assert np.array_equal(tensor(z[None]),tensor(T[idx-1:idx]))
print('Exact overlap under cyclic changes of bases: 2')
