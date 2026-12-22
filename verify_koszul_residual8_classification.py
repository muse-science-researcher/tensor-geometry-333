"""Characteristic-zero Koszul threshold certificate. Run with Python 3, NumPy and SymPy, assertions enabled.
Columns are T, Y, multiplicity, three mod-1009 witness ranks, threshold verdict.
The symbolic phase proves upper bounds only through the threshold 80.
"""
if not __debug__: raise RuntimeError("Enable assertions")
import numpy as np,itertools as it, collections
C=it.combinations
pairs=list(C(range(6),2));tri=list(C(range(6),3))
W=np.zeros((6,20,15),int)
for i,j in it.product(range(6),range(15)):
 t=pairs[j]
 if i not in t:W[i,tri.index(tuple(sorted(t+(i,)))),j]=(-1)**sum(a<i for a in t)
def rank(M):
 M=M.copy()
 r=0
 for v in M.T:
  idx=np.nonzero(v[r:])[0]
  if len(idx):
   i=idx[0]+r
   M[[i,r]]=M[[r,i]]
   M[r]=M[r]*pow(int(v[r]),-1,1009)%1009
   M[r+1:]=(M[r+1:]-v[r+1:,None]*M[r])%1009
   r+=1
 return r
def mats(t,y,A):
 T=[(j,k) for j,k in it.product(range(3),repeat=2) if j*3+k not in t]
 Y=[(k,i) for k,i in it.product(range(3),repeat=2) if k*3+i not in y]
 X=np.zeros((6,6,6),int)
 for b,(j,k) in enumerate(T):
  for c,(l,i) in enumerate(Y):
   if k==l:X[:,b,c]=A[i*3+j]
 return [np.einsum('abc,aij->cibj',Z,W).reshape(120,90) for Z in (X,X.transpose(1,2,0),X.transpose(2,0,1))]
def perm(t,p,q):return tuple(sorted(3*p[i//3]+q[i%3] for i in t))
P=list(it.permutations(range(3)))
L=list(C(range(9),3))
U={(t,q):min(perm(t,p,q) for p in P) for t in L for q in P}
V={(t,p):min(perm(t,p,q) for q in P) for t in L for p in P}
reps=collections.Counter(min((U[t,q],V[y,q]) for q in P) for t in L for y in L)
A=np.vstack([np.eye(6,dtype=int),np.array([[2,5,7,11,13,17],[3,1,4,1,5,9],[8,2,8,4,5,9]])])
from sympy.polys.rings import ring
from sympy import ZZ
R,*x=ring('x:18',ZZ)
# Fraction-free row elimination in the fraction field of ZZ[x0,...,x17].
# Each pivot is nonzero. Empty pivot tails require only dropping the pivot column.
def upper(M):
 rows=[{int(j):R(int(v[j])) for j in np.flatnonzero(v)} for v in M[0]]
 for u,X in zip(x,M[1:]):
  for i,j in zip(*X.nonzero()):
   rows[i][int(j)]=rows[i].get(int(j),R.zero)+u*int(X[i,j])
 r=0
 while True:
  rows=[v for v in rows if v]
  if not rows:return r
  counts=collections.Counter(j for v in rows for j in v)
  _,i,j=min(((0 if p.is_ground else len(p), (len(v)-1)*(counts[k]-1)),i,k) for i,v in enumerate(rows) for k,p in v.items())
  v=rows.pop(i);p=v.pop(j);r+=1
  for h,w in enumerate(rows):
   if j not in w:continue
   q=w.pop(j)
   if not v:continue
   if p==q:a=b=R.one
   elif p==-q:a,b=R.one,-R.one
   else:a,b=p,q
   new={k:a*t for k,t in w.items()}
   for k,t in v.items():
    y=new.get(k,R.zero)-b*t
    if y:new[k]=y
    else:new.pop(k,None)
   rows[h]=new
def blocks(t,y,l):
 T=[i%3 for i in range(9) if i not in t];Y=[i//3 for i in range(9) if i not in y]
 if l==0:return [[15*i+j for i in range(6) if T[i]==k for j in range(15)] for k in range(3)]
 D=collections.defaultdict(list)
 for i,p in it.product(range(6),range(15)):
  g=[T[j] for j in pairs[p]]+[Y[i]] if l==1 else [Y[j] for j in pairs[p]]
  D[tuple(sorted(g))].append(15*i+p)
 return list(D.values())
B=np.vstack([np.eye(6,dtype=int),np.zeros((3,6),int)])
def verify(t,y,r):
 M=np.array([mats(t,y,B)]+[mats(t,y,np.vstack([np.zeros((6,6),int),u.reshape(3,6)])) for u in np.eye(18,dtype=int)])
 for l,N in enumerate(mats(t,y,A)):
  groups=blocks(t,y,l)
  used=set();total=0;todo=[]
  for cols in groups:
   I=np.flatnonzero(M[:,l,:,:][:,:,cols].any(axis=(0,2)))
   assert not used.intersection(I)
   used.update(I)
   low=rank(N[I][:,cols])
   high=min(len(I),len(cols))
   if low<high:todo.append((low,high,I,cols))
   total+=high
  for low,high,I,cols in sorted(todo,key=lambda e:len(e[3])):
   if total<=80:break
   Z=M[:,l][:,I][:,:,cols]
   exact=upper(Z)
   assert low==exact
   total-=high-exact
  assert total<=80
assert len(reps)==76 and sum(reps.values())==7056
good=[]
accepted=set()
for (t,y),n in sorted(reps.items()):
 r=list(map(rank,mats(t,y,A)))
 print(''.join(map(str,t)),''.join(map(str,y)),n,*r,'LE8' if max(r)<=80 else 'GE9_generic',flush=True)
 if max(r)<=80:verify(t,y,r);good.append(n);accepted.add((t,y))
assert len(good)==57 and sum(good)==4983

# Reversal (dual degree p=3) and the six flag positions.
def canonical(t,y):
 return min((U[t,q],V[y,q]) for q in P)
def transpose(t):
 return tuple(sorted(i//3+3*(i%3) for i in t))
for t,y in reps:
 assert ((t,y) in accepted)==(canonical(transpose(y),transpose(t)) in accepted)
for p in P:
 t=(1,2,5)
 key=canonical(t,perm(t,p,(0,1,2)))
 assert (key in accepted)==(p!=(2,1,0))
 print(p,key)
print('PASS')
