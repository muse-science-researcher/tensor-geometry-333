"""Run with Python 3, NumPy and SymPy, without -O. Integer operations only.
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

def S(ids):
    return tensor(T[np.array(ids)-1]).reshape(9,9,9)

base=[1,3,6,10,11,14,19,20,21,22,23]
pool=sorted(set(range(1,24))-set(base))
def kp(m):
 d=2*m+1
 z=list(combinations(range(d),m))
 w=list(combinations(range(d),m+1))
 ar=np.zeros((len(w),len(z),d),dtype=int)
 for i,I in enumerate(w):
    for j,a in enumerate(I):ar[i,z.index(I[:j]+I[j+1:]),a]=(-1)**j
 return ar
def stack(M,P,ar):
 y=(P@M.reshape(9,81)).reshape(len(P),9,9)
 b=len(ar)*9
 return np.einsum('ijd,dkl->ikjl',ar,y,optimize=True).reshape(b,b)
# Modular elimination. A pivot vanishes in every later row.
def rk2(m):
 a=m.copy()%p
 k=0
 for v in a:
    ix=np.flatnonzero(v)
    if len(ix):
        i=ix[0]
        v*=pow(int(v[i]),-1,p)
        v%=p
        jj=np.flatnonzero(a[k+1:,i])+k+1
        a[jj]=(a[jj]-a[jj,i,None]*v)%p
    k+=1
 return np.count_nonzero(a.any(1))

# Signed permutation matrices changing the three underlying bases.
def syms():
    F=np.einsum('nij,nkl,nop->nijklop',*T.transpose(1,0,2,3))
    code={f.tobytes():i+1 for i,f in enumerate(F)}
    for order in permutations(range(3)):
        for h in product(range(2),repeat=3):
            # permute tensor factors and transpose on odd permutations
            a=T[:,order]
            if (order[1]-order[0])%3==2:a=a.transpose(0,1,3,2)

            cs=[0,1,0]
            oldcs=[cs[(x+(order[1]-order[0])%3-1)%3] for x in order]
            perms=[]
            for i,c in enumerate(oldcs):
                other=[x for x in range(3) if x!=c][::1-2*h[i]]
                other.insert(cs[i],c);perms.append(other)
            b=[a[:,i][:,perms[i]][:,:,perms[(i+1)%3]] for i in range(3)]
            for h in product([1,-1],repeat=6):
                u=np.array(h).reshape(3,2).tolist()
                u=np.array([[1]+t for t in u])
                v=[b[i]*u[i,:,None]*u[(i+1)%3,None,:] for i in range(3)]
                G=np.einsum('nij,nkl,nop->nijklop',*v)
                if all(f.tobytes() in code for f in G):
                    d={i+1:code[f.tobytes()] for i,f in enumerate(G)}
                    assert set(map(d.get,base))==set(base)
                    yield d
def orbits(tt):
 ss=list(syms())
 left=set(combinations(pool,tt))
 while left:
    g=min(left)
    orb={tuple(sorted(map(d.get,g))) for d in ss}
    left-=orb
    yield g,len(orb)

from sympy.polys.matrices import DomainMatrix as DM
from sympy import ZZ, QQ
def dm(Y):
    return DM.from_list([[int(e) for e in row] for row in Y.tolist()],QQ).to_sparse()
def ns(Y):
    M=dm(Y).nullspace()
    from fractions import Fraction
    from math import gcd
    rows=[]
    for row in M.to_list():
        fr=[Fraction(x.numerator,x.denominator) for x in row]
        den=1
        for x in fr: den=den*x.denominator//gcd(den,x.denominator)
        rows.append([int(x*den) for x in fr])
    a=np.array(rows,dtype=object).reshape(-1,Y.shape[1])
    return a//np.gcd.reduce(abs(a),axis=1)[:,None]
def ra(Y):
    return dm(Y).rank()

ar=kp(2)
# Rows can be rescaled separately over Q. All large integers here use dtype=object.
def prim(Y):
    Y=Y[np.any(Y!=0,axis=1)]
    return Y//np.gcd.reduce(abs(Y),axis=1)[:,None]
supports=[[(7,), (8,), (3,6), (4,7), (5,8), (3,4,6,7)],[(5,), (7,), (1,7), (2,5), (3,5), (5,7), (0,3,5,7)]]
# The first nonzero obstruction row, or all listed rows zero.
def labels(X,P,i):
    N=ns(stack(X,P,ar).T)
    assert len(N)==9
    def small(s):
        sub=N.reshape(9,10,9)[:,:,sorted(set(range(9))-set(s))].reshape(9,-1)
        return prim(ns(sub.T)@N)
    ns0=np.empty((0,90),dtype=object)
    for s in supports[i]:
        for v in small(s):
            if ra(np.vstack([ns0,v]))>len(ns0):
                ns0=np.vstack([ns0,v]);break
        else:raise AssertionError()
    for v in N:
        if ra(np.vstack([ns0,v]))>len(ns0):ns0=np.vstack([ns0,v])
    W=(ns0.reshape(-1,10,9).transpose(0,2,1)@ar.reshape(10,50)).reshape(-1,9,10,5).transpose(0,2,1,3).reshape(9,10,45)
    def lift(Y):
        return prim((Y.reshape(-1,9,5)@P).reshape(-1,81))
    for n in range(len(supports[i])):
        R=W[:n].reshape(-1,45)
        if n:
            L=ns(R).T
        else:L=np.eye(45,dtype=object)
        Q=ns((W[n]@L).T)
        yield lift(np.vstack([R,(Q@W).reshape(-1,45)]))
    yield lift(W[:len(supports[i])])

# Largest subset with insufficient row rank mod q on complementary coordinates.
def cover(rows,h):
    q=1000003
    R=[(Y%q).astype(np.int64) for Y in rows]
    # Project to complementary coordinates for common nullspace given by h in RREF

    def ker(Y):
        a=Y.copy()%q
        piv=[]
        for j in range(a.shape[1]):
            n=len(piv)
            l=np.flatnonzero(a[n:,j])
            if not len(l):continue
            k=n+l[0]
            a[[n,k]]=a[[k,n]]
            b=a[n]*pow(int(a[n,j]),-1,q)%q
            a=(a-np.outer(a[:,j],b))%q
            a[n]=b
            piv.append(j)
        f=sorted(set(range(Y.shape[1]))-set(piv))
        b=np.eye(Y.shape[1],dtype=int)[f]
        b[:,piv]=-a[:len(piv),f].T
        return b%q
    coords=[np.flatnonzero(y)[0] for y in red(h)[0]]
    J=sorted(set(range(81))-set(coords))
    R=[A[:,J] for A in R]
    # Recursive intersection. Empty intersection means all linear constraints forced.
    def search(B,start):
        if not len(B):return -1

        if start>=len(R):return 0
        if len(B)<=12:

            Z=np.zeros((len(R)-start,max(map(len,R)),len(B)),dtype=np.int64)
            for j,A in enumerate(R[start:]):Z[j,:len(A)]=A@B.T%q
            ok=np.ones(len(Z),dtype=bool)

            for k in range(len(B)):
                row=np.argmax(Z[:,:,0]!=0,axis=1)
                v=Z[np.arange(len(Z)),row]
                ok&=v[:,0]!=0
                Z=(Z[:,:,1:]*v[:,None,0,None]-Z[:,:,0,None]*v[:,None,1:])%q
            pool=np.flatnonzero(~ok)+start
        else:pool=range(start,len(R))
        return max([0]+[1+search(C,j+1) for j in pool if len(C:=ker(R[j]@B.T%q)@B%q)])
    return search(np.eye(len(J),dtype=int),0)

# Certify over Q that rank-one points in the common kernel cannot span all slices.
def checkrows(X,rows):
    Q=np.vstack(rows)
    H=null((Q%p).astype(int))
    H=H-(H>p//2)*p
    assert not (Q@H.T).any()
    J=red((Q.reshape(-1,9,9).transpose(0,2,1).reshape(-1,9)%p).astype(int))[0]
    J=np.array(J,dtype=object)
    E=(J@H.reshape(-1,9,9)).reshape(len(H),-1)
    from sympy import Matrix
    E=np.array(Matrix(E.tolist()).rowspace(),dtype=object).reshape(-1,len(J),9)
    u,v=np.triu_indices(len(E),0)
    a,b=np.triu_indices(len(J),1)
    c,d=np.triu_indices(9,1)
    def minors(Y):
        return (Y[:,a[:,None],c]*Y[:,b[:,None],d]-Y[:,a[:,None],d]*Y[:,b[:,None],c]).reshape(len(Y),-1)
    M=(minors(E[u]+E[v])-minors(E[u])-minors(E[v]))
    D=ns(M.T)
    Z=np.zeros((len(D),len(E),len(E)),dtype=object)
    Z[:,u,v]=D
    Z+=Z.transpose(0,2,1).copy()
    B=Z.reshape(-1,len(E))@E.reshape(len(E),-1)
    L=(J@X.transpose(2,1,0)).reshape(9,-1)
    short=ra(np.vstack([B,L]))-ra(B)
    assert short>0
    return short,cover(rows,H)


def obstruction(X,P):
    N=ns(stack(X,P,ar).T)
    assert len(N)<=7
    W=(N.reshape(-1,10,9).transpose(0,2,1)@ar.reshape(10,50))
    W=W.reshape(-1,9,10,5).transpose(0,2,1,3)@P
    return W.reshape(-1,81)
def difficult(g,j,r):
    X=np.moveaxis(S(base+list(g)),j,0)
    hard=r==81
    count=34 if hard else 7
    projections=np.random.default_rng(327 if hard else 42).integers(-6,7,(count,5,9))
    total=0
    for i,Z in enumerate([X,X.transpose(0,2,1)]):
        rows=[list(labels(Z,P,i)) if hard else [obstruction(Z,P)] for P in projections]
        for t,group in enumerate(zip(*rows)):
            short,cap=checkrows(Z,group)
            print('  side',i,'label',t,'missing dimensions',short,'capacity',cap,flush=True)
            total+=cap
    print('  total',total,'of',count,flush=True)
    assert total<count

def main():
    assert __debug__ and np.dtype(int).itemsize==8
    assert all(1000003%i for i in range(2,1001))
    P=np.random.default_rng(2372).integers(0,p,size=(5,9))
    stats=Counter()
    special=[]
    seen=set()
    ss=list(syms())
    assert len(ss)==24
    for g,mul in orbits(5):
        orb={tuple(sorted(map(d.get,g))) for d in ss}
        assert not (seen&orb) and len(orb)==mul
        seen.update(orb)
        R=S(base+list(g))
        rs=[int(rk2(stack(np.moveaxis(R,j,0),P,ar))) for j in range(3)]
        r=max(rs)
        stats[r if r<=84 else 85]+=mul
        if r<=84:
            assert r in [81,83,84]
            special.append((g,int(np.argmax(rs)),r))
    assert seen==set(combinations(pool,5))
    print('Counts (85 means at least 85):',stats,flush=True)
    assert stats=={81:24,83:48,84:12,85:708}
    for g,j,r in sorted(special,key=lambda x:-x[2]):
        print('Witness',g,'direction',j,'initial rank',r,flush=True)
        difficult(g,j,r)
    print('PASS: 792 retained sets, residual rank >=15.')
if __name__=='__main__':main()
