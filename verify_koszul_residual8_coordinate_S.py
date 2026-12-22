"""Coordinate-S census for the 19 GE9_generic types of claim-064.
For each GE9 representative (T,Y) and each coordinate S (killed set s, |s|=3,
84 choices), compute p=2 Koszul ranks in 3 directions mod 1009, plus the
p=3 dual via reversal (S,T,Y)->(S^t,Y^t,T^t). Bound<=8 iff all ranks<=80.
Mod-1009 rank <= char-0 rank, so rank>=81 mod 1009 certifies >=81 in char 0;
rank<=80 mod 1009 is only a candidate and needs exact rational confirmation.
"""
import numpy as np, itertools as it, collections, csv, json, sys
C=it.combinations
pairs=list(C(range(6),2)); tri=list(C(range(6),3))
W=np.zeros((6,20,15),int)
for i,j in it.product(range(6),range(15)):
    t=pairs[j]
    if i not in t: W[i,tri.index(tuple(sorted(t+(i,)))),j]=(-1)**sum(a<i for a in t)
def rank(M):
    M=M.copy(); r=0
    for v in M.T:
        idx=np.nonzero(v[r:])[0]
        if len(idx):
            i=idx[0]+r; M[[i,r]]=M[[r,i]]
            M[r]=M[r]*pow(int(v[r]),-1,1009)%1009
            M[r+1:]=(M[r+1:]-v[r+1:,None]*M[r])%1009; r+=1
    return r
def mats(t,y,A):
    T=[(j,k) for j,k in it.product(range(3),repeat=2) if j*3+k not in t]
    Y=[(k,i) for k,i in it.product(range(3),repeat=2) if k*3+i not in y]
    X=np.zeros((6,6,6),int)
    for b,(j,k) in enumerate(T):
        for c,(l,i) in enumerate(Y):
            if k==l: X[:,b,c]=A[i*3+j]
    return [np.einsum('abc,aij->cibj',Z,W).reshape(120,90)
            for Z in (X,X.transpose(1,2,0),X.transpose(2,0,1))]
def coordA(s):
    A=np.zeros((9,6),int); col=0
    for pos in range(9):
        if pos not in s: A[pos,col]=1; col+=1
    return A
def transpose(t): return tuple(sorted(i//3+3*(i%3) for i in t))
rows=list(csv.DictReader(open(sys.argv[1] if len(sys.argv)>1 else 'residual8_classification.csv')))
ge9=[(tuple(int(c) for c in r['T'][1:]),tuple(int(c) for c in r['Y'][1:])) for r in rows if r['Koszul']=='GE9_generic']
print('GE9 types',len(ge9),flush=True)
out=[]
for t,y in ge9:
    best=999; best_s=None; drops=[]
    for s in C(range(9),3):
        A=coordA(s)
        r=[rank(M) for M in mats(t,y,A)]
        # p=3 dual: reversal (S^t, Y^t, T^t); coordinate killed set transposes
        rdual=[rank(M) for M in mats(transpose(y),transpose(t),coordA(transpose(s)))]
        m=max(r+rdual)
        if m<best: best,best_s=m,s
        if m<=80: drops.append((s,r,rdual))
    print(''.join(map(str,t)),''.join(map(str,y)),'min_over_coordS_maxrank',best,'at',''.join(map(str,best_s)),'drops',len(drops),flush=True)
    out.append(dict(T=''.join(map(str,t)),Y=''.join(map(str,y)),min_maxrank=best,
                    argmin=''.join(map(str,best_s)),
                    drops=[dict(s=''.join(map(str,s)),r=r,rdual=rd) for s,r,rd in drops]))
assert sum(len(o['drops']) for o in out)==1588
nondrops=sorted((o['T'],o['Y'],s) for o in out for s in
  (''.join(map(str,c)) for c in C(range(9),3)) if s not in {d['s'] for d in o['drops']})
assert nondrops==[('012','048','036'),('036','012','048'),('036','012','057'),
 ('036','012','138'),('036','012','156'),('036','012','237'),('036','012','246'),
 ('048','036','012')], nondrops
assert all(o['drops'] for o in out)  # every GE9 type has coordinate S dropping to <=8
print('non-dropping (T,Y,s):',nondrops)
print('TOTAL drops',sum(len(o['drops']) for o in out),'of',len(ge9)*84)
print('DONE')
