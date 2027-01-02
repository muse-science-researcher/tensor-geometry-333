import itertools
def matvec(S,v,q): return tuple(sum(S[i][j]*v[j] for j in range(2))%q for i in range(2))
def transpose(S): return [[S[j][i] for j in range(2)] for i in range(2)]
def dot(a,b,q): return sum(x*y for x,y in zip(a,b))%q
def det(v,w,q): return (v[0]*w[1]-v[1]*w[0])%q
# example counts
for q in [5,7,11,13]:
    S1=[[1,0],[0,1]]; S2=[[0,q-1],[1,1]]
    sols=[(v,w) for v in itertools.product(range(q),repeat=2) for w in itertools.product(range(q),repeat=2)
          if det(v,w,q)!=0 and dot(v,matvec(S1,w,q),q)==0 and dot(v,matvec(S2,w,q),q)==0]
    print('example q',q,'det!=0 sols',len(sols))
    if q==7:
        v=(3,1)
        A=[matvec(transpose(S),v,q) for S in (S1,S2)]
        print(' v=(3,1) A rows',A,'Q',det(A[0],A[1],q),'d',[dot(v,matvec(S,v,q),q) for S in (S1,S2)])
# m=2 equivalence all pairs F3, sampled? all pairs F3: 81^2=6561 fine; F5 sampled deterministic
import random
for q,pairs in [(3,None),(5,2000)]:
    mats=[[[a,b],[c,d]] for a in range(q) for b in range(q) for c in range(q) for d in range(q)]
    if pairs: random.seed(372); pairs_list=[(random.choice(mats),random.choice(mats)) for _ in range(pairs)]
    else: pairs_list=[(a,b) for a in mats for b in mats]
    bad=0
    for S1,S2 in pairs_list:
        brute=any(det(v,w,q)!=0 and dot(v,matvec(S1,w,q),q)==0 and dot(v,matvec(S2,w,q),q)==0
                  for v in itertools.product(range(q),repeat=2) for w in itertools.product(range(q),repeat=2))
        crit=False
        for v in itertools.product(range(q),repeat=2):
            if v==(0,0): continue
            A=[matvec(transpose(S),v,q) for S in (S1,S2)]
            Q=det(A[0],A[1],q); d=[dot(v,matvec(S,v,q),q) for S in (S1,S2)]
            rank0=all(x==(0,0) for x in A)
            if Q==0 and (rank0 or any(d)): crit=True
        if brute!=crit: bad+=1
    print('m2 equivalence q',q,'pairs',len(pairs_list),'bad',bad)
# nonhomogeneous all S F5,F7 c=1
for q in [5,7]:
    bad=[]
    for a,b,c_,d_ in itertools.product(range(q),repeat=4):
        S=[[a,b],[c_,d_]]
        sols=[(v,w) for v in itertools.product(range(q),repeat=2) for w in itertools.product(range(q),repeat=2) if dot(v,matvec(S,w,q),q)==1]
        dets=set(det(v,w,q) for v,w in sols)
        antisym=(a==0 and d_==0 and (b+c_)%q==0)
        sym_nonzero=not (a==0 and d_==0 and (b+c_)%q==0)  # char!=2 symmetric part zero iff antisym
        if S==[[0,0],[0,0]]:
            ok=(len(sols)==0)
        elif antisym:
            ok=(len(dets)==1 and 0 not in dets)
        else:
            ok=(0 in dets and len(dets)>1)
        if not ok: bad.append((S,dets))
    print('nonhom q',q,'bad',len(bad))
# specialization example: S1=t E12, S2=E21 over F5, t=0 vs t!=0
for t in [0,1,2]:
    q=5; S1=[[0,t],[0,0]]; S2=[[0,0],[1,0]]
    n=sum(1 for v in itertools.product(range(q),repeat=2) for w in itertools.product(range(q),repeat=2)
          if det(v,w,q)!=0 and dot(v,matvec(S1,w,q),q)==0 and dot(v,matvec(S2,w,q),q)==0)
    print('specialization t',t,'det!=0 sols',n)
