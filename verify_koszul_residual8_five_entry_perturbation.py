"""Five-entry perturbation census at the deepest coordinate point (claim-072).

For the 7 GE9_generic types that did not restore bound 9 under four-entry
perturbations (claim-071), at each type's argmin dropping coordinate killed
set s (claim-065): all C(18,5)=8568 chart-entry quintuples, value patterns
(1,1,1,1,1) and (1,-1,2,-2,3) in entry order, 17136 configurations per
type, 119952 total. Ranks by batched float SVD with singular-value gap
check; restoring and borderline (max>=79) configurations rechecked mod 1009.
Runs types in a 3-process pool (set OMP_NUM_THREADS=1 etc.).

Result (claim-072): five entries restore rank>=81 for 5 of the 7 types --
(048,048) 588/17136 (max 83), (015,015) and (037,037) 16/17136 each
(max 81), (015,018) and (037,046) 8/17136 each (max 81); patterns split
evenly in every case (total 636/119952). The remaining 2 types (037,048)
and (048,015) restore 0/17136 with census max rank 80, so at the argmin
point they need at least six chart entries moved, at the tested value
patterns. Patterns tested are only the two above, not every value
quintuple. Runtime ~17 minutes under shared-CPU load.
"""
import itertools as it, numpy as np, collections
exec(open('verify_koszul_residual8_coordinate_S.py').read().split("rows=")[0])
def rowT(A):
    B=np.zeros((9,6),int)
    for p in range(9): B[p%3*3+p//3]=A[p]
    return B
def ranks6_mod(t,y,A):
    return [rank(M) for M in mats(t,y,A)]+[rank(M) for M in mats(transpose(y),transpose(t),rowT(A))]
def maxranks(basis,As):
    out=[];gap=1e9
    for i in range(0,len(As),256):
        chunk=As[i:i+256]
        Ms=np.stack([np.einsum('pc,pckij->kij',A.astype(float),basis) for A in chunk]).reshape(-1,120,90)
        sv=np.linalg.svd(Ms,compute_uv=False); ranks=(sv>1e-6).sum(axis=1)
        for k,r in enumerate(ranks):
            if r>0: gap=min(gap,sv[k,r-1])
            if r<90: assert sv[k,r]<1e-8
        out.extend(ranks.reshape(len(chunk),6).max(axis=1).tolist())
    return out,gap
# remaining 7 from claim-071: (T,Y,argmin s,base)
types=[('015','015','258',60),('015','018','278',51),('037','037','678',60),('037','046','568',51),('037','048','015',60),('048','015','037',60),('048','048','048',60)]
def work(spec):
    ts,ys,ss,base=spec; t=tuple(map(int,ts));y=tuple(map(int,ys));s=tuple(map(int,ss))
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int);A[p,c]=1;basis[p,c,:3]=mats(t,y,A);basis[p,c,3:]=mats(transpose(y),transpose(t),rowT(A))
    entries=[(r,c) for r in range(3) for c in range(6)];configs=[];meta=[]
    for es in it.combinations(entries,5):
        for vals in ((1,1,1,1,1),(1,-1,2,-2,3)):
            A=coordA(s)
            for e,v in zip(es,vals): A[s[e[0]],e[1]]=v
            configs.append(A);meta.append((es,vals))
    mr,gap=maxranks(basis,configs); ncheck=0
    for (es,vals),m in zip(meta,mr):
        if m>=79:
            A=coordA(s)
            for e,v in zip(es,vals): A[s[e[0]],e[1]]=v
            mm=max(ranks6_mod(t,y,A));ncheck+=1;assert (mm>=81)==(m>=81),(spec,es,vals,m,mm)
    restore=sum(m>=81 for m in mr); bypat=collections.Counter(v for (_,v),m in zip(meta,mr) if m>=81)
    return (ts,ys,ss,base,restore,len(configs),max(mr),dict(bypat),ncheck,round(float(gap),4))
if __name__=='__main__':
    from multiprocessing import Pool
    expected={('015','015'):(16,81),('015','018'):(8,81),('037','037'):(16,81),('037','046'):(8,81),('037','048'):(0,80),('048','015'):(0,80),('048','048'):(588,83)}
    total=0
    with Pool(3) as pool:
        for r in pool.imap_unordered(work,types):
            print(r,flush=True); assert (r[4],r[6])==expected[(r[0],r[1])],r; total+=r[4]
    assert total==636,total
    print('TOTAL restore 636/119952; 2 types restore 0')
    print('DONE')
