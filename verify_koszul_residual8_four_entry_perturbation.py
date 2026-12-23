"""Four-entry perturbation census at the deepest coordinate point (claim-071).

For the 12 GE9_generic types that did not restore bound 9 under three-entry
perturbations (claim-068), at each type's argmin dropping coordinate killed
set s (claim-065): all C(18,4)=3060 chart-entry quadruples, value patterns
(1,1,1,1) and (1,-1,2,-2) in entry order, 6120 configurations per type,
73440 total. Ranks by batched float SVD with singular-value gap check;
restoring and borderline (max>=79) configurations rechecked mod 1009.
Runs types in a 3-process pool (set OMP_NUM_THREADS=1 etc.).

Result (claim-071): four entries restore rank>=81 for 5 more types --
(015,048) and (048,037) 84/6120 each (max 83), (015,046) 8/6120 (max 81),
(013,048) and (048,013) 2/6120 each (max 81); patterns split evenly.
The remaining 7 types restore 0/6120 with census max rank <=80, so at the
argmin point they need at least five chart entries moved, at the tested
value patterns. Patterns tested are only the two above, not every value
quadruple. Runtime ~10 minutes under shared-CPU load.
"""
import itertools as it, numpy as np, csv, collections, os, sys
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
# remaining 12 from claim-068: (T,Y,argmin s,base)
types=[('013','048','258',49),('015','015','258',60),('015','018','278',51),('015','046','578',46),('015','048','278',51),('037','037','678',60),('037','046','568',51),('037','048','015',60),('048','013','678',49),('048','015','037',60),('048','037','568',51),('048','048','048',60)]
def work(spec):
    ts,ys,ss,base=spec; t=tuple(map(int,ts));y=tuple(map(int,ys));s=tuple(map(int,ss))
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int);A[p,c]=1;basis[p,c,:3]=mats(t,y,A);basis[p,c,3:]=mats(transpose(y),transpose(t),rowT(A))
    entries=[(r,c) for r in range(3) for c in range(6)];configs=[];meta=[]
    for es in it.combinations(entries,4):
        for vals in ((1,1,1,1),(1,-1,2,-2)):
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
    expected={('013', '048'): (2, 81), ('015', '015'): (0, 79), ('015', '018'): (0, 80), ('015', '046'): (8, 81), ('015', '048'): (84, 83), ('037', '037'): (0, 79), ('037', '046'): (0, 80), ('037', '048'): (0, 79), ('048', '013'): (2, 81), ('048', '015'): (0, 79), ('048', '037'): (84, 83), ('048', '048'): (0, 80)}
    total=0
    with Pool(3) as pool:
        for r in pool.imap_unordered(work,types):
            print(r,flush=True); assert (r[4],r[6])==expected[(r[0],r[1])],r; total+=r[4]
    assert total==180,total
    print('TOTAL restore 180/73440; 7 types restore 0')
    print('DONE')
