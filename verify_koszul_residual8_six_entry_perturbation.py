"""Six-entry perturbation census at the deepest coordinate point (claim-075).

For the 2 GE9_generic types that did not restore bound 9 under five-entry
perturbations (claim-072), (037,048) and (048,015), at each type's argmin
dropping coordinate killed set s (claim-065): all C(18,6)=18564 chart-entry
sextuples, value patterns (1,1,1,1,1,1) and (1,-1,2,-2,3,-3) in entry
order, 37128 configurations per type, 74256 total. Ranks by batched float
SVD with singular-value gap check; restoring and borderline (max>=79)
configurations rechecked mod 1009. Runs types in a 3-process pool
(set OMP_NUM_THREADS=1 etc.).

Result (claim-075): six entries restore rank>=81 for both remaining types,
344/37128 each (max 82; 286 at rank 81 and 58 at rank 82 per type;
patterns 166 all-ones and 178 alternating, identical for the two types,
which are transpose duals). Together with claim-072 (0/17136 at five
entries), the entry-count threshold at the argmin point for these two
types is exactly six, at the tested value patterns. This closes the
perturbation ladder: every GE9_generic type restores bound 9 by moving
at most six chart entries from its argmin coordinate point, at the tested
patterns. Patterns tested are only the two above, not every value
sextuple; the dimension of the full special-S locus remains undecided.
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
types=[('037','048','015',60),('048','015','037',60)]
def work(spec):
    ts,ys,ss,base=spec; t=tuple(map(int,ts));y=tuple(map(int,ys));s=tuple(map(int,ss))
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int);A[p,c]=1;basis[p,c,:3]=mats(t,y,A);basis[p,c,3:]=mats(transpose(y),transpose(t),rowT(A))
    entries=[(r,c) for r in range(3) for c in range(6)];configs=[];meta=[]
    for es in it.combinations(entries,6):
        for vals in ((1,1,1,1,1,1),(1,-1,2,-2,3,-3)):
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
    expected={('037','048'):(344,82),('048','015'):(344,82)}
    total=0
    with Pool(3) as pool:
        for r in pool.imap_unordered(work,types):
            print(r,flush=True); assert (r[4],r[6])==expected[(r[0],r[1])],r; total+=r[4]
    assert total==688,total
    print('TOTAL restore 688/74256; both types restore, threshold exactly 6')
    print('DONE')
