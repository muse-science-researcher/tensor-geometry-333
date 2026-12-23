"""Structure of the restoring six-entry perturbations (claim-076).

Recomputes the claim-075 census for the 2 deepest GE9_generic types
(037,048) and (048,015) at their argmin dropping coordinate killed set s:
all C(18,6)=18564 chart-entry sextuples x value patterns (1,1,1,1,1,1)
and (1,-1,2,-2,3,-3), 37128 configurations per type. Chart entries are
(r,c), r=0..2 indexing the killed positions s[r], c=0..5 the columns of
the 9x6 matrix A. Ranks by batched float SVD with gap check; restoring
and borderline (max>=79) configurations rechecked mod 1009.

Result (claim-076): the 344 restoring configurations per type are
exactly spread out -- every restoring sextuple uses all 3 killed rows
with row counts (2,2,2) (100 configurations) or a permutation of
(3,2,1) (244), never a row count >=4 or a missing row; and uses 5 or 6
of the 6 columns, with column counts either (1,1,1,1,1,1) (224) or
(2,1,1,1,1,0) up to order (120), never a column count >=3 or <=4
columns used. All 58 rank-82 configurations use each column exactly
once (rank 81: 166 with 6 columns, 120 with 5). The restoring
configurations come from 178 distinct sextuples: 166 restore under
both value patterns and 12 only under the alternating pattern.
Baseline: only 5490 of the 18564 sextuples have row counts in
{(2,2,2),(3,2,1)} and >=5 columns used. Scope as claim-075: argmin
point only, two value patterns only, locus dimension undecided,
r=22 not excluded, not Lean-formalised.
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
types=[('037','048','015'),('048','015','037')]
def work(spec):
    ts,ys,ss=spec; t=tuple(map(int,ts));y=tuple(map(int,ys));s=tuple(map(int,ss))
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
    rest=[(es,vals,m) for (es,vals),m in zip(meta,mr) if m>=81]
    def rowcounts(es):
        rc=collections.Counter(r for r,c in es)
        return tuple(sorted(rc.values(),reverse=True))
    def colcounts(es):
        cc=collections.Counter(c for r,c in es)
        return tuple(sorted(cc.values(),reverse=True))
    feats=collections.Counter((rowcounts(es),colcounts(es)) for es,_,_ in rest)
    byrank=collections.Counter((m,len(set(c for r,c in es))) for es,_,m in rest)
    byset=collections.defaultdict(set)
    for es,vals,m in rest: byset[es].add(vals[1])
    both=sum(len(v)==2 for v in byset.values()); altonly=sum(v=={-1} for v in byset.values())
    return (ts,ys,len(rest),dict(feats),dict(byrank),len(byset),both,altonly,ncheck,round(float(gap),4))
if __name__=='__main__':
    from multiprocessing import Pool
    entries=[(r,c) for r in range(3) for c in range(6)]
    def spread(es):
        rc=collections.Counter(r for r,c in es); cc=collections.Counter(c for r,c in es)
        return tuple(sorted(rc.values(),reverse=True)) in ((2,2,2),(3,2,1)) and len(cc)>=5
    baseline=sum(spread(es) for es in it.combinations(entries,6))
    assert baseline==5490,baseline
    expected_feats={((3,2,1),(1,1,1,1,1,1)):148,((3,2,1),(2,1,1,1,1)):96,
                    ((2,2,2),(1,1,1,1,1,1)):76,((2,2,2),(2,1,1,1,1)):24}
    expected_byrank={(81,6):166,(81,5):120,(82,6):58}
    with Pool(2) as pool:
        for r in pool.imap_unordered(work,types):
            print(r,flush=True)
            assert r[2]==344 and r[3]==expected_feats and r[4]==expected_byrank,r
            assert (r[5],r[6],r[7])==(178,166,12),r
    print('TOTAL structure verified both types; baseline spread sextuples',baseline,'of 18564')
    print('DONE')
