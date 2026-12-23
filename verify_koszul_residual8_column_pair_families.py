"""Column-pair / zero-row family generic ranks (claim-078).

Board post >>123 split the 13074 non-spread six-entry supports of
claim-077 as: row counts outside {(2,2,2),(3,2,1)}: 4389 supports
(2529 of them using >=5 columns); good row counts but <=4 columns:
8685; <=4 columns in total: 10545. It also forced the claim-077
breakdown: of the 178 restoring supports, 176 restore in all 4
trials and the remaining 2 restore in exactly 3 trials each, one
6-column and one 5-column support (710 = 176*4 + 3 + 3, and
455 = 114*4 - 1, 255 = 64*4 - 1). Both are recomputed here.

New: the <=4-column supports lie in 15 linear families (choose the
2 untouched chart columns; the other 3x4 block of A[s,:] arbitrary),
and the zero-row supports in 3 families (one killed row of A
identically zero, the other 2x6 block arbitrary). Seeded random
evaluation (20 trials per family, ranks mod 1009) gives generic
max Koszul rank <=79 for every column-pair family (per-pair maxima
76-79) and <=78 for every zero-row family, versus 83 for the full
3x6 block. Sharpness: with exactly 1 untouched column the generic
max is 81 for columns 1,2,3,4, but 80 for column 0 and 79 for
column 5, so a restoring 5-column support must miss one of columns
1-4. Together the two family types cover 10545 + 1629 = 12174 of
the 13074 non-spread supports; the remaining 900 are the row-count
(4,1,1) supports using >=5 columns.

Kernel dimensions (float SVD): for every column-pair family the
constant right kernel (vectors killed for all parameters) of the 6
Koszul matrices has dimensions [0,12,10,6,6,10] (14 in the last
direction for pairs (1,2) and (3,4)), so directions 1,2,5 already
have >=10 constant kernel vectors. For pair (0,1), degree<=1
polynomial right-kernel spaces in directions 0,3,4 have dimensions
10,90,78 (dense SVD of the 10920x1170 coefficient system), so
10 polynomial kernel vectors per direction exist in principle;
extracting them exactly would certify rank<=80 on the family.
Random evaluation and float SVD are evidence, not proof: identical
vanishing on non-spread supports remains unproved.
"""
import itertools as it, numpy as np, collections
exec(open('verify_koszul_residual8_coordinate_S.py').read().split("rows=")[0])
def rowT(A):
    B=np.zeros((9,6),int)
    for p in range(9): B[p%3*3+p//3]=A[p]
    return B
def ranks6(t,y,A):
    return [rank(M) for M in mats(t,y,A)]+[rank(M) for M in mats(transpose(y),transpose(t),rowT(A))]
def mats6(t,y,A):
    return [M.astype(float) for M in mats(t,y,A)+mats(transpose(y),transpose(t),rowT(A))]
T,Y,S=(0,3,7),(0,4,8),(0,1,5)
ENTRIES=[(r,c) for r in range(3) for c in range(6)]
def rowcounts(es):
    return tuple(sorted(collections.Counter(r for r,c in es).values(),reverse=True))
def colused(es): return len(set(c for r,c in es))
def spread(es):
    return rowcounts(es) in ((2,2,2),(3,2,1)) and colused(es)>=5

if __name__=='__main__':
    # --- combinatorics of >>123, recomputed ---
    sup=list(it.combinations(ENTRIES,6))
    nonspread=[es for es in sup if not spread(es)]
    assert len(sup)==18564 and len(nonspread)==13074
    rowbad=[es for es in nonspread if rowcounts(es) not in ((2,2,2),(3,2,1))]
    assert len(rowbad)==4389
    assert sum(1 for es in rowbad if colused(es)>=5)==2529
    assert sum(1 for es in nonspread
               if rowcounts(es) in ((2,2,2),(3,2,1)) and colused(es)<=4)==8685
    assert sum(1 for es in sup if colused(es)<=4)==10545
    # zero-row supports with >=5 columns (not covered by column pairs)
    assert sum(1 for es in rowbad if colused(es)>=5 and len(rowcounts(es))<3)==1629
    # remaining: row counts (4,1,1), >=5 columns
    assert sum(1 for es in rowbad if rowcounts(es)==(4,1,1) and colused(es)>=5)==900
    assert 10545+1629+900==13074
    # forced 3/4-trial breakdown of claim-077 (arithmetic)
    assert 710-176*4==6 and 114*4-455==1 and 64*4-255==1
    print('combinatorics PASS: non-spread 13074 = 10545 (<=4 cols) '
          '+ 1629 (zero row, >=5 cols) + 900 ((4,1,1), >=5 cols)',flush=True)

    # --- generic ranks of the linear families (seeded, mod 1009) ---
    rng=np.random.default_rng(20261224)
    pairmax={}
    for untouched in it.combinations(range(6),2):
        cols=[c for c in range(6) if c not in untouched]; mx=0
        for _ in range(20):
            A=coordA(S)
            A[np.ix_(list(S),cols)]=rng.integers(-9,10,size=(3,len(cols)))
            mx=max(mx,max(ranks6(T,Y,A)))
        pairmax[untouched]=mx
    print('column-pair family generic max ranks',pairmax,flush=True)
    assert pairmax=={(0,1):79,(0,2):79,(0,3):77,(0,4):77,(0,5):76,
                     (1,2):79,(1,3):78,(1,4):78,(1,5):76,(2,3):78,
                     (2,4):78,(2,5):76,(3,4):77,(3,5):77,(4,5):77},pairmax
    singlemax={}
    for untouched in it.combinations(range(6),1):
        cols=[c for c in range(6) if c not in untouched]; mx=0
        for _ in range(20):
            A=coordA(S)
            A[np.ix_(list(S),cols)]=rng.integers(-9,10,size=(3,len(cols)))
            mx=max(mx,max(ranks6(T,Y,A)))
        singlemax[untouched[0]]=mx
    print('single untouched column generic max ranks',singlemax,flush=True)
    assert singlemax=={0:80,1:81,2:81,3:81,4:81,5:79},singlemax
    zeromax={}
    for zr in S:
        rows=[r for r in S if r!=zr]; mx=0
        for _ in range(20):
            A=coordA(S); A[rows,:]=rng.integers(-9,10,size=(2,6))
            mx=max(mx,max(ranks6(T,Y,A)))
        zeromax[zr]=mx
    print('zero-row family generic max ranks',zeromax,flush=True)
    assert zeromax=={0:78,1:78,5:77},zeromax

    # --- constant right-kernel dimensions, all column pairs ---
    base=mats6(T,Y,coordA(S)); coef={}
    for r in S:
        for c in range(6):
            A=np.zeros((9,6),int); A[r,c]=1; coef[(r,c)]=mats6(T,Y,A)
    for untouched in it.combinations(range(6),2):
        cols=[c for c in range(6) if c not in untouched]
        params=[(r,c) for r in S for c in cols]; nulls=[]
        for d in range(6):
            K=np.vstack([base[d]]+[coef[p][d] for p in params])
            sv=np.linalg.svd(K,compute_uv=False)
            nulls.append(int((sv<1e-8).sum()))
        expect=[0,12,10,6,6,14 if untouched in ((1,2),(3,4)) else 10]
        assert nulls==expect,(untouched,nulls)
    print('constant kernel dims PASS: [0,12,10,6,6,10] '
          '(14 last for pairs (1,2),(3,4))',flush=True)

    # --- degree<=1 polynomial kernel dims, pair (0,1), directions 0,3,4 ---
    untouched=(0,1); cols=[c for c in range(6) if c not in untouched]
    params=[(r,c) for r in S for c in cols]; n=len(params)
    Ms=[coef[p] for p in params]
    deg1={}
    for d in (0,3,4):
        def block(bl):
            return np.hstack([m if m is not None else np.zeros((120,90))
                              for m in bl])
        eqs=[block([base[d]]+[None]*n)]
        for k in range(n):
            bl=[Ms[k][d]]+[None]*n; bl[1+k]=base[d]; eqs.append(block(bl))
        for k in range(n):
            bl=[None]*(n+1); bl[1+k]=Ms[k][d]; eqs.append(block(bl))
        for k,l in it.combinations(range(n),2):
            bl=[None]*(n+1); bl[1+k]=Ms[l][d]; bl[1+l]=Ms[k][d]
            eqs.append(block(bl))
        K=np.vstack(eqs); assert K.shape==(10920,1170),K.shape
        sv=np.linalg.svd(K,compute_uv=False)
        deg1[d]=int((sv<1e-7).sum())
        print('pair (0,1) direction',d,'degree<=1 kernel dim',deg1[d],flush=True)
    assert deg1=={0:10,3:90,4:78},deg1
    print('DONE')
