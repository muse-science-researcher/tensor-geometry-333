"""Axis-perturbation census for the special-S locus of claim-065.

For each of the 19 GE9_generic types (T,Y) of claim-064 and each dropping
coordinate killed set s for S (1588 combinations, claim-065), perturb the
quotient map A in the Grassmannian chart (identity on surviving rows,
X on killed rows) by a single entry X[row,col]=1: 18 axis directions per
combination, 28584 configurations.  Compute p=2 Koszul ranks in the three
directions plus the p=3 reversal dual (the dual ranks equal those of
mats(Y^t,T^t,row-transposed A), since dualA differs only by a column
permutation of the quotient basis).  Bound returns to 9 iff some rank>=81.

Ranks are computed by batched float SVD with a singular-value gap check;
every restoring configuration and every configuration with max rank>=79
is rechecked mod 1009 (rank>=81 mod 1009 certifies char-0 rank>=81).
Runtime ~4 minutes.  Result (claim-066): only 756/28584 axis directions
restore rank>=81, all in the three types that have non-dropping
coordinate S: (036,012) 720 directions over 72/78 s, and (012,048),
(048,036) 18 directions over 18 s each.  The other 16 types never
restore along any axis (max rank <=79).  So the special-S locus contains
every chart axis through 1480/1588 dropping coordinate points; escaping
it needs at least two chart entries moved (for 16 types, from every
dropping coordinate point).  t!=0 scaling of the single entry is a
diagonal equivalence, so the whole axis line behaves the same.
"""
import itertools as it, numpy as np, csv, collections, sys
exec(open('verify_koszul_residual8_coordinate_S.py').read().split("rows=")[0])

def rowT(A):
    B=np.zeros((9,6),int)
    for p in range(9): B[p%3*3+p//3]=A[p]
    return B

def ranks6_mod(t,y,A):
    return [rank(M) for M in mats(t,y,A)] + \
           [rank(M) for M in mats(transpose(y),transpose(t),rowT(A))]

rows=list(csv.DictReader(open('residual8_classification.csv')))
ge9=[(tuple(int(c) for c in r['T'][1:]),tuple(int(c) for c in r['Y'][1:]))
     for r in rows if r['Koszul']=='GE9_generic']
nondrops={((0,1,2),(0,4,8),(0,3,6)),((0,4,8),(0,3,6),(0,1,2)),
 ((0,3,6),(0,1,2),(0,4,8)),((0,3,6),(0,1,2),(0,5,7)),((0,3,6),(0,1,2),(1,3,8)),
 ((0,3,6),(0,1,2),(1,5,6)),((0,3,6),(0,1,2),(2,3,7)),((0,3,6),(0,1,2),(2,4,6))}
expected={('012','048'):(18,18,84),('036','012'):(720,72,86),('048','036'):(18,18,84)}
total_restore=total_dirs=total_s_restore=0
for t,y in ge9:
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int); A[p,c]=1
            basis[p,c,:3]=mats(t,y,A)
            basis[p,c,3:]=mats(transpose(y),transpose(t),rowT(A))
    configs=[]
    for s in it.combinations(range(9),3):
        if (t,y,s) in nondrops: continue
        for row in range(3):
            for col in range(6):
                A=coordA(s); A[s[row],col]=1
                configs.append((s,row,col,A))
    maxr=[]; gap_min=1e9
    for i in range(0,len(configs),256):
        chunk=configs[i:i+256]
        Ms=np.stack([np.einsum('pc,pckij->kij',A.astype(float),basis)
                     for _,_,_,A in chunk]).reshape(-1,120,90)
        sv=np.linalg.svd(Ms,compute_uv=False)
        ranks=(sv>1e-6).sum(axis=1)
        # gap: smallest singular value counted nonzero vs largest counted zero
        for k,r in enumerate(ranks):
            if r>0: gap_min=min(gap_min,sv[k,r-1])
            if r<90: assert sv[k,r]<1e-8,(t,y,sv[k,r])
        maxr.extend(ranks.reshape(len(chunk),6).max(axis=1).tolist())
    assert gap_min>1e-4,(t,y,gap_min)
    # exact recheck mod 1009: all restoring and all borderline (max>=79)
    ncheck=0
    for (s,row,col,A),m in zip(configs,maxr):
        if m>=79:
            mm=max(ranks6_mod(t,y,A)); ncheck+=1
            assert (mm>=81)==(m>=81),(t,y,s,row,col,m,mm)
    per_s=collections.defaultdict(list)
    for (s,row,col,A),m in zip(configs,maxr): per_s[s].append(m)
    restore=sum(1 for m in maxr if m>=81)
    s_restore=sum(1 for v in per_s.values() if max(v)>=81)
    key=(''.join(map(str,t)),''.join(map(str,y)))
    exp=expected.get(key,(0,0,None))
    assert restore==exp[0] and s_restore==exp[1],(key,restore,s_restore)
    if exp[2] is None: assert max(maxr)<=79,(key,max(maxr))
    else: assert max(maxr)==exp[2],(key,max(maxr))
    total_restore+=restore; total_dirs+=len(maxr); total_s_restore+=s_restore
    print(key[0],key[1],'drop_s',len(per_s),'restore_dirs',restore,'/',len(maxr),
          's_with_restore',s_restore,'max',max(maxr),'mod_checked',ncheck,
          'gap_min',round(float(gap_min),5),flush=True)
assert (total_restore,total_dirs,total_s_restore)==(756,28584,108)
print('TOTAL restore_dirs',total_restore,'/',total_dirs,
      's_with_restore',total_s_restore,'/1588')
print('DONE')
