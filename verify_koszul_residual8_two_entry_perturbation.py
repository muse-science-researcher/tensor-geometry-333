"""Two-entry perturbation census at the deepest coordinate point (claim-067).

For each of the 19 GE9_generic types (T,Y) of claim-064, take the argmin
dropping coordinate killed set s of claim-065 (minimum over s of the maximum
p=2 Koszul rank, three directions plus p=3 reversal dual; ties broken by
lexicographic s).  Perturb the quotient map in the Grassmannian chart by two
chart entries at once: all C(18,2)=153 entry pairs, values (1, ratio) with
ratio in {1,-1,2}, 459 configurations per type, 8721 total.  Ranks by
batched float SVD with singular-value gap check; restoring and borderline
(max>=79) configurations rechecked mod 1009.

Result (claim-067): except for type (036,012), no two-entry perturbation at
the tested ratios restores rank>=81 (bound 9) from the argmin point; the
maximum rank over all 459 configurations is <=77 for the other 18 types.
For (036,012) (argmin base max rank 76), 384/459 restore (128 per ratio,
max rank 88).  So at the deepest coordinate point, escaping the special-S
locus needs at least three chart entries moved (at the tested ratios) for
18 of 19 types -- one more than the axis census of claim-066 required.
Ratio scope is explicit: only {1,-1,2} are tested, not every ratio.
Runtime ~90 seconds.
"""
import itertools as it, numpy as np, csv, collections
exec(open('verify_koszul_residual8_coordinate_S.py').read().split("rows=")[0])

def rowT(A):
    B=np.zeros((9,6),int)
    for p in range(9): B[p%3*3+p//3]=A[p]
    return B

def ranks6_mod(t,y,A):
    return [rank(M) for M in mats(t,y,A)] + \
           [rank(M) for M in mats(transpose(y),transpose(t),rowT(A))]

def maxranks(basis, As):
    out=[]; gap=1e9
    for i in range(0,len(As),256):
        chunk=As[i:i+256]
        Ms=np.stack([np.einsum('pc,pckij->kij',A.astype(float),basis)
                     for A in chunk]).reshape(-1,120,90)
        sv=np.linalg.svd(Ms,compute_uv=False)
        ranks=(sv>1e-6).sum(axis=1)
        for k,r in enumerate(ranks):
            if r>0: gap=min(gap,sv[k,r-1])
            if r<90: assert sv[k,r]<1e-8, sv[k,r]
        out.extend(ranks.reshape(len(chunk),6).max(axis=1).tolist())
    return out,gap

# (T,Y): (argmin s, base max rank, restoring configs, max rank over census)
expected={
 ('012','048'):('147',48,0,73),('013','013'):('458',52,0,77),
 ('013','015'):('128',59,0,77),('013','048'):('258',49,0,71),
 ('015','015'):('258',60,0,72),('015','018'):('278',51,0,73),
 ('015','046'):('578',46,0,72),('015','048'):('278',51,0,74),
 ('036','012'):('013',76,384,88),('037','013'):('368',59,0,77),
 ('037','015'):('013',61,0,77),('037','037'):('678',60,0,72),
 ('037','046'):('568',51,0,73),('037','048'):('015',60,0,72),
 ('048','013'):('678',49,0,71),('048','015'):('037',60,0,72),
 ('048','036'):('345',48,0,73),('048','037'):('568',51,0,74),
 ('048','048'):('048',60,0,72)}

rows=list(csv.DictReader(open('residual8_classification.csv')))
ge9=[(tuple(int(c) for c in r['T'][1:]),tuple(int(c) for c in r['Y'][1:]))
     for r in rows if r['Koszul']=='GE9_generic']
assert len(ge9)==19
total_restore=0
for t,y in ge9:
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int); A[p,c]=1
            basis[p,c,:3]=mats(t,y,A)
            basis[p,c,3:]=mats(transpose(y),transpose(t),rowT(A))
    ss=list(it.combinations(range(9),3))
    mr,gap=maxranks(basis,[coordA(s) for s in ss])
    best,s=min((m,s) for m,s in zip(mr,ss) if m<=80)
    entries=[(r,c) for r in range(3) for c in range(6)]
    configs=[]; meta=[]
    for e1,e2 in it.combinations(entries,2):
        for ratio in (1,-1,2):
            A=coordA(s); A[s[e1[0]],e1[1]]=1; A[s[e2[0]],e2[1]]=ratio
            configs.append(A); meta.append((e1,e2,ratio))
    mr2,gap2=maxranks(basis,configs)
    assert min(gap,gap2)>0.05,(t,y,gap,gap2)
    ncheck=0
    for (e1,e2,ratio),m in zip(meta,mr2):
        if m>=79:
            A=coordA(s); A[s[e1[0]],e1[1]]=1; A[s[e2[0]],e2[1]]=ratio
            mm=max(ranks6_mod(t,y,A)); ncheck+=1
            assert (mm>=81)==(m>=81),(t,y,s,e1,e2,ratio,m,mm)
    restore=sum(1 for m in mr2 if m>=81)
    byratio=collections.Counter(r for (_,_,r),m in zip(meta,mr2) if m>=81)
    key=(''.join(map(str,t)),''.join(map(str,y)))
    got=(''.join(map(str,s)),best,restore,max(mr2))
    assert got==expected[key],(key,got,expected[key])
    if key==('036','012'):
        assert byratio=={1:128,-1:128,2:128},byratio
    total_restore+=restore
    print(key[0],key[1],'argmin_s',got[0],'base_max',best,
          'restore',restore,'/',len(configs),'max',max(mr2),
          'mod_checked',ncheck,'gap_min',round(min(gap,gap2),4),flush=True)
assert total_restore==384
print('TOTAL restore',total_restore,'/',19*459,'(all in type 036/012)')
print('DONE')
