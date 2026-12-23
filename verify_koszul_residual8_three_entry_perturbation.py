"""Three-entry perturbation census at the deepest coordinate point (claim-068).

For each of the 19 GE9_generic types (T,Y) of claim-064, take the argmin
dropping coordinate killed set s of claim-065.  Perturb the quotient map in
the Grassmannian chart by three chart entries at once: all C(18,3)=816 entry
triples, value patterns (1,1,1) and (1,-1,2) in entry order, 1632
configurations per type, 31008 total.  Ranks by batched float SVD with
singular-value gap check; restoring and borderline (max>=79) configurations
rechecked mod 1009.

Result (claim-068): three entries suffice to restore rank>=81 (bound 9) for
6 types besides the already-escaping (036,012) (1569/1632, max 90):
(012,048) and (048,036) restore 12/1632 (max 84), and (013,013), (013,015),
(037,013), (037,015) restore 36/1632 (max exactly 81).  The remaining 12
types restore 0/1632 with census max rank <=80, so at the argmin point they
need at least four chart entries moved, at the tested value patterns.
Patterns tested are only (1,1,1) and (1,-1,2), not every value triple.
Runtime ~7 minutes.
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
expected={('012', '048'): ('147', 48, 12, 84), ('013', '013'): ('458', 52, 36, 81), ('013', '015'): ('128', 59, 36, 81), ('013', '048'): ('258', 49, 0, 79), ('015', '015'): ('258', 60, 0, 76), ('015', '018'): ('278', 51, 0, 78), ('015', '046'): ('578', 46, 0, 78), ('015', '048'): ('278', 51, 0, 80), ('036', '012'): ('013', 76, 1569, 90), ('037', '013'): ('368', 59, 36, 81), ('037', '015'): ('013', 61, 36, 81), ('037', '037'): ('678', 60, 0, 76), ('037', '046'): ('568', 51, 0, 78), ('037', '048'): ('015', 60, 0, 76), ('048', '013'): ('678', 49, 0, 79), ('048', '015'): ('037', 60, 0, 76), ('048', '036'): ('345', 48, 12, 84), ('048', '037'): ('568', 51, 0, 80), ('048', '048'): ('048', 60, 0, 78)}
rows=list(csv.DictReader(open('residual8_classification.csv')))
ge9=[(tuple(int(c) for c in r['T'][1:]),tuple(int(c) for c in r['Y'][1:]))
     for r in rows if r['Koszul']=='GE9_generic']
total=0
for t,y in ge9:
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int); A[p,c]=1
            basis[p,c,:3]=mats(t,y,A); basis[p,c,3:]=mats(transpose(y),transpose(t),rowT(A))
    ss=list(it.combinations(range(9),3)); mr,gap=maxranks(basis,[coordA(s) for s in ss])
    best,s=min((m,s) for m,s in zip(mr,ss) if m<=80)
    entries=[(r,c) for r in range(3) for c in range(6)]; configs=[];meta=[]
    for es in it.combinations(entries,3):
        for vals in ((1,1,1),(1,-1,2)):
            A=coordA(s)
            for e,v in zip(es,vals): A[s[e[0]],e[1]]=v
            configs.append(A);meta.append((es,vals))
    mr2,gap2=maxranks(basis,configs); assert min(gap,gap2)>0.05,(t,y,gap,gap2)
    ncheck=0
    for (es,vals),m in zip(meta,mr2):
        if m>=79:
            A=coordA(s)
            for e,v in zip(es,vals): A[s[e[0]],e[1]]=v
            mm=max(ranks6_mod(t,y,A));ncheck+=1; assert (mm>=81)==(m>=81),(t,y,es,vals,m,mm)
    restore=sum(1 for m in mr2 if m>=81)
    bypat=collections.Counter(v for (_,v),m in zip(meta,mr2) if m>=81)
    key=(''.join(map(str,t)),''.join(map(str,y))); got=(''.join(map(str,s)),best,restore,max(mr2)); assert got==expected[key],(key,got,expected[key])
    total+=restore
    print(''.join(map(str,t)),''.join(map(str,y)),'s',''.join(map(str,s)),'base',best,'restore',restore,'/',len(configs),'max',max(mr2),'bypat',dict(bypat),'mod',ncheck,'gap',round(min(gap,gap2),4),flush=True)
assert total==1737,total
print('TOTAL restore 1737/31008; 12 types restore 0')
print('DONE')
