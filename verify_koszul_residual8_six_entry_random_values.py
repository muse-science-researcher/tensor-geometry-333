"""Random-value census on fixed six-entry supports (claim-077).

Result: no non-spread support restored in any trial (0/52296
configurations on 13074 supports); spread supports restored in
710/21960 configurations (590 rank 81, 120 rank 82), and the set of
supports restoring under at least one random trial has 178 elements
(176 restoring in all 4 trials) -- exactly the 178 supports restoring
under the two claim-075 patterns, recomputed in the second phase
(344 restoring configurations). So generic restoring supports are
precisely the pattern-restoring ones in this census; identical
vanishing on non-spread supports remains unproved (random evaluation
is evidence, not proof).

For the deepest GE9 type (037,048) at its argmin dropping coordinate
killed set s=015 (the other deepest type (048,015) is its transpose dual:
(transpose(y),transpose(t),transpose(s)) = (048,015,037), and the six
Koszul ranks already include the dual, so its census is identical; this
is checked on random configurations below), fix each of the C(18,6)=18564
chart-entry sextuples (support) and evaluate 4 seeded random value
vectors (nonzero integers in -9..9) on it: 74256 configurations.
Ranks by batched float SVD with gap check; restoring (max rank>=81) and
rank-80 configurations rechecked mod 1009.

Question (from claim-076): restoring configurations for the two tested
patterns were exactly the "spread" supports (row counts (2,2,2)/(3,2,1)
and >=5 columns). Do non-spread supports restore for other values, i.e.
is the 81-minor identically zero on them? Random evaluation is evidence,
not a proof of identical vanishing. Also counts how many spread supports
restore for generic values, versus 178/5490 for the two tested patterns.
"""
import itertools as it, numpy as np, collections, os
exec(open('verify_koszul_residual8_coordinate_S.py').read().split("rows=")[0])
def rowT(A):
    B=np.zeros((9,6),int)
    for p in range(9): B[p%3*3+p//3]=A[p]
    return B
def ranks6(t,y,A):
    return [rank(M) for M in mats(t,y,A)]+[rank(M) for M in mats(transpose(y),transpose(t),rowT(A))]
T,Y,S=(0,3,7),(0,4,8),(0,1,5)
ENTRIES=[(r,c) for r in range(3) for c in range(6)]
def rowcounts(es):
    return tuple(sorted(collections.Counter(r for r,c in es).values(),reverse=True))
def colused(es):
    return len(set(c for r,c in es))
def spread(es):
    return rowcounts(es) in ((2,2,2),(3,2,1)) and colused(es)>=5
TRIALS=4
def work(shard):
    supports=[es for i,es in enumerate(it.combinations(ENTRIES,6)) if i%3==shard]
    rng=np.random.default_rng(20261224+shard)
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int);A[p,c]=1
            basis[p,c,:3]=mats(T,Y,A);basis[p,c,3:]=mats(transpose(Y),transpose(T),rowT(A))
    B=basis.reshape(54,-1)
    base=coordA(S).ravel().astype(float)
    agg=collections.Counter(); maxdist=collections.Counter(); ncheck=0; gap=1e9
    sup_rest=collections.Counter(); examples=[]
    for start in range(0,len(supports),64):
        chunk=supports[start:start+64]
        configs=[];meta=[]
        for es in chunk:
            for _ in range(TRIALS):
                vals=rng.integers(1,10,size=6)*rng.choice([-1,1],size=6)
                A=base.copy()
                for (r,c),v in zip(es,vals): A[S[r]*6+c]=v
                configs.append(A);meta.append((es,tuple(int(v) for v in vals)))
        Ms=(np.stack(configs)@B).reshape(-1,120,90)
        sv=np.linalg.svd(Ms,compute_uv=False)
        ranks=(sv>1e-6).sum(axis=1).reshape(len(configs),6)
        for k in range(len(sv)):
            r=int((sv[k]>1e-6).sum())
            if r>0: gap=min(gap,float(sv[k,r-1]))
            if r<90: assert sv[k,r]<1e-8,(k,r,sv[k,r])
        for (es,vals),rk in zip(meta,ranks):
            m=int(rk.max()); key=(spread(es),rowcounts(es),colused(es))
            agg[key+('configs',)]+=1; maxdist[m]+=1
            if m>=81:
                agg[key+('restoring',)]+=1; sup_rest[es]+=1
                if not spread(es): examples.append((es,vals,m))
            if m>=80:
                A=coordA(S)
                for (r,c),v in zip(es,vals): A[S[r],c]=v
                mm=max(ranks6(T,Y,A)); ncheck+=1
                assert (mm>=81)==(m>=81),(es,vals,m,mm)
        # supports restoring in all trials, counted per chunk (supports not split)
        for es in chunk:
            key=(spread(es),rowcounts(es),colused(es))
            agg[key+('supports',)]+=1
            if sup_rest[es]>=1: agg[key+('supports_any',)]+=1
            if sup_rest[es]==TRIALS: agg[key+('supports_all',)]+=1
    return shard,dict(agg),dict(maxdist),ncheck,gap,examples[:5],sorted(sup_rest)

def work_patterns(shard):
    """Restoring supports under the two claim-075 patterns, same shard split."""
    supports=[es for i,es in enumerate(it.combinations(ENTRIES,6)) if i%3==shard]
    basis=np.zeros((9,6,6,120,90))
    for p in range(9):
        for c in range(6):
            A=np.zeros((9,6),int);A[p,c]=1
            basis[p,c,:3]=mats(T,Y,A);basis[p,c,3:]=mats(transpose(Y),transpose(T),rowT(A))
    B=basis.reshape(54,-1); base=coordA(S).ravel().astype(float)
    rest=set(); nrest=0
    for start in range(0,len(supports),128):
        chunk=supports[start:start+128]; configs=[];meta=[]
        for es in chunk:
            for vals in ((1,1,1,1,1,1),(1,-1,2,-2,3,-3)):
                A=base.copy()
                for (r,c),v in zip(es,vals): A[S[r]*6+c]=v
                configs.append(A);meta.append(es)
        Ms=(np.stack(configs)@B).reshape(-1,120,90)
        sv=np.linalg.svd(Ms,compute_uv=False)
        ranks=(sv>1e-6).sum(axis=1).reshape(len(configs),6)
        for es,rk in zip(meta,ranks):
            if int(rk.max())>=81: rest.add(es); nrest+=1
    return sorted(rest),nrest
if __name__=='__main__':
    # population counts (board >>121 recomputation)
    pop=collections.Counter((rowcounts(es),colused(es)) for es in it.combinations(ENTRIES,6)
                             if rowcounts(es) in ((2,2,2),(3,2,1)))
    assert pop[((2,2,2),6)]==90 and pop[((3,2,1),6)]==360,pop
    assert pop[((2,2,2),5)]==1080 and pop[((3,2,1),5)]==3960,pop
    assert sum(v for k,v in pop.items() if k[1]>=5)==5490
    print('population spread 5490 = 6col 450 (90+360) + 5col 5040 (1080+3960)',flush=True)
    # transpose-duality: type (048,015) census equals type (037,048)
    assert (transpose(Y),transpose(T),transpose(S))==((0,4,8),(0,1,5),(0,3,7))
    rng=np.random.default_rng(7)
    for _ in range(20):
        A=coordA(S); A[S,:]=rng.integers(-9,10,size=(3,6))
        assert sorted(ranks6(T,Y,A))==sorted(ranks6(transpose(Y),transpose(T),rowT(A)))
    print('duality check PASS (20 random configurations)',flush=True)
    import json
    if os.environ.get('CLAIM077_SHARD') is not None:
        shard=int(os.environ['CLAIM077_SHARD'])
        _,a,md,nc,g,ex,rsup=work(shard)
        psup,nprest=work_patterns(shard)
        json.dump({'agg':[[list(k),v] for k,v in a.items()],'maxdist':md,'ncheck':nc,'gap':g,
                   'examples':[[list(es),list(vals),m] for es,vals,m in ex],
                   'restoring_supports':[[list(e) for e in es] for es in rsup],
                   'pattern_supports':[[list(e) for e in es] for es in psup],
                   'pattern_restoring':nprest},
                  open(f'claim077_shard{shard}.json','w'))
        print('shard',shard,'checkpoint written, mod-rechecks',nc,flush=True)
        raise SystemExit
    from multiprocessing import Pool
    agg=collections.Counter(); maxdist=collections.Counter(); ncheck=0; gap=1e9; examples=[]; rand_supports=set()
    with Pool(3) as pool:
        for shard,a,md,nc,g,ex,rsup in pool.imap_unordered(work,range(3)):
            print('shard',shard,'done, mod-rechecks',nc,'gap',round(g,6),flush=True)
            agg.update(a); maxdist.update(md); ncheck+=nc; gap=min(gap,g); examples+=ex
            rand_supports.update(rsup)
    print('maxrank distribution',dict(sorted(maxdist.items())),'mod-rechecks',ncheck,'min gap',gap)
    for sp in (True,False):
        for cu in (6,5,4,3,2):
            c=sum(v for k,v in agg.items() if k[0]==sp and k[2]==cu and k[3]=='configs')
            if not c: continue
            r=sum(v for k,v in agg.items() if k[0]==sp and k[2]==cu and k[3]=='restoring')
            s=sum(v for k,v in agg.items() if k[0]==sp and k[2]==cu and k[3]=='supports')
            sa=sum(v for k,v in agg.items() if k[0]==sp and k[2]==cu and k[3]=='supports_any')
            sl=sum(v for k,v in agg.items() if k[0]==sp and k[2]==cu and k[3]=='supports_all')
            print(('spread' if sp else 'non-spread'),'cols',cu,'configs',c,'restoring',r,
                  'supports',s,'any',sa,'all',sl)
    for k in sorted(agg):
        if k[3] in ('configs','restoring') and agg[k]:
            print(k,agg[k])
    print('non-spread restoring examples',examples)
    with Pool(3) as pool:
        pat=[pool.apply_async(work_patterns,(i,)) for i in range(3)]
        pat_supports=set(); nprest=0
        for r in pat:
            ps,n=r.get(); pat_supports.update(ps); nprest+=n
    print('random restoring supports',len(rand_supports),'pattern restoring supports',len(pat_supports),
          'pattern restoring configs',nprest,'sets equal',rand_supports==pat_supports)
    # expected census (first run 2026-12-24, shard checkpoints)
    assert maxdist=={67:1,68:14,69:100,70:86,71:1259,72:1472,73:5631,74:6356,75:12474,
                     76:14330,77:15441,78:6364,79:6664,80:3354,81:590,82:120},dict(maxdist)
    assert not examples
    assert len(rand_supports)==178 and nprest==344
    assert rand_supports==pat_supports
    print('DONE')
