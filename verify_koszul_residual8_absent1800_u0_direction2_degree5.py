"""Degree 5 for the 14 short u=0 masks, direction 2 (claim-093).

Claim-092 left 14 of the 30 good u=0 masks short in direction 2
at degree 4 (pointwise span 8 or 9) and a direct degree-5
kernel_basis run did not finish in about 4.5 minutes: the exact
rational RREF scans tens of thousands of columns.  The cheaper
method here: after the same 1-term/2-term union-find reduction
as kernel_basis (claim-080), the reduced system (about 33k free
components, about 30-33k rows of length <=4) splits into
connected components of the variable graph, and every component
has at most 46 variables.  Solving each component exactly
(Fraction RREF) and reassembling gives the exact polynomial
kernel basis in about 17 seconds per family at degree 5.
Validation: the component method at degree 4 for the claim-091
representative (0,1,0,1) gives basis dimension 5149 and span 9
at 5 seeded points, matching claim-092.

Result (claim-093): all 14 short families reach pointwise span
>=10 in direction 2 at degree 5 (max over 5 seeded points,
mod 1009).  Six reach 11: (0,1,0,1), (0,2,0,3), (0,2,0,4),
(1,0,0,2), (1,2,0,3), (1,2,0,4); the other eight reach exactly
10.  So direction 2 for the whole u=0 layer is covered by
degree <=5 (16 families at degree <=4, claim-092; these 14 at
degree 5), and the degree-5 cost is no longer a blocker for the
244-family certificate run: the same component decomposition
applies wherever the reduced system stays sparse and small-
component, which is itself measured per family here
(max component <=46, basis dimension 15656-17048).

Scope: argmin coordinate point of type (037,048), s=015 only;
pointwise span at seeded points is a measurement (span >=10 at
a point is exact for that point); absence on the 1800 remains
census-level (claim-087); r=22 not excluded; not Lean-formalised.
Sampled basis vectors are checked with verify_kernel.
"""
import collections, sys, time
from fractions import Fraction
import numpy as np
exec(open('verify_koszul_residual8_column_pair_certificate.py').read()
     .split("\nif __name__")[0])

def family_params(key):
    a,b,u,d=key; c=3-a-b
    rest=[x for x in range(6) if x not in (u,d)]
    ment=[(a,d),(b,d)]+[(b,x) for x in rest]+[(c,x) for x in rest]
    return [(S[r],col) for r,col in ment]
def kernel_basis_components(d,params,D):
 n=len(params); Ms=[coef[p][d] for p in params]; mons=monomials(n,D); midx={m:i for i,m in enumerate(mons)}; rows=[]
 for e in monomials(n,D+1):
  for i in range(120):
   row={}
   for bi,M in blocks_for(e,midx,Ms,d):
    for j in np.nonzero(M[i])[0]:
     key=bi*90+int(j); row[key]=row.get(key,0)+int(M[i,j])
   row={k:v for k,v in row.items() if v}
   if row: rows.append(row)
 N=len(mons)*90; parent=list(range(N)); sign=[1]*N
 sys.setrecursionlimit(1000000)
 def findr(x):
  if parent[x]!=x:
   r,s=findr(parent[x]); parent[x]=r; sign[x]*=s
  return parent[x],sign[x]
 zero=set(); rest=[]
 for row in rows:
  items=list(row.items())
  if len(items)==1: zero.add(items[0][0])
  elif len(items)==2 and abs(items[0][1])==1 and abs(items[1][1])==1:
   (x,a),(y,b)=items; rx,sx=findr(x); ry,sy=findr(y); rel=-a*b
   if rx==ry:
    if sx!=rel*sy: zero.add(x)
   else: parent[rx]=ry; sign[rx]=rel*sy*sx
  else: rest.append(row)
 roots={}
 for x in range(N):
  r,s=findr(x); roots.setdefault(r,[]).append((x,s))
 zero_roots={findr(z)[0] for z in zero}
 free=[r for r in roots if r not in zero_roots]; idx={r:i for i,r in enumerate(free)}; mat=[]
 for row in rest:
  agg=collections.Counter()
  for x,a in row.items():
   r,s=findr(x)
   if r in idx: agg[idx[r]]+=a*s
  agg={k:v for k,v in agg.items() if v}
  if agg: mat.append(agg)
 # components
 par=list(range(len(free)))
 def find(x):
  while par[x]!=x: par[x]=par[par[x]]; x=par[x]
  return x
 for r in mat:
  ks=list(r)
  for k in ks[1:]:
   a,b=find(ks[0]),find(k)
   if a!=b: par[a]=b
 comps=collections.defaultdict(list)
 for i in range(len(free)): comps[find(i)].append(i)
 rows_by=collections.defaultdict(list)
 for r in mat: rows_by[find(next(iter(r)))].append(r)
 basis=[]
 for root,vars_ in comps.items():
  pos={v:i for i,v in enumerate(vars_)}
  rws=[{pos[k]:Fraction(v) for k,v in r.items()} for r in rows_by.get(root,[])]
  pivots=[]; r0=0
  for col in range(len(vars_)):
   piv=next((i for i in range(r0,len(rws)) if rws[i].get(col)),None)
   if piv is None: continue
   rws[r0],rws[piv]=rws[piv],rws[r0]; pv=rws[r0][col]
   rws[r0]={k:v/pv for k,v in rws[r0].items()}
   for i in range(len(rws)):
    if i!=r0 and rws[i].get(col):
     f=rws[i][col]
     for k,v in rws[r0].items(): rws[i][k]=rws[i].get(k,Fraction(0))-f*v
     rws[i]={k:v for k,v in rws[i].items() if v}
   pivots.append(col); r0+=1
   if r0>=len(rws): break
  for fc in range(len(vars_)):
   if fc in pivots: continue
   vec={}
   bf={vars_[fc]:Fraction(1)}
   for i,pc in enumerate(pivots):
    if rws[i].get(fc): bf[vars_[pc]]=-rws[i][fc]
   for fi,val in bf.items():
    for x,s in roots[free[fi]]: vec[x]=val*s
   basis.append(vec)
 return basis,mons,{'free':len(free),'rows':len(mat),'comps':len(comps),'maxcomp':max(map(len,comps.values()))}

SHORT = [(0,1,0,1),(0,1,0,5),(0,2,0,1),(0,2,0,2),(0,2,0,3),
         (0,2,0,4),(0,2,0,5),(1,0,0,2),(1,0,0,5),(1,2,0,1),
         (1,2,0,2),(1,2,0,3),(1,2,0,4),(1,2,0,5)]
EXPECTED_MAX = {(0,1,0,1):11,(0,1,0,5):10,(0,2,0,1):10,
                (0,2,0,2):10,(0,2,0,3):11,(0,2,0,4):11,
                (0,2,0,5):10,(1,0,0,2):11,(1,0,0,5):10,
                (1,2,0,1):10,(1,2,0,2):10,(1,2,0,3):11,
                (1,2,0,4):11,(1,2,0,5):10}

if __name__ == '__main__':
    t_start = time.time()
    # validation: component method reproduces claim-092 at degree 4
    vecs, mons, info = kernel_basis_components(
        2, family_params((0,1,0,1)), 4)
    rng = np.random.default_rng(20261228)
    vals = []
    for _ in range(5):
        x = [int(v) for v in rng.integers(-5, 6, size=10)]
        vals.append(rank_mod_cols(
            [evaluated(v, mons, x) for v in vecs]))
    print('D4 representative basis', len(vecs), info,
          'spans', vals, flush=True)
    assert len(vecs) == 5149 and vals == [9]*5
    rng = np.random.default_rng(20261229)
    results = {}
    for key in SHORT:
        vecs, mons, info = kernel_basis_components(
            2, family_params(key), 5)
        assert info['maxcomp'] <= 46, (key, info)
        vals = []
        for _ in range(5):
            x = [int(v) for v in rng.integers(-5, 6, size=10)]
            vals.append(rank_mod_cols(
                [evaluated(v, mons, x) for v in vecs]))
        for v in vecs[::max(1, len(vecs)//10)][:10]:
            verify_kernel(2, family_params(key), 5, v)
        results[key] = max(vals)
        print(key, 'basis', len(vecs), info, 'spans', vals,
              'elapsed', round(time.time()-t_start, 1), flush=True)
    assert results == EXPECTED_MAX, results
    print('SUMMARY degree5 direction2: all 14 short u=0 families '
          'reach span >=10 (6 reach 11, 8 reach 10); component '
          'method max component <=46')
    print('DONE')
