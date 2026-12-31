"""claim-205 verification: board >>331 tuple count + B-span map-level models."""
import itertools
from collections import Counter
import numpy as np

# --- 8336 >>331 finite-field count ---
# Y=F_q^3, W3=span(e1,e2) (normal e3), W4=span(e1,e3) (normal e2)
# planes via projective normals; lines via projective points
def proj(q):
    pts=[]
    for v in itertools.product(range(q),repeat=3):
        if v==(0,0,0): continue
        # canonical: first nonzero =1
        for c in v:
            if c:
                inv=pow(c,-1,q); pts.append(tuple(x*inv%q for x in v)); break
    return sorted(set(pts))
def dot(a,b,q): return sum(x*y for x,y in zip(a,b))%q
for q in (2,3,5):
    P=proj(q)
    W3n=(0,0,1); W4n=(0,1,0)
    planes=[n for n in P if n not in (W3n,W4n)]  # Q != Wk
    # k3 in W4: z? W4=span(e1,e3): y=0 ; outside W3: z!=0. k4 in W3: z=0, outside W4: y!=0
    k3s=[p for p in P if p[1]==0 and p[2]!=0]
    k4s=[p for p in P if p[2]==0 and p[1]!=0]
    total=eq=0
    for Q1 in planes:
        for Q2 in planes:
            for k3 in k3s:
                if dot(Q1,k3,q)==0 or dot(Q2,k3,q)==0: continue
                for k4 in k4s:
                    if dot(Q1,k4,q)==0 or dot(Q2,k4,q)==0: continue
                    total+=1; eq+= (Q1==Q2)
    print(f"331 q={q} total={total} formula={q**4*(q-1)**2} eq={eq} formula={q**3*(q-1)} k3={len(k3s)} k4={len(k4s)}")
    assert total==q**4*(q-1)**2 and eq==q**3*(q-1)

# --- B-span map-level model ---
# P=span(e1,e2) in X; B_i columns = images of e1,e2,e3. First two cols = B_i|_P.
def mat(cols): return np.array(cols,dtype=float).T  # cols as columns
def rank(M): return np.linalg.matrix_rank(M,tol=1e-9)
B3=mat([(1,0,0),(0,1,0),(0,0,1)])            # W3
B4=mat([(1,0,0),(0,0,1),(0,1,0)])            # W4
B1=mat([(0,1,0),(0,0,1),(1,0,0)])            # Q1=span(e2,e3)
B5=mat([(1,1,0),(0,1,1),(-2,-2,-2)])
B6=-(B3+B4+B5)                                # beta=(0,0,1,1,1,1)
for name,B2 in [
  ("Q2=Q1,g=swap", mat([(0,0,1),(0,1,0),(1,1,0)])),
  ("Q2={x+y+z=0}", mat([(1,-1,0),(1,0,-1),(0,1,1)])),
]:
    Bs=[B1,B2,B3,B4,B5,B6]
    span_all=rank(np.array([b.ravel() for b in Bs]))
    span_others=rank(np.array([b.ravel() for b in Bs[2:]]))
    # B1,B2 independent mod others <=> rank(others+B1+B2)=span_others+2
    print(name,"span_all",span_all,"span_others",span_others,
          "detB5",round(np.linalg.det(B5),3),"detB6",round(np.linalg.det(B6),3),
          "ranks",[rank(b) for b in Bs])
    assert span_all==5 and span_others==3
print("B-span model PASS")

print("ALL PASS")
