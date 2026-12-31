"""claim-206: board >>333 g_k criterion re-verified + rank-1 defect."""
import itertools
from fractions import Fraction as F

# ---------- 8336 finite-field enumeration ----------
# Y=F_q^3, W3=span(e1,e2), W4=span(e1,e3); Q_i planes != W_k;
# ker A3 line in W4\W3, ker A4 line in W3\W4, each outside Q_i.
# B_i|_P: chosen basis of Q_i (columns); A_k: any rank-2 map with given
# kernel line (rows = basis of annihilator). g_k solves A_k B_2 = A_k B_1 g_k.
def proj(q):
    pts=set()
    for v in itertools.product(range(q),repeat=3):
        if v==(0,0,0): continue
        for c in v:
            if c:
                inv=pow(c,-1,q); pts.add(tuple(x*inv%q for x in v)); break
    return sorted(pts)
def dot(a,b,q): return sum(x*y for x,y in zip(a,b))%q
def plane_basis(n,q):
    # basis of {x: n.x=0} as two columns (tuples)
    vs=[v for v in itertools.product(range(q),repeat=3) if v!=(0,0,0) and dot(n,v,q)==0]
    for a in vs:
        for b in vs:
            # independent iff cross != 0
            cr=tuple((a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])%q for i in range(3))
            if cr!=(0,0,0): return [a,b]
def annihilator_basis(ell,q):
    # rows r with r.ell=0, two independent rows: same as plane_basis(ell)
    return plane_basis(ell,q)
def mm(A,B,q): return [[sum(A[i][k]*B[k][j] for k in range(len(B)))%q for j in range(len(B[0]))] for i in range(len(A))]
def inv2(M,q):
    d=(M[0][0]*M[1][1]-M[0][1]*M[1][0])%q; di=pow(d,-1,q)
    return [[M[1][1]*di%q,-M[0][1]*di%q],[-M[1][0]*di%q,M[0][0]*di%q]]
def rankq(M,q):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]%q),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; di=pow(M[r][c],-1,q); M[r]=[x*di%q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c]; M[i]=[(a-f*b)%q for a,b in zip(M[i],M[r])]
        r+=1
    return r
for q in (2,3,5):
    P=proj(q); W3n=(0,0,1); W4n=(0,1,0)
    planes=[n for n in P if n not in (W3n,W4n)]
    k3s=[p for p in P if p[1]==0 and p[2]!=0]
    k4s=[p for p in P if p[2]==0 and p[1]!=0]
    total=eq=0
    for Q1 in planes:
        B1=[[c[i] for c in plane_basis(Q1,q)] for i in range(3)]
        for Q2 in planes:
            B2=[[c[i] for c in plane_basis(Q2,q)] for i in range(3)]
            for ell3 in k3s:
                if dot(Q1,ell3,q)==0 or dot(Q2,ell3,q)==0: continue
                A3=annihilator_basis(ell3,q)
                g3=mm(inv2(mm(A3,B1,q),q),mm(A3,B2,q),q)
                for ell4 in k4s:
                    if dot(Q1,ell4,q)==0 or dot(Q2,ell4,q)==0: continue
                    A4=annihilator_basis(ell4,q)
                    g4=mm(inv2(mm(A4,B1,q),q),mm(A4,B2,q),q)
                    total+=1; eq+=(Q1==Q2)
                    diff=[[(g3[i][j]-g4[i][j])%q for j in range(2)] for i in range(2)]
                    # equivalence + rank: 0 iff Q1=Q2, else exactly 1
                    assert (g3==g4)==(Q1==Q2), (q,Q1,Q2,ell3,ell4)
                    assert rankq(diff,q)==(0 if Q1==Q2 else 1)
                    # defect D_k = B2 - B1 g_k: rank 0/1, image in ker line
                    for g,ell in ((g3,ell3),(g4,ell4)):
                        B1g=mm(B1,g,q)
                        D=[[(B2[i][j]-B1g[i][j])%q for j in range(2)] for i in range(3)]
                        assert rankq(D,q)==(0 if Q1==Q2 else 1)
                        for j in range(2):
                            col=tuple(D[i][j] for i in range(3))
                            # col parallel to ell
                            assert all((col[i]*ell[j]-col[j]*ell[i])%q==0 for i in range(3) for j in range(3))
    print(f"333 q={q} total={total} eq={eq} equivalence+rank1-defect PASS")
    assert total==q**4*(q-1)**2

# ---------- 8336 rational model (claim-205 matrices) ----------
def mat(cols): return [[F(cols[j][i]) for j in range(len(cols))] for i in range(len(cols[0]))]
def mmF(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def cross(v):
    x,y,z=[F(t) for t in v]; return [[F(0),-z,y],[z,F(0),-x],[-y,x,F(0)]]
B1=mat([(0,1,0),(0,0,1)])
A={3:cross((1,0,1)),4:cross((1,1,0))}
for name,B2,exp in [("equal",mat([(0,0,1),(0,1,0)]),0),("unequal",mat([(1,-1,0),(1,0,-1)]),1)]:
    gs={}
    for k in (3,4):
        AB1,AB2=mmF(A[k],B1),mmF(A[k],B2)
        for rows in itertools.combinations(range(3),2):
            M=[[AB1[i][j] for j in range(2)] for i in rows]
            d=M[0][0]*M[1][1]-M[0][1]*M[1][0]
            if d:
                Minv=[[M[1][1]/d,-M[0][1]/d],[-M[1][0]/d,M[0][0]/d]]
                gs[k]=mmF(Minv,[[AB2[i][j] for j in range(2)] for i in rows]); break
    print(name,"g3",[[str(x) for x in r] for r in gs[3]],"g4",[[str(x) for x in r] for r in gs[4]])
    assert (gs[3]==gs[4])==(exp==0)
print("rational model PASS")

print("ALL PASS")
