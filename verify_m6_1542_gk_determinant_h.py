"""claim-207: board >>335 re-verified + determinant/trace classification
and h placement in cross-block ratios.

Finite-field enumeration q=2,3,5 as in claim-206 (Y=F_q^3,
W3=span(e1,e2), W4=span(e1,e3), Q_i planes != W_k, ker A3 in
W4\\W3, ker A4 in W3\\W4, each outside Q_i), checking:
 (a) det g3/det g4 = 1 whenever Q1=Q2; Q1!=Q2 with det ratio 1
     occurs iff g4^{-1}g3 is nontrivial unipotent (trace 2, det 1,
     != I, (U-I)^2=0, rank(U-I)=1); det ratio != 1 forces Q1!=Q2
     and then trace(g4^{-1}g3) = 1 + det ratio.
 (b) (det, trace) of g4^{-1}g3 does not distinguish equal from
     unipotent-unequal: both give (1,2) when they occur.
Random exact-rational block model checking:
 (c) C_{2,k}C_{1,k}^{-1} = M X_k g_k X_k^{-1} contains no h;
     C_{i,4}C_{i,3}^{-1} = (R_i A4 B_i L3) h (R_i A3 B_i L3)^{-1};
     det of k-ratio = det(R_iA4B_iL3)/det(R_iA3B_iL3) * det h;
     i-double-ratio of k-ratio dets = det g4/det g3 (h and M cancel).
Rational claim-205 unequal model: g4^{-1}g3 = [[0,-1],[1,2]].
"""
import itertools, random
from fractions import Fraction as F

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
    vs=[v for v in itertools.product(range(q),repeat=3) if v!=(0,0,0) and dot(n,v,q)==0]
    for a in vs:
        for b in vs:
            cr=tuple((a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])%q for i in range(3))
            if cr!=(0,0,0): return [a,b]
def mm(A,B,q): return [[sum(A[i][k]*B[k][j] for k in range(len(B)))%q for j in range(len(B[0]))] for i in range(len(A))]
def inv2(M,q):
    d=(M[0][0]*M[1][1]-M[0][1]*M[1][0])%q; di=pow(d,-1,q)
    return [[M[1][1]*di%q,-M[0][1]*di%q],[-M[1][0]*di%q,M[0][0]*di%q]]
def det2(M,q): return (M[0][0]*M[1][1]-M[0][1]*M[1][0])%q

for q in (2,3,5):
    P=proj(q); W3n=(0,0,1); W4n=(0,1,0)
    planes=[n for n in P if n not in (W3n,W4n)]
    k3s=[p for p in P if p[1]==0 and p[2]!=0]
    k4s=[p for p in P if p[2]==0 and p[1]!=0]
    n_eq=n_uneq_det1=n_uneq_detne=0
    for Q1 in planes:
        B1=[[c[i] for c in plane_basis(Q1,q)] for i in range(3)]
        for Q2 in planes:
            B2=[[c[i] for c in plane_basis(Q2,q)] for i in range(3)]
            for ell3 in k3s:
                if dot(Q1,ell3,q)==0 or dot(Q2,ell3,q)==0: continue
                A3=plane_basis(ell3,q)
                g3=mm(inv2(mm(A3,B1,q),q),mm(A3,B2,q),q)
                for ell4 in k4s:
                    if dot(Q1,ell4,q)==0 or dot(Q2,ell4,q)==0: continue
                    A4=plane_basis(ell4,q)
                    g4=mm(inv2(mm(A4,B1,q),q),mm(A4,B2,q),q)
                    U=mm(inv2(g4,q),g3,q)          # g4^{-1} g3
                    r=det2(U,q); tr=(U[0][0]+U[1][1])%q
                    assert r==det2(g3,q)*pow(det2(g4,q),-1,q)%q
                    if Q1==Q2:
                        n_eq+=1
                        assert g3==g4 and r==1 and tr==2%q and U==[[1,0],[0,1]]
                    else:
                        assert g3!=g4
                        # eigenvalue 1 always (claim-206): det(U-I)=0, tr=1+r
                        assert tr==(1+r)%q
                        if r==1:
                            n_uneq_det1+=1
                            assert tr==2%q and U!=[[1,0],[0,1]]
                            V=[[(U[i][j]-(1 if i==j else 0))%q for j in range(2)] for i in range(2)]
                            assert mm(V,V,q)==[[0,0],[0,0]] and det2(V,q)==0 and any(any(row) for row in V)
                        else:
                            n_uneq_detne+=1
    print(f"q={q} equal={n_eq} unequal_det1_unipotent={n_uneq_det1} unequal_detne1={n_uneq_detne}")
    assert n_eq>0 and n_uneq_det1>0
    if q>2: assert n_uneq_detne>0

# rational model from claim-205/206
g3=[[F(-1),F(0)],[F(-1),F(-2)]]; g4=[[F(-2),F(-1)],[F(0),F(-1)]]
def mmF(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def invF(M):
    d=M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return [[M[1][1]/d,-M[0][1]/d],[-M[1][0]/d,M[0][0]/d]]
U=mmF(invF(g4),g3)
assert U==[[F(0),F(-1)],[F(1),F(2)]], U
assert U[0][0]+U[1][1]==2 and U[0][0]*U[1][1]-U[0][1]*U[1][0]==1
print("rational model g4^-1 g3 =", [[str(x) for x in row] for row in U], "trace 2 det 1 unipotent")

# random rational block model for h placement
rng=random.Random(207)
def rand_inv(n):
    while True:
        M=[[F(rng.randint(-3,3)) for _ in range(n)] for _ in range(n)]
        if n==2 and M[0][0]*M[1][1]-M[0][1]*M[1][0]!=0: return M
        if n==3:
            d=(M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
               +M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
            if d!=0: return M
def detF(M):
    if len(M)==2: return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
            +M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
def inv3(M):
    # adjugate
    cof=[[((-1)**(i+j))*(M[(i+1)%3][(j+1)%3]*M[(i+2)%3][(j+2)%3]-M[(i+1)%3][(j+2)%3]*M[(i+2)%3][(j+1)%3])
          for j in range(3)] for i in range(3)]
    d=detF(M)
    return [[cof[j][i]/d for j in range(3)] for i in range(3)]
def neg(M): return [[-x for x in row] for row in M]
for trial in range(200):
    # P=Q^2, Y=Q^3, block=Q^2. B1|P, B2|P: 3x2; A3,A4: 2x3 rank2;
    # R1:2x2, R2=M R1; L3:2x2 (block->P), L4=L3 h.
    B1=[[F(rng.randint(-3,3)) for _ in range(2)] for _ in range(3)]
    # choose g3,g4 then A_k with A_k B2 = A_k B1 g_k is automatic if we
    # instead define B2 from B1 and a defect; simpler: pick A_k, B1, B2
    # generic and define g_k by formula; need A_k B_i invertible.
    A={}; B={1:B1,2:[[F(rng.randint(-3,3)) for _ in range(2)] for _ in range(3)]}
    ok=True
    for k in (3,4):
        A[k]=[[F(rng.randint(-3,3)) for _ in range(2)] for _ in range(3)]  # placeholder shape fix below
        A[k]=[[F(rng.randint(-3,3)) for _ in range(3)] for _ in range(2)]
        for i in (1,2):
            if detF(mmF(A[k],B[i]))==0: ok=False
    if not ok: continue
    g={k:mmF(invF(mmF(A[k],B[1])),mmF(A[k],B[2])) for k in (3,4)}
    R1=rand_inv(2); M=rand_inv(2); R={1:R1,2:mmF(M,R1)}
    L3=rand_inv(2); h=rand_inv(2); L={3:L3,4:mmF(L3,h)}
    C={(i,k):neg(mmF(mmF(R[i],mmF(A[k],B[i])),L[k])) for i in (1,2) for k in (3,4)}
    for k in (3,4):
        Xk=mmF(R1,mmF(A[k],B[1]))
        lhs=mmF(C[(2,k)],invF(C[(1,k)]))
        rhs=mmF(M,mmF(Xk,mmF(g[k],invF(Xk))))
        assert lhs==rhs
        assert detF(lhs)==detF(M)*detF(g[k])
    kdet={}
    for i in (1,2):
        lhs=mmF(C[(i,4)],invF(C[(i,3)]))
        Ti=mmF(R[i],mmF(A[4],B[i])); Si=mmF(R[i],mmF(A[3],B[i]))
        # C_{i,4} = -(R_i A4 B_i) L3 h ; C_{i,3} = -(R_i A3 B_i) L3
        rhs=mmF(mmF(Ti,L3),mmF(h,invF(mmF(Si,L3))))
        assert lhs==rhs
        kdet[i]=detF(lhs)
        assert kdet[i]==detF(Ti)/detF(Si)*detF(h)
    assert kdet[2]/kdet[1]==detF(g[4])/detF(g[3])
print("random rational block model: h placement + det formulas + double ratio OK (200 trials, valid subset)")
print("ALL PASS")
