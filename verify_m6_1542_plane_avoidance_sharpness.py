from fractions import Fraction
from itertools import product

# >>329 counting: planes in F_q^3 via normals (projective points)
def planes(q):
    pts=set()
    for v in product(range(q),repeat=3):
        if v==(0,0,0): continue
        # normalize first nonzero to 1
        for x in v:
            if x:
                inv=pow(x,-1,q); pts.add(tuple((y*inv)%q for y in v)); break
    return pts
for q in (2,3,5,7):
    P=planes(q); assert len(P)==q*q+q+1,(q,len(P))
    W=[(0,0,1),(0,1,0)]
    choices=[p for p in P if p not in W]
    assert len(choices)==q*q+q-1
    pairs=[(a,b) for a in choices for b in choices]
    assert len(pairs)==(q*q+q-1)**2
    assert sum(1 for a,b in pairs if a==b)==q*q+q-1
    print(f"q={q} planes={len(P)} choices={len(choices)} pairs={len(pairs)} equal={q*q+q-1}")

# Explicit rational realisation of ALL plane-level conditions, Q1=Q2 and Q1!=Q2.
# B_s|_P : 3x2 columns span plane; A_s : 3x3 rank2, kernel line.
def matmul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def rank(M):
    M=[[Fraction(x) for x in r] for r in M]; r=0
    for c in range(len(M[0])):
        piv=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]; pv=M[r][c]; M[r]=[x/pv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
def cross_mat(v):  # [v]_x, kernel span(v), rank 2 for v!=0
    x,y,z=v; return [[0,-z,y],[z,0,-x],[-y,x,0]]
# W3=span(e1,e2) normal e3; W4=span(e1,e3) normal e2; Q1=span(e2,e3) normal e1
B={3:[[1,0],[0,1],[0,0]],4:[[1,0],[0,0],[0,1]],1:[[0,0],[1,0],[0,1]]}
A={3:cross_mat((1,0,1)),4:cross_mat((1,1,0))}  # ker A3 in W4, ker A4 in W3
for label,B2 in [("Q1=Q2",B[1]),("Q1!=Q2",[[1,1],[-1,0],[0,-1]])]:
    Bs=dict(B); Bs[2]=B2
    # diagonal: A_k injective on W_k ; within-U: A_s rank<=1 on W_k (s!=k)
    assert rank(matmul(A[3],Bs[3]))==2 and rank(matmul(A[4],Bs[4]))==2
    assert rank(matmul(A[3],Bs[4]))==1 and rank(matmul(A[4],Bs[3]))==1
    # cross: A_k injective on Q_i for all i in T={1,2}, k in U={3,4}
    for i in (1,2):
        for k in (3,4):
            assert rank(matmul(A[k],Bs[i]))==2,(label,i,k)
    # planes: normals via cross of columns
    def normal(M):
        a=[M[r][0] for r in range(3)]; b=[M[r][1] for r in range(3)]
        return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    n={s:normal(Bs[s]) for s in Bs}
    def parallel(u,v): return all(u[i]*v[j]==u[j]*v[i] for i in range(3) for j in range(3))
    assert not parallel(n[3],n[4])
    for i in (1,2):
        for k in (3,4): assert not parallel(n[i],n[k])
    print(label,"normals",n,"Q1=Q2:",parallel(n[1],n[2]),
          "ranks A3B:",[rank(matmul(A[3],Bs[s])) for s in (1,2,3,4)],
          "A4B:",[rank(matmul(A[4],Bs[s])) for s in (1,2,3,4)])
print("ALL PASS")
