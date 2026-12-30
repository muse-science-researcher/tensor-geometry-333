# Independent check of thread 8336 >>311 points. Exact/modular arithmetic.
import random
n=29; s1=sum(range(1,30)); s2=sum(i*i for i in range(1,30))
assert (s1,s2,n*s2-s1*s1)==(435,8555,58870); print("det=58870 PASS")
P=1000003
def rank_mod(M):
    M=[row[:] for row in M]; r=0; rows=len(M); cols=len(M[0]) if rows else 0
    for c in range(cols):
        piv=next((i for i in range(r,rows) if M[i][c]%P),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]; inv=pow(M[r][c],-1,P); M[r]=[x*inv%P for x in M[r]]
        for i in range(rows):
            if i!=r and M[i][c]%P:
                f=M[i][c]; M[i]=[(a-f*b)%P for a,b in zip(M[i],M[r])]
        r+=1
    return r
def matmul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B)))%P for j in range(len(B[0]))] for i in range(len(A))]
random.seed(7)
for (N,delta) in [(28,1),(29,2)]:
    V=[[random.randint(0,9) for _ in range(delta)] for _ in range(N)]
    Vt=[[V[i][j] for i in range(N)] for j in range(delta)]
    G=matmul(Vt,V)
    # inverse of G mod P (delta<=2)
    if delta==1: Gi=[[pow(G[0][0],-1,P)]]
    else:
        det=(G[0][0]*G[1][1]-G[0][1]*G[1][0])%P; di=pow(det,-1,P)
        Gi=[[G[1][1]*di%P,-G[0][1]*di%P],[-G[1][0]*di%P,G[0][0]*di%P]]
    D=matmul(matmul(V,Gi),Vt)
    assert matmul(D,D)==D and rank_mod(D)==delta and sum(D[i][i] for i in range(N))%P==delta
    for _ in range(300):
        idx=list(range(N)); random.shuffle(idx); k=random.randint(1,N-1); S,J=idx[:k],idx[k:]
        assert rank_mod([[D[i][j] for j in J] for i in S])<=delta
        assert rank_mod([[D[i][j] for j in S] for i in J])<=delta
    # factorisation: Pmat=I-D symmetric idempotent rank N-delta; J=basis cols, H=(J^T J)^-1 J^T checked via HJ=I on chosen rows? Use generic: columns of Pmat, take pivot rows
    Pm=[[( (1 if i==j else 0)-D[i][j])%P for j in range(N)] for i in range(N)]
    assert matmul(Pm,Pm)==Pm and rank_mod(Pm)==N-delta
print("idempotent rank/trace + 600 random submatrix deficit bounds (mod 1000003): PASS")
# factorisation existence is linear algebra: col basis J (N x N-delta), H any left inverse with ker H = col(Delta) complement; verify on small analogue N=6,delta=2 exact mod P
N,delta=6,2
V=[[1,i+1] for i in range(N)]; Vt=[[V[i][j] for i in range(N)] for j in range(delta)]; G=matmul(Vt,V)
det=(G[0][0]*G[1][1]-G[0][1]*G[1][0])%P; di=pow(det,-1,P)
Gi=[[G[1][1]*di%P,-G[0][1]*di%P],[-G[1][0]*di%P,G[0][0]*di%P]]
D=matmul(matmul(V,Gi),Vt); Pm=[[( (1 if i==j else 0)-D[i][j])%P for j in range(N)] for i in range(N)]
# J = first N-delta independent columns of Pm via greedy rank
cols=[]; 
for j in range(N):
    trial=cols+[j]
    if rank_mod([[Pm[i][c] for c in trial] for i in range(N)])==len(trial): cols=trial
    if len(cols)==N-delta: break
Jm=[[Pm[i][c] for c in cols] for i in range(N)]
Jt=[[Jm[i][j] for i in range(N)] for j in range(N-delta)]
# H=(Jt J)^-1 Jt via Gauss-Jordan inverse
A=matmul(Jt,Jm); m=N-delta
aug=[A[i]+[1 if i==j else 0 for j in range(m)] for i in range(m)]
for c in range(m):
    piv=next(i for i in range(c,m) if aug[i][c]%P); aug[c],aug[piv]=aug[piv],aug[c]
    inv=pow(aug[c][c],-1,P); aug[c]=[x*inv%P for x in aug[c]]
    for i in range(m):
        if i!=c and aug[i][c]%P:
            f=aug[i][c]; aug[i]=[(a-f*b)%P for a,b in zip(aug[i],aug[c])]
Ai=[row[m:] for row in aug]; H=matmul(Ai,Jt)
assert matmul(H,Jm)==[[1 if i==j else 0 for j in range(m)] for i in range(m)]
assert matmul(Jm,H)==Pm
print("factorisation I-Delta=JH with HJ=I (small analogue, mod p): PASS")
for mask in range(32):
    v=[bool(mask>>i&1) for i in range(5)]
    if not any(v): continue
    jumps=[i for i in range(5) if not any(v[j] for j in range(5) if j!=i)]
    assert len(jumps)<=1
print("jump at most one of five: PASS")
print("ALL PASS")
