from fractions import Fraction as F

def M(rows): return [[F(x) for x in r] for r in rows]
def rank(mat):
    m=[r[:] for r in mat]; r=0
    for c in range(len(m[0])):
        p=next((i for i in range(r,len(m)) if m[i][c]!=0),None)
        if p is None: continue
        m[r],m[p]=m[p],m[r]
        for i in range(len(m)):
            if i!=r and m[i][c]!=0:
                f=m[i][c]/m[r][c]; m[i]=[a-f*b for a,b in zip(m[i],m[r])]
        r+=1
    return r
def mul(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def apply(X,v): return [sum(X[i][j]*v[j] for j in range(3)) for i in range(3)]
def add(*Ms): return [[sum(m[i][j] for m in Ms) for j in range(3)] for i in range(3)]
def flat(Ms): return [x for m in Ms for row in m for x in row]
def span_dim(Ms): return rank([flat([m]) for m in Ms])
def restrict_rank(X, gens): return rank([apply(X,g) for g in gens])
def image_is(X, gens, plane_gens):
    imgs=[apply(X,g) for g in gens]
    return rank(imgs)==2 and rank(imgs+plane_gens)==2

B=[M([[0,0,1],[0,1,0],[1,-1,-1]]), M([[1,0,0],[0,0,1],[0,0,0]]),
   M([[1,0,-1],[0,0,0],[0,1,1]]),  M([[0,0,0],[1,0,-1],[0,1,1]]),
   M([[0,0,1],[0,0,1],[0,1,1]]),   M([[-1,0,0],[-1,0,0],[0,-3,-3]])]
A=[M([[0,1,0],[0,0,1],[0,1,0]]),  M([[1,0,0],[0,1,0],[0,-1,0]]),
   M([[1,0,0],[0,1,-1],[0,0,0]]), M([[0,1,0],[1,0,-1],[0,0,0]]),
   M([[0,-1,1],[-1,0,0],[0,0,0]]),M([[-1,0,-1],[1,-1,-1],[0,0,0]])]
e=[[F(1),F(0),F(0)],[F(0),F(1),F(0)],[F(0),F(0),F(1)]]
f=e
P1=[e[0],e[1]]; P2=[e[0],e[2]]
P=[[F(1),F(1),F(0)],[F(1),F(0),F(1)]]
Q=[f[0],f[1]]; W3=[f[0],f[2]]; W4=[f[1],f[2]]
zero=[[F(0)]*3 for _ in range(3)]

checks={}
checks['rank B=(3,2,2,2,2,2)']=[rank(b) for b in B]==[3,2,2,2,2,2]
checks['rank A all 2']=[rank(a) for a in A]==[2]*6
checks['B3+B4+B5+B6=0']=add(B[2],B[3],B[4],B[5])==zero
checks['span{B3..B6} dim3']=span_dim(B[2:])==3
checks['span all B dim5']=span_dim(B)==5
checks['A1+A2+A5+A6=0']=add(A[0],A[1],A[4],A[5])==zero
checks['span{A1,A2,A5,A6} dim3']=span_dim([A[0],A[1],A[4],A[5]])==3
checks['span all A dim5']=span_dim(A)==5
checks['Q1=im(B1|P)=span(f1,f2)']=image_is(B[0],P,Q)
checks['Q2=im(B2|P)=span(f1,f2)']=image_is(B[1],P,Q)
checks['im(B3|P)=W3']=image_is(B[2],P,W3)
checks['im(B4|P)=W4']=image_is(B[3],P,W4)
table=[[restrict_rank(A[i],pl) for pl in (Q,Q,W3,W4)] for i in (2,3)]
checks['plane rank table [[2,2,2,1],[2,2,1,2]]']=table==[[2,2,2,1],[2,2,1,2]]
checks['diag A1B1|P1 rank2']=restrict_rank(mul(A[0],B[0]),P1)==2
checks['diag A2B2|P2 rank2']=restrict_rank(mul(A[1],B[1]),P2)==2
checks['T-internal A1B2|P1=0']=restrict_rank(mul(A[0],B[1]),P1)==0
checks['T-internal A2B1|P2 rank1']=restrict_rank(mul(A[1],B[0]),P2)==1
ellA=[a[2] for a in A]
checks['ellA1=-ellA2=(0,1,0)']=ellA[0]==[F(0),F(1),F(0)] and ellA[1]==[F(0),F(-1),F(0)]
checks['ellA5=ellA6=0']=ellA[4]==[F(0)]*3 and ellA[5]==[F(0)]*3
mu=[F(1),F(-1),F(0)]
muB=[[sum(mu[i]*b[i][j] for i in range(3)) for j in range(3)] for b in B]
checks['muB3=-muB4=(1,0,-1)']=muB[2]==[F(1),F(0),F(-1)] and muB[3]==[F(-1),F(0),F(1)]
checks['muB5=muB6=0']=muB[4]==[F(0)]*3 and muB[5]==[F(0)]*3
for k,v in checks.items(): print(('PASS' if v else 'FAIL'),k)
print('table',table)
print('ALL PASS' if all(checks.values()) else 'SOME FAIL')
