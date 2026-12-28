"""claim-170 certificates: boundary stratum (exactly one of X,Y,Z zero),
normal form III, over F_61. Adapted from verify_r22_1750_bilateral.py."""
from itertools import combinations
import numpy as np, sympy as S
assert __debug__
P=61; assert S.isprime(P)
def inv(x): return pow(int(x)%P,-1,P)
def ker(M):
 M=M.copy()%P; j=0; pc=[]
 for i in range(M.shape[1]):
    nz=np.flatnonzero(M[j:,i])
    if not len(nz): continue
    M[[j,j+nz[0]]]=M[[j+nz[0],j]]; v=M[j]*inv(M[j,i])%P
    M=(M-M[:,i,None]*v)%P; M[j]=v; j+=1; pc.append(i)
 f=sorted(set(range(M.shape[1]))-set(pc))
 H=np.eye(M.shape[1],dtype=int)[:,f]; H[pc]=-M[:j,f]; return H.T%P
def local(data):
 typ,k,m,n,l,h,a,b,c,d=map(S.Integer,data)
 x,y,z=[S.eye(3)[:,i] for i in range(3)]; o=0*x; M=S.Matrix.hstack
 A=[M(m*z+a*y,o,y),M(n*z+b*x,o,x),M(x+y,x+y,k*x+y),M(o,l*z+c*y,y),M(o,h*z+d*x,x)]
 r=-1/b; s=-1/c; u=1/a+r; v=1/c-1/d
 J=M(r*x+s*y+z,(u-r)*x-(v+s)*y-z,v*y)
 B=[M(o,x-z,z),M(k*x-z,o,z),J,M(z-y,o,y),M(o,z-k*y,k*y)]
 L=[M(y,z),M(x,z),M(x,y),M(x,x+y+z),M(y,x+y+z)]
 C=[f*M(g*j*f,d0).inv()[:2,:] for g,j,f,d0 in zip(A,B,L,[x,y,z,x,y])]
 for i in range(5):
  for j in range(5):
   assert C[j]*A[i]*B[j]*C[i]==(C[i] if i==j else S.zeros(3))
 print('rational local CAB 25/25')
def verify(data):
 typ,k,m,n,l,h,a,b,c,d=data
 X=(l*n-m*h)%P; Y=(h*(a-b)-n*(c-d))%P; Z=(l*(a-b)-m*(c-d))%P
 print('data',data,'XYZ mod61',X,Y,Z)
 assert sorted([X==0,Y==0,Z==0])==[False,False,True]
 local(data)
 assert all(v%P for v in [k,k-1,m,n,l,h,a,b,c,d,a-b,c-d])
 assert (inv(a)-inv(b)-inv(c)+inv(d))%P
 p,q,w,T=S.symbols('p q w T')
 A=a*q+m*w; B=b*p+n*w; C=c*q+l*w; D=d*p+h*w
 forms=[(p+q)*(p*C+q*B)-(k*p+q)*B*C,(p+q)*(p*A+q*D)-(k*p+q)*A*D,p*A-q*B,p*C-q*D]
 polys=[S.Poly(f,p,q,w,modulus=P) for f in forms]
 for f,g in combinations(polys,2): assert f.gcd(g).total_degree()==0
 Q,W=np.indices((P,P),dtype=np.int64)
 A1=(a*Q+m*W)%P; B1=(b+n*W)%P; C1=(c*Q+l*W)%P; D1=(d+h*W)%P
 vals=[((1+Q)*(C1+Q*B1)-(k+Q)*B1*C1)%P,((1+Q)*(A1+Q*D1)-(k+Q)*A1*D1)%P,(A1-Q*B1)%P,(C1-Q*D1)%P]
 cand={}; counts=[]
 for i,j in combinations(range(4),2):
  pts=[(1,int(t),int(s)) for t,s in zip(*np.where((vals[i]==0)&(vals[j]==0))) if t]
  counts.append(len(pts))
  for pt in pts:
   assert pt not in cand; cand[pt]=(i,j)
   assert [v for v,f in enumerate(polys) if not f(*pt)]==[i,j]
   df=[int(polys[i].diff(t)(*pt)) for t in (q,w)]; dg=[int(polys[j].diff(t)(*pt)) for t in (q,w)]
   assert (df[0]*dg[1]-df[1]*dg[0])%P
 assert counts==[5,3,3,3,3,0],counts
 print('transverse off-axis intersections',counts)
 for t,u,v,z in [(b,n,c,l),(d,h,a,m)]:
  for pt in [(1,P-1,-t*inv(u)%P),(1,P-1,v*inv(z)%P),(1,t*z*inv(u*v)%P,-t*inv(u)%P)]:
   cand.setdefault(pt,None)
 for t,u,v,z in [(b,n,a,m),(d,h,c,l)]:
  pt=(1,t*z*inv(u*v)%P,-t*inv(u)%P); cand.setdefault(pt,None)
 assert len(cand)==24,len(cand); print('distinct candidates',len(cand))
 def right(pt):
  i,j,s=pt; A=a*j+m*s; B=b*i+n*s; C=c*j+l*s; D=d*i+h*s
  R=np.array([[A,0,j],[B,0,i],[i+j,i+j,k*i+j],[0,C,j],[0,D,i]])%P
  x,y,z=np.eye(3,dtype=int)
  N=np.vstack([np.kron(r,v) for r,vs in zip(R,[(y,z),(x,z),(x,y),(x,x+y+z),(y,x+y+z)]) for v in vs])
  return ker(N)
 axes=[len(right(tuple(pt))) for pt in np.eye(3,dtype=int)]
 assert axes==[3]*3; print('axis dimensions',axes)
 ell=S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)]); row=S.Matrix([[k*T*T,1,k*T]]); res=[]
 for pt,ids in cand.items():
  K=right(pt); assert len(K)==1
  f=S.Poly((row*S.Matrix(K[0].reshape(3,3))*ell)[0],T,modulus=P); assert not f.is_zero
  if ids is None:
   for root in [0,1,inv(k)]:
    while not f.eval(root): f=f.exquo(S.Poly(T-root,T,modulus=P))
   assert f.degree()==0; continue
  for i,root in [(3,0),(0,inv(k)),(1,1)]:
   if i not in ids: f=f.exquo(S.Poly(T-root,T,modulus=P))
  assert f.degree()==2; res.append(f)
 assert len(res)==17
 for f,g in combinations(res,2): assert f.gcd(g).degree()==0
 print('one-dimensional kernels at all distinct candidates; 136 pairwise coprime tests OK')
 rr=np.array(list(cand)); largest=0; largest_noe3=0
 for i,j in combinations(range(len(rr)),2):
  line=np.cross(rr[i],rr[j])%P; hit=np.where(rr@line%P==0)[0]
  largest=max(largest,len(hit))
  if line[2]%P: largest_noe3=max(largest_noe3,len(hit))
 print('max collinear',largest,'max collinear on line not through e3',largest_noe3)
 assert largest_noe3<=5
verify([3,16,13,23,39,8,19,26,53,50])  # X=0, Y,Z != 0 mod 61
print('PASS')
