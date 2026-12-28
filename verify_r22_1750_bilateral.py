"""Exact nonvanishing certificates, Python 3, numpy + sympy. Run without -O."""
from itertools import combinations
import numpy as np
import sympy as S
assert __debug__
P=307
assert S.isprime(P)
def inv(x):return pow(int(x),-1,P)
def ker(M):
 M=M.copy()%P
 j=0;pc=[]
 for i in range(M.shape[1]):
    nz=np.flatnonzero(M[j:,i])
    if not len(nz):continue
    M[[j,j+nz[0]]]=M[[j+nz[0],j]]
    v=M[j]*inv(M[j,i])%P
    M=(M-M[:,i,None]*v)%P;M[j]=v
    j+=1;pc.append(i)
 f=sorted(set(range(M.shape[1]))-set(pc))
 H=np.eye(M.shape[1],dtype=int)[:,f];H[pc]=-M[:j,f]
 return H.T%P
def local(data):
 typ,k,m,n,l,h,a,b,c,d=map(S.Integer,data)
 x,y,z=[S.eye(3)[:,i] for i in range(3)]
 o=0*x;M=S.Matrix.hstack
 A=[M(m*z+a*y,o,y),M(n*z+b*x,o,x),M(x+y,x+y,k*x+y),M(o,l*z+c*y,y),M(o,h*z+d*x,x)]
 if typ==2:
    t=-c
    J=M(t*x-b*(y+t*z),t*x-a*(y+t*z),o)
 else:
    r=-1/b;s=-1/c;u=1/a+r;v=1/c-1/d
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
 print('Form',typ)
 local(data)
 assert all(v%P for v in [k,k-1,m,n,l,h,a,b,c,d,a-b,m-n,l-h])
 if typ==2: assert c==d
 else:
    assert all(v%P for v in [c-d,inv(a)-inv(b),inv(c)-inv(d),
                              inv(a)-inv(b)-inv(c)+inv(d)])
 p,q,w,T=S.symbols('p q w T')
 def forms(p,q,w):
    A=(a*q+m*w)%P if not isinstance(w,S.Basic) else a*q+m*w
    B=b*p+n*w; C=c*q+l*w; D=d*p+h*w
    return [(p+q)*(p*C+q*B)-(k*p+q)*B*C,
            (p+q)*(p*A+q*D)-(k*p+q)*A*D,p*A-q*B,p*C-q*D]
 polys=[S.Poly(f,p,q,w,modulus=P) for f in forms(p,q,w)]
 for f,g in combinations(polys,2): assert f.gcd(g).total_degree()==0
 Q,W=np.indices((P,P),dtype=np.int64)
 vals=[v%P for v in forms(1,Q,W)]
 cand={}
 counts=[]
 for i,j in combinations(range(4),2):
    pts=[(1,int(t),int(s)) for t,s in zip(*np.where((vals[i]==0)&(vals[j]==0))) if t]
    counts.append(len(pts))
    for pt in pts:
        assert pt not in cand
        cand[pt]=(i,j)
        assert [v for v,f in enumerate(polys) if not f(*pt)]==[i,j]
        df,dg=([int(polys[r].diff(t)(*pt)) for t in (q,w)] for r in (i,j))
        assert (df[0]*dg[1]-df[1]*dg[0])%P
 assert counts==[5,3,3,3,3,1]
 print('transverse off-axis intersections',counts)
 # add the eight exceptional points
 for t,u,v,z in [(b,n,c,l),(d,h,a,m)]:
    for pt in [(1,P-1,-t*inv(u)%P),(1,P-1,v*inv(z)%P),(1,t*z*inv(u*v)%P,-t*inv(u)%P)]:
        cand[pt]=None
 for t,u,v,z in [(b,n,a,m),(d,h,c,l)]:cand[1,t*z*inv(u*v)%P,-t*inv(u)%P]=None
 assert len(cand)==26
 def right(pt):
    i,j,s=pt
    A=a*j+m*s;B=b*i+n*s;C=c*j+l*s;D=d*i+h*s
    R=np.array([[A,0,j],[B,0,i],[i+j,i+j,k*i+j],[0,C,j],[0,D,i]])%P
    x,y,z=np.eye(3,dtype=int)
    N=np.vstack([np.kron(r,v) for r,vs in zip(R,[(y,z),(x,z),(x,y),(x,x+y+z),(y,x+y+z)]) for v in vs])
    return ker(N)
 axes=[len(right(tuple(pt))) for pt in np.eye(3,dtype=int)]
 assert axes==[3]*3
 print('axis dimensions',axes)
 ell=S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)])
 row=S.Matrix([[k*T*T,1,k*T]])
 res=[]
 for pt,ids in cand.items():
    K=right(pt)
    assert len(K)==1
    f=S.Poly((row*S.Matrix(K[0].reshape(3,3))*ell)[0],T,modulus=P)
    assert not f.is_zero
    if ids is None:
        for root in [0,1,inv(k)]:
            while not f.eval(root):f=f.exquo(S.Poly(T-root,T,modulus=P))
        assert f.degree()==0
        continue
    for i,root in [(3,0),(0,inv(k)),(1,1)]:
        if i not in ids:f=f.exquo(S.Poly(T-root,T,modulus=P))
    assert f.degree()==2
    res.append(f)
 assert len(res)==18
 for f,g in combinations(res,2):assert f.gcd(g).degree()==0
 print('26 one-dimensional kernels; 153 pairwise coprime tests OK')
 rr=np.array(list(cand))
 largest=0;forced=set()
 for i,j in combinations(range(26),2):
    line=np.cross(rr[i],rr[j])%P
    hit=tuple(np.where(rr@line%P==0)[0])
    if len(hit)>=6:
        assert typ==2 and len(hit)==6
        for t in hit:
            pt=tuple(map(int,rr[t]))
            assert pt[2] and (l*pt[0]-h*pt[1])%P==0
            if cand[pt] is None:
                assert pt==(1,d*l*inv(h*c)%P,-d*inv(h)%P)
            else:assert 3 in cand[pt]
        forced.add(hit)
    else:largest=max(largest,len(hit))
 assert len(forced)==(typ==2)
 print('six-point lines through axis 3',len(forced),'other lines max',largest)
verify([2,293,1,73,184,253,45,33,217,217])
verify([3,296,1,158,258,303,100,226,185,7])
print("PASS")
