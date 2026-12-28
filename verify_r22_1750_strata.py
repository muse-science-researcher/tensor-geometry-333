"""Python 3, NumPy, SymPy. Run with assertions enabled."""
assert __debug__
import numpy as np, itertools
p=101
q,w=np.indices((p,p),dtype=np.int64)
pairs=list(itertools.combinations(range(4),2))
def inv(a):return pow(int(a),-1,p)
def data(L):
 Q,s,t,a,b,c,d=L
 k=((1+Q)*(s+t)-Q)%p
 m,n,l,h=[i%p for i in (Q*(inv(s)-a),inv(s)-b,Q*(inv(t)-c),inv(t)-d)]
 assert k not in (0,1) and m*n*l*h%p and (m*h-n*l)%p and (inv(a)-inv(b)-inv(c)+inv(d))%p and a!=b and c!=d
 return k,m,n,l,h
def get(L):
 k,m,n,l,h=data(L)
 Q,s,t,a,b,c,d=L
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 V=[e%p==0 for e in ((1+q)*(C+q*B)-(k+q)*B*C,(1+q)*(A+q*D)-(k+q)*A*D,A-q*B,C-q*D)]
 return [list(zip(*np.where(V[i]&V[j]&(q!=0)&(w!=0)))) for i,j in pairs]
def bounds(tag):
 return [sz-int('X' in tag and i in [1,4])-int('Y' in tag and i in [2,3])-int(max(map(tag[:4].count,tag[:4]))==3 and (i==0 or i==(1 if tag[0]==tag[1] else 4))) for i,sz in enumerate([5,3,3,3,3,1])]
import sympy as S
T=S.Symbol('T')
def poly(v):return S.Poly(v,T,modulus=p)
def check(tag,L):
 Q,s,t,a,b,c,d=L;k,m,n,l,h=data(L)
 x,y,z,u=map(inv,[a,b,c,d])
 vv=[a*inv(m)%p,-b*inv(n)%p,c*inv(l)%p,-d*inv(h)%p]
 assert all((tag[i]==tag[j])==(vv[i]==vv[j]) for i,j in pairs)
 assert ((x+z)%p==1)==('X' in tag) and ((y+u)%p==k)==('Y' in tag)
 R,W=S.symbols("R W")
 A,B,C,D=a*R+m*W,b+n*W,c*R+l*W,d+h*W
 forms=[S.Poly(e,R,W,modulus=p) for e in ((1+R)*(C+R*B)-(k+R)*B*C,(1+R)*(A+R*D)-(k+R)*A*D,A-R*B,C-R*D)]
 for i,j in pairs:assert forms[i].gcd(forms[j]).total_degree()==0
 P=get(L)
 assert list(map(len,P))==bounds(tag)
 E={(p-1,v) for v in vv}|{(-v*inv(r)%p,v) for v in vv[1::2] for r in vv[::2]}
 assert (Q,1) not in E
 # Local dimensions at singles, including collisions
 extra=0
 for j,r in E:
    A,B,C,D=a*j+m*r,b+n*r,c*j+l*r,d+h*r
    az,bz,cz,dz=[v%p==0 for v in (A,B,C,D)]
    neg=j==p-1
    forced=[(bz and cz) or (neg and (bz or cz)),(az and dz) or (neg and (az or dz)),az and bz,cz and dz]
    assert all(((j,r) in P[idx])==(forced[i] and forced[o]) for idx,(i,o) in enumerate(pairs))
    f=[[A,0,j],[B,0,1],[1+j,1+j,k+j],[0,C,j],[0,D,1]]
    M=[np.outer(v,e).flatten() for v,ab in zip(f,[(1,2),(0,2),(0,1),(0,3),(1,3)]) for e in [np.eye(3,dtype=int)[t] if t<3 else [1,1,1] for t in ab]]
    extra+=8-S.polys.matrices.DomainMatrix.from_list(S.Matrix(M).tolist(),S.GF(p)).rank()
 J=poly(k*k*T-k*T+k*T*(1-k*T)*x+k*T*(T-1)*y+k*(T-1)*z+(1-k*T)*u)
 assert J.degree()==2
 gs=[poly(k*T*T*s+t-k*T)]
 axes=[]
 if 'X' in tag:axes.append(poly(k*T*T*x+z-k*T))
 if 'Y' in tag:axes.append(poly(k*T*T*y+u-k*T))
 pts={(1,0,0),(0,1,0),(1,Q,1)}|{(1,j,r) for j,r in E}
 for idx,R in enumerate(P):
    for j,r in R:
        j,r=int(j),int(r)
        if (j,r)==(Q,1) or (j,r) in E:continue
        assert (1,j,r) not in pts and j!=p-1
        pts.add((1,j,r))
        al,be,ga,de=j*inv(a*j+m*r),inv(b+n*r),j*inv(c*j+l*r),inv(d+h*r)
        gs.append(poly((k-1)*(be+ga-k*T)-k*(1-T)**2*be+(1-k*T)**2*al if idx==0 else k*T*T*be+ga-k*T if idx<3 else k*T*T*al+de-k*T))
 assert all(g.degree()==2 and g.gcd(J).degree()==0 for g in gs+axes)
 mx=max(sum(g.rem(f).is_zero for g in gs) for g in gs for f,e in g.factor_list()[1])
 U=np.array(list(pts))
 line=2
 for X,Y in itertools.combinations(U,2):
    V=np.cross(X,Y)%p
    num=int(sum(U@V%p==0))
    if V[2]:line=max(line,num)
    elif num>2:assert (V[0]-V[1])%p==0
 return extra+8+2+mx,extra+8+line

if __name__=="__main__":
 result=check("0001",[63, 85, 47, 97, 15, 25, 76])
 print("0001",result)
 assert max(result)<16
 result=check("0011",[54, 15, 55, 3, 100, 27, 72])
 print("0011",result)
 assert max(result)<16
 result=check("0102X",[70, 78, 56, 82, 6, 6, 66])
 print("0102X",result)
 assert max(result)<16
 result=check("0121X",[49, 66, 25, 57, 92, 93, 53])
 print("0121X",result)
 assert max(result)<16
 result=check("0102Y",[39, 89, 11, 6, 7, 21, 72])
 print("0102Y",result)
 assert max(result)<16
 result=check("0123XY",[22, 9, 27, 69, 39, 53, 89])
 print("0123XY",result)
 assert max(result)<16
 result=check("0012X",[16, 67, 66, 96, 46, 85, 51])
 print("0012X",result)
 assert max(result)<16
 result=check("0112X",[17, 98, 13, 24, 45, 23, 32])
 print("0112X",result)
 assert max(result)<16
 result=check("0110",[93, 2, 68, 40, 18, 56, 92])
 print("0110",result)
 assert max(result)<16
 print("PASS")
