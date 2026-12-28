"""Exact certificate for the five-parameter family. Python 3 + SymPy, no -O."""
import sympy as s
from itertools import product
assert __debug__
p,q,r,u,v=s.symbols('p q r u v')
x,y,z=s.eye(3).columnspace()
o=0*x
M=s.Matrix.hstack
d,a,b,c,e=2*y-x+z,y+z,x+z,y+2*z,x+3*z
D=[d,a,b,c,e]
A=[s.eye(3),M(o,4*d,e),M(3*d,o,-c),M(o,d,2*b),M(d,o,-4*a)]
scale=s.symbols('scale')
B=[M(scale*x+p*y,q*x+r*y,u*x+v*y),M(o,a,y-a),M(b,o,x),M(2*c,o,y-2*c),M(o,2*e,x-4*e)]
L=[M(x,y),M(y,z),M(x,z+y),M(x,z+2*y),M(y,z+x)]
T=[M(u*v*l,r) for u,v,l,r in zip(A,B,L,D)]
assert [s.factor(m.det()) for m in T]==[scale*r-p*q,-8,6,16,-48]
C=[l*m.inv()[:2,:] for l,m in zip(L,T)]
for i in range(5):
 for j in range(5):
    assert (C[j]*A[i]*B[j]*L[i]-(L[i] if i==j else s.zeros(3,2))).applyfunc(s.cancel).is_zero_matrix,(i,j)
print('5-parameter family PASS',flush=True)
assert M(B[1]*L[3][:,1],B[2]*L[4][:,1])==M(2*y+z,2*x+z)
# RESIDUAL
W=s.Matrix(3,3,s.symbols('w:9'))
R=s.Matrix(1,3,s.symbols('h:3'))
F=s.Matrix.vstack(*[(R*A[i]*W*L[i]).T for i in range(5)]).jacobian(list(W))
i,j,k=R
det=[F.extract([j for j in range(10) if i!=j],range(9)).det(method='domain-ge') for i in range(10)]
assert s.expand(det[0]-3*(R*d)[0]**5*(3*i+k)*(7*i+5*k)*(5*j+4*k)*(11*j+10*k))==0
pts=set()
w=s.symbols('w')
for l in [3*i+k,7*i+5*k,5*j+4*k,11*j+10*k]:
    g,h=s.Matrix([l]).jacobian(list(R)).nullspace()
    z1=g+w*h
    gcd=s.gcd_list([m.subs(dict(zip(R,z1))) for m in det])
    assert sum(n for f,n in s.factor_list(gcd,w)[1] if s.degree(f,w)==1)==s.degree(gcd,w)
    for z2 in [h]+[z1.subs(w,r0) for r0 in s.solve(gcd,w)]:
        if (z2.T*d)[0]!=0 and F.subs(dict(zip(R,z2))).rank()<9:pts.add(tuple(z2/next(v0 for v0 in z2 if v0)))
points=[(0,1,0),(1,0,0),(5,4,-5),(121,130,-143),(25,28,-35),
        (55,70,-77),(125,182,-175),(11,30,-33),(1,6,-3)]
assert pts=={tuple(s.Matrix(pt)/next(n for n in pt if n)) for pt in points}
def primitive(col):
    m=col*s.ilcm(*[s.denom(t) for t in col])
    return m/s.igcd(*m)
kernels={h:[primitive(col).reshape(3,3) for col in F.subs(dict(zip(R,pt))).nullspace()]
         for h,pt in enumerate(points,1)}
assert [len(vs) for vs in kernels.values()]==[2,2,1,1,1,1,1,1,1]
def phi(W):return 2*W[1,1]+W[1,2]
def psi(W):return sum(W[0,:])
support=[]
for f in (phi,psi):
    support.append({h for h in kernels if any(f(w) for w in kernels[h])})
assert support==[{5,6,7},{4,6,8}]
print('support',support)
def vec(U):return U.reshape(9,1)
def slice_matrix(f):
    out=s.zeros(9,3)
    for i,j,k in product(range(3),repeat=3):
        out[3*i+j,k]+=d[i]*f(s.eye(3)[:,j]*s.eye(3)[k,:])
    for i in range(5):
        out-=f(B[i])*vec(A[i])*(C[i]*d).T
    return out.applyfunc(s.cancel)
assert (C[0]*d).applyfunc(s.cancel)==s.zeros(3,1)
H,I=map(slice_matrix,(phi,psi))
assert H.rank()==I.rank()==3
assert M(H,I).rank()==5
zz=vec(z*z.T)
assert M(H,zz).rank()==M(I,zz).rank()==3
for h in [4,5,7]:
    assert points[h-1][2]!=0
rows=s.Matrix.vstack(*(kernels[h][0][2,:] for h in [4,5,7]))
assert rows.rank()==3
print('2H, 3I, obstruction rows',2*H,3*I,rows)
# Recompute the two slices from the 729 coefficients at the representative.
rep={scale:1,p:0,q:0,r:1,u:0,v:0}
assert B[0].subs(rep)==s.diag(1,1,0)
assert C[0].subs(rep)*d==s.zeros(3,1)
for f,answer in [(phi,H),(psi,I)]:
    test=s.zeros(9,3)
    for i,j,k,l,m,n in product(range(3),repeat=6):
        coef=int(j==k and l==m and n==i)-sum(A[t][i,j]*B[t][k,l].subs(rep)*C[t][m,n].subs(rep) for t in range(5))
        test[3*i+j,m]+=coef*d[n]*f(s.eye(3)[:,k]*s.eye(3)[l,:])
    assert test==answer
patterns=[v0 for v0 in product(range(3),range(3),*([range(2)]*7)) if 7<=sum(v0)<=10]
forced=[m for m in patterns if all(m[h-1] for h in support[0]|support[1])]
print('capacity counts before/after two rank tests:',len(patterns),len(forced))
print('PASS: representative and whole family')
