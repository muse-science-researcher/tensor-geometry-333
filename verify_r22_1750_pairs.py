"""Exact symbolic checks for docs/r22-1750-pairs-normal-forms.md (claim-154).
Python 3 + SymPy, without -O.
Compatibility patch: Matrix.hat() is unavailable in this SymPy, so it is
replaced by the explicit skew matrix [[0,-d2,d1],[d2,0,-d0],[-d1,d0,0]].
"""
import sympy as S
assert __debug__
M=S.Matrix.hstack
x,y,z=[S.eye(3)[:,i] for i in range(3)]
o=x*0
U,V,O=x,y,z
E=x+y+z
D=[x,y,z,x,y]
def hat(v):
    d0,d1,d2=v[0],v[1],v[2]
    return S.Matrix([[0,-d2,d1],[d2,0,-d0],[-d1,d0,0]])
L=[M(y,z),M(x,z),M(x,y),M(x,E),M(y,E)]
a,b,c,d,u,v,w=S.symbols("a b c d u v w")
N=M(v*a*U+(w-v)*O,u*b*U+(w-u)*O,u*O+(w-u)*c*V,v*O+(w-v)*d*V)
Q=a*v*(w-u)-b*u*(w-v)
R=d*u*(w-v)-c*v*(w-u)
assert S.expand(N[[0,2],:2].det()-Q)==0
assert S.expand(N[[2,1],2:].det()-R)==0
assert S.Matrix([[a,-b],[-c,d]]).det()==a*d-b*c
for p in [x,y,z,E]:
 assert N.subs(dict(zip([u,v,w],p))).rank()==2
print("quadrics and four base points OK")
k,t,m,n,l,h,a,b=S.symbols("k t m n l h a b")
rho=S.symbols("rho")
A=[M(m*z+a*y,o,y),M(n*z+b*x,o,x),M(x+y,x+y,k*x+y),M(o,l*z-t*y,y),M(o,h*z-t*x,x)]
B=[M(o,U-O,O),M(k*U-O,o,O),M(t*U-b*(V+t*O),rho*(t*U-a*(V+t*O)),o),M(O-V,o,V),M(o,O-k*V,k*V)]
def check(label,det3,sample):
    expected=[-m,k*n,det3,l,-h*k]
    for i in range(5):
        assert S.cancel(M(A[i]*B[i]*L[i],D[i]).det()-expected[i])==0
        for j in range(5):
            if i!=j:
                assert (hat(D[j])*A[i]*B[j]*L[i]).applyfunc(S.cancel)==S.zeros(3,2)
    AA,BB=([j.subs(sample) for j in mats] for mats in (A,B))
    C=[f*M(g*b0*f,d0).inv()[:2,:] for g,b0,f,d0 in zip(AA,BB,L,D)]
    for i in range(5):
        for j in range(5):
            assert C[j]*AA[i]*BB[j]*C[i]==(C[i] if i==j else S.zeros(3))
    print(label,"20 symbolic inclusions + 5 determinants, sample CAB 25/25")
sample={rho:2,k:3,m:1,n:2,l:3,h:4,t:2,a:1,b:3}
assert S.expand(B[2].det())==0
check("II",rho*t**2*(a-b)*(k-1),sample)
r,s,u,v=S.symbols('r s u v')
A[0]=M(m*z+y/(u-r),o,y)
A[1]=M(n*z-x/r,o,x)
A[3]=M(o,l*z-y/s,y)
A[4]=M(o,h*z-x/(v+s),x)
B[2]=M(r*x+s*y+z,(u-r)*x-(v+s)*y-z,v*y)
assert S.expand(B[2].det())==u*v
check("III",(k-1)*(u-v),dict(sample)|{u:3,v:2,r:1,s:1})
# curve parametrization, spanning test by coefficients of the quartics
T=S.symbols('T')
p=M(x,y,z)*S.Matrix([1-T,1-k*T,(1-T)*(1-k*T)])
g=S.Matrix([[T**2,1/k,T]])
for j in [0,1,3,4]:
    assert S.cancel((g*B[j]*p)[0])==0
W=S.kronecker_product(g.T,p).applyfunc(S.expand)
W=M(*[W.applyfunc(lambda e:e.coeff(T,i)) for i in range(5)])
assert S.cancel(W[[3,4,5,0,2],:].det()-(k-1)/k)==0
print("quartic minor",S.factor(W[[3,4,5,0,2],:].det()))
print("PASS")
