"""Exact conic and dual-basis checks. Python 3, SymPy. Run without -O."""
from sympy.polys.matrices import DomainMatrix
from sympy.polys.agca.extensions import MonogenicFiniteExtension
import sympy as s
import sys
assert __debug__
M=s.Matrix.hstack
x,y,z=s.eye(3).columnspace()
E,F=s.symbols("E F")
U=[M(x,y),M(y,z),M(x,z),M(x,z+y),M(y,z+x)]
D=[x,x+z,z,x+y,y]
R=s.Matrix([[1,E,F]])
W=s.Matrix(3,3,s.symbols('w:9'))
def make_jac(A,U):
    def jac(r):
        return s.Matrix.vstack(*[(r*A[i]*W*U[i]).T for i in range(5)]).jacobian(list(W))
    return jac
def minors(J):
    return [J.extract([j for j in range(10) if j!=i],range(9)).det(method='domain-ge').expand() for i in range(10)]
a,b,c,g,m,n,h,i,o,xi,eta,tau=s.symbols("a b c g m n h i o xi eta tau")
k1,k2,k3,k4=-tau/eta,-tau/xi,tau/(1-eta),tau/(1-xi)
s1,s2,s3,s4=-o/h,-o/m,o/i,o/n
r1,r2,r3,r4=a/(1-a*k1),b/(1+b*k2),c/(1-c*k3),g/(1+g*k4)
V=xi*x+eta*y+tau*z
Ag=[M(m*y+n*z,h*(x+y)+i*(x+z),o*(y-z)),M(0*x,x+k1*a*y,a*y),
    M(x+k2*b*(x+y),0*x,b*(x+y)),M(0*x,x+k3*c*z,c*z),M(x+k4*g*(x+z),0*x,g*(x+z))]
Bg=[M(y-V,x-V,V),M(0*x,s1*y+z,(r3-s1)*y),M(s2*x+z,0*x,(-r4-s2)*x),
    M(s3*y+z,0*x,-r1*y-z),M(0*x,s4*x+z,r2*x-z)]
spec=dict(zip([a,b,c,g,m,n,h,i,o,xi,eta,tau],map(s.Rational,['1/4','-1/6',2,-2,'-1/2','3/2','-1/2',1,'1/2',2,2,2])))
perm=[9*k+3*j+i for i in range(3) for j in range(3) for k in range(3)]
t,rho=s.symbols('t rho')
sp={a:1/((k1-k3)*(rho+1)),c:1/((k1-k3)*rho),
    b:1/((k2-k4)*rho),g:1/((k2-k4)*(rho+1))}
def cancel(M0):
    return M0.applyfunc(s.cancel)
AA=[cancel(v0.subs(sp)) for v0 in Ag]
BB=[cancel(v0.subs(sp)) for v0 in Bg]
rr=s.Matrix([t+rho+1,t*(t+rho+1),rho*t])
vv=cancel(s.Matrix([-b*(t+1)*(1+k1*a*t),-a*t*(1+k2*b*(t+1)),
             (1+k1*a*t)*(1+k2*b*(t+1))]).subs(sp))
for j in range(1,5):
    assert s.cancel((rr.T*AA[j]*vv)[0])==0
for j in range(5):
    for k in range(5):
        if k!=j:assert cancel(M(*D[j].T.nullspace()).T*AA[k]*BB[j]*U[k])==s.zeros(2,2)
print('symbolic chart PASS',flush=True)

# All parameters symbolic. H identically zero forces these substitutions
# by evaluation at infinity and at -rho-1.
sub={m:-(eta*h+tau*o)/xi,n:(tau*o-(eta-1)*i)/(xi-1)}
def zero(v):
    assert s.cancel(v)==0, s.factor(v)
def matzero(v):
    for el in v:zero(el)
def rows(*ix):
    return s.Matrix.vstack(*[R*AA[j] for j in ix])
C=E*F+(rho+1)*F-rho*E
for tt,ind in [(None,1),(-rho-1,2)]:
    v0=vv.applyfunc(lambda q:s.expand(q).coeff(t,2) if tt is None else q.subs(t,tt))
    assert s.factor(v0[2])!=0
    zero((AA[0].subs(sub)*v0)[ind])
for j,k,cols in [(1,3,[1,2]),(2,4,[0,2])]:
    p=rows(j,k)[:,cols].det()
    assert s.cancel(p/C)!=0 and not s.cancel(p/C).has(E,F)
d1=-xi*(xi-1)*(eta*F-rho)/(rho**2*tau*(rho+1))
zero(rows(2,3,4).det()-C*d1)
# The restrictions at infinity determine the slopes once C divides.
for j,k,fac,lin in [(2,3,b*c*k2*k3,(-h*E+n*F)/tau),
                    (1,4,-a*g*k1*k4,(-m*E+i*F)/tau)]:
    leading=rows(0,j,k).applyfunc(lambda v0:v0-v0.subs({E:0,F:0}))
    zero((leading.det()-E*F*fac.subs(sp)*lin).subs(sub))
det0=m*n-h*i
matzero((AA[0]*BB[0]*U[0])[1:,:].subs(sub)-s.Matrix([[h,m],[-n,-i]]).subs(sub))
zero(s.Matrix([[-h,n],[-m,i]]).det()-det0)
a0=sp[a]
matzero((AA[1]*BB[0]*x)[1:,:]-s.Matrix([-a0*tau/eta,0]))
q0=-a0*tau/eta/det0*s.Matrix([-i,n])
matzero(((AA[0]*BB[0]*U[0]*q0-AA[1]*BB[0]*x)[1:,:]).subs(sub))
# q2 solves the equations modulo D2
q2=eta*(eta-1)*(rho+1-xi)/(xi*(rho+1)*(xi-1))
matzero((AA[2]*BB[2]*(x+z)*q2-AA[1]*BB[2]*x)[:2,:])
# Independent A columns. Coordinates (f,x), (e,x), (e,y), (f,y)
minor=M(*[v0.reshape(9,1) for v0 in AA[:4]])[[6,3,4,7],:]
zero(minor.det()+n*(k2*b*k1*a*k3*c).subs(sp))
print('H=0 universal identities PASS')
# Local witnesses, including a common pole outside S. Check directly
# that the 9x3 rank is three and both determinants divide by C.
def witness(X0,H0,I0,O0):
    p={rho:s.Integer(3),xi:X0,eta:2,tau:2,h:H0,i:I0,o:O0}
    p.update({k:v.subs(p) for k,v in sub.items()})
    zero((rr.T*AA[0]*vv)[0].subs(p))
    aa,bb=[[v0.subs(p) for v0 in arr] for arr in (AA,BB)]
    assert aa[0].det()*bb[0].det()!=0
    cc=[L*M(ai*bi*L,di).inv()[:2,:] for ai,bi,L,di in zip(aa,bb,U,D)]
    H=aa[1].reshape(9,1)*x.T
    for ai,bi,ci in zip(aa,bb,cc):
        H-=ai.reshape(9,1)*(ci*aa[1]*bi*x).T
    assert H.rank()==3
    lines=[s.exquo(rows(0,j,k).subs(p).det(),C.subs(p),E,F) for j,k in [(2,3),(1,4)]]
    assert s.Matrix(lines).jacobian([E,F]).det()!=0
    print('xi',X0,'m,n',p[m],p[n],'rank',H.rank(),'lines',lines)
witness(3,-s.Rational(1,2),1,s.Rational(11,2))
witness(s.Rational(8,5),2,1,3)
