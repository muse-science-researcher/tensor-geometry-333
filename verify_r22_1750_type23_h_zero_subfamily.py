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
def field(q):
    return MonogenicFiniteExtension(s.Poly(q,E,domain=s.QQ).monic())
def dm(mat,K):
    return DomainMatrix.from_list([[K.convert(e) for e in row] for row in mat.tolist()],K)
def kernel(jac,q,pt):
    K=field(q)
    ns=dm(jac(s.Matrix([pt])),K).nullspace()
    assert ns.shape[0]>0
    cols=[s.kronecker_product(s.Matrix(pt),s.Matrix([K.to_sympy(v) for v in row])) for row in ns.to_list()]
    return M(*cols).applyfunc(lambda j:s.rem(j,q,E))
def left_points(jac):
    # projective charts (1,E,F), (0,1,F), (0,0,1)
    G=s.groebner(minors(jac(R)),F,E,order='grevlex').fglm('lex')
    ans=[]
    for d,_ in s.factor_list(G[-1],E)[1]:
        if s.degree(d,E)>1:
            lin=G[-2]
            assert s.degree(lin,F)==1
            f=s.rem(-lin.subs(F,0)*s.invert(lin.coeff(F),d,E),d,E)
            ans.append((d,[1,E,f]))
        else:
            e0=-d.coeff(E,0)/d.coeff(E,1)
            g=s.gcd_list([p.subs(E,e0) for p in G])
            assert g!=0
            for f,_ in s.factor_list(g,F)[1]:
                if s.degree(f,F)>1:ans.append((f.subs(F,E),[1,e0,E]))
                else:ans.append((E,[1,e0,-f.coeff(F,0)/f.coeff(F,1)]))
    g=s.gcd_list(minors(jac(s.Matrix([[0,1,F]]))))
    assert g!=0
    for f,_ in s.factor_list(g,F)[1]:
        assert s.degree(f,F)==1
        ans.append((E,[0,1,-f.coeff(F,0)/f.coeff(F,1)]))
    if jac(z.T).rank()<9:ans.append((E,[0,0,1]))
    return ans
def groups_left(J):
    gl=[(q,kernel(J,q,pt),pt) for q,pt in left_points(J)]
    assert all(q==E for q,w,p in gl if w.cols>1)
    return gl
p0={m:-n*(xi-1)/xi,h:-i*(eta-1)/eta,o:(n*(xi-1)+i*(eta-1))/tau}
A,B=[[cancel(v0.subs(p0)) for v0 in group] for group in (AA,BB)]
co=[i*(rho+1)/eta,n*rho/xi,-i*rho/eta,-n*(rho+1)/xi]
bo=[-i*(eta-1)/p0[o],-n*(xi-1)/p0[o]]*2
for group,weights in [(A,co),(B,bo)]:
    assert cancel(group[0]-sum((j*k for j,k in zip(weights,group[1:])),s.zeros(3)))==s.zeros(3)
P=s.Matrix.vstack(*[R*v0 for v0 in A[1:]])
C=E*F+(rho+1)*F-rho*E
X=xi*(xi-1)
Y=eta*(eta-1)
d1,d2,d3,d4=ds=[-X*(rho+1)*(F*eta-rho),Y*rho*(F*xi-rho+xi-1),
                 X*rho*(E*(eta-1)-rho-1),-Y*(rho+1)*(E*(xi-1)-rho+xi-1)]
for j in range(4):
    det=(-1)**j*P.extract([k for k in range(4) if k!=j],range(3)).det()
    assert s.cancel(det*rho**2*tau*(rho+1)**2-C*ds[j])==0
L=d1/co[0]-d4/co[3]
N=d2/co[1]-d3/co[2]
det0=M(A[0]*B[0]*U[0],D[0]).det(method='domain-ge')
detLN=s.Matrix([L,N]).jacobian([E,F]).det()
print('ratio',s.factor(detLN/det0))
assert s.cancel(detLN+det0*xi**3*eta**3*(xi-1)*(eta-1)/(n*i)**2)==0
def test(x0):
    p={rho:3,xi:x0,eta:2,tau:2,n:5,i:1}
    aa,bb=[[v0.subs(p) for v0 in group] for group in (A,B)]
    assert aa[0].det()*bb[0].det()!=0
    for j in range(5):
        assert M(aa[j]*bb[j]*U[j],D[j]).det()!=0
    J=make_jac(aa,U)
    K=make_jac([v0.T for v0 in bb],[M(*v0.T.nullspace()) for v0 in D])
    G=s.groebner([s.exquo(v0,C.subs(p)**3,E,F) for v0 in minors(J(R))],F,E)
    assert s.Poly(s.gcd_list(minors(J(s.Matrix([[0,1,F]])))),F).monic().as_expr()==F**3
    assert s.Poly(s.gcd_list(minors(J(s.Matrix([[0,E,1]])))),E).monic().as_expr()==E**3
    assert J(y.T).rank()==J(z.T).rank()==6
    if x0!=3:
        assert all(G.reduce(((E-4)**j*(F-s.Rational(3,2))**(3-j)).expand())[1]==0 for j in range(4))
        assert J(R.subs({E:4,F:s.Rational(3,2)})).rank()==3
        print('common pole PASS')
        return
    out=[]
    for pt in s.solve(list(G),[E,F]):
        assert C.subs(p).subs(dict(zip([E,F],pt)))!=0
        v0=kernel(J,E,[1,*pt])
        assert v0.cols==1
        out.append(v0)
        print('off',pt)
    assert len(out)==3
    gl=groups_left(K)
    assert sorted(w.cols for q,w,pt in gl for _ in range(s.degree(q,E)))==[1]*5+[3]*6
    for q,w,pt in gl:
        if w.cols==1:
            assert all(not (v0.T*w[perm,:]).applyfunc(s.expand).is_zero_matrix for v0 in out)
        else:
            bmat=M(*[b0*s.Matrix(pt) for b0 in bb])
            assert bmat.rank()==2
            print('triple',pt)
    for j in range(3):
        eq=M(*[v0 for k,v0 in enumerate(out) if k!=j])
        cap=sum(w.cols-(eq.T*w[perm,:]).rank() for q,w,pt in gl if w.cols==3)
        print('pair capacity',cap)
        assert cap==14
    print('distinct PASS')
test(3)
test(s.Rational(8,5))
