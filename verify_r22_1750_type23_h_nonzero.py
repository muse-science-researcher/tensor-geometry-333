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
pp={**spec,rho:s.Integer(3),m:-2,h:-2,n:3,i:1,o:1}
def data(pp):
 aa,bb=[[v0.subs(pp) for v0 in l] for l in [AA,BB]]
 cc=[L*M(A0*B0*L,d0).inv()[:2,:] for A0,B0,L,d0 in zip(aa,bb,U,D)]
 return aa,bb,cc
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
def sm(aa):
 p,q,r,s0,t0=s.symbols('p q r s0 t0')
 Z=s.Matrix([r,s0,t0]);W0=M(q*y-Z,p*x-Z,Z)
 return W0,lambda row:s.Matrix.vstack(*[(row*aa[j]*W0*L).T for j,L in enumerate([U[0],z,z,x,y])]).jacobian([p,q,r,s0,t0])
def mm(J0):
 return [J0[[k for k in range(6) if k!=j],:].det(method='domain-ge') for j in range(6)]
def case(p,pole=None,extra=False):
 aa,bb,cc=data(p)
 assert aa[0].det()*bb[0].det()!=0
 blocks=[]
 for k,l in [(1,x),(2,y)]:
    block=aa[k].reshape(9,1)*l.T
    for aj,bj,cj in zip(aa,bb,cc):
        block-=aj.reshape(9,1)*(cj*aa[k]*bj*l).T
    blocks.append(block)
 rank=M(*blocks).rank()
 assert rank>=4
 J0=sm(aa)[1]
 rt=s.Matrix([[1-2*E-3*F,E-7*F,F]])
 gs=s.groebner(mm(J0(rt)),F,E,order='grevlex').fglm('lex')
 if not pole:assert len(gs)==2 and gs[0].coeff(F)==1 and s.degree(gs[-1],E)==15
 line=s.Matrix([[ -2*E-3*F,E-7*F,F]])
 assert not s.gcd_list(mm(J0(line))).has(E,F)
 if pole:
    assert len(gs)==3 and s.degree(gs[-1],E)==14
    assert s.degree(gs[-2],F)==1 and s.degree(gs[0],F)==2
    assert gs[-2].coeff(F)==E-pole
    loc=s.exquo(gs[-1],gs[-2].coeff(F)**2,E)
    assert s.degree(loc,E)==12 and loc.subs(E,pole)!=0
    f0=s.rem(-gs[-2].subs(F,0)*s.invert(gs[-2].coeff(F),loc,E),loc,E)
 else:
    loc=gs[-1]
    f0=-gs[0].subs(F,0)
 v=rt.subs(F,f0)
 kon=s.Poly(s.gcd(loc,v[1]*v[2]+v[0]*(4*v[2]-3*v[1]),E),E).monic().as_expr()
 assert s.degree(kon,E)==(5 if pole else 6)
 off=s.exquo(loc,kon,E)
 assert s.degree(s.gcd(off,kon,E),E)==0
 K=make_jac([v0.T for v0 in bb],[M(*v0.T.nullspace()) for v0 in D])
 gl=groups_left(K)
 assert sum(s.degree(q,E) for q,w0,p0 in gl if w0.cols==1)==(15 if extra else 21)
 assert sorted(w.cols for q,w,p0 in gl if w.cols!=1)==[3]*(5 if extra else 4)
 expected=[x,y,x+z,y+z]
 if extra:
    j,k,r0=(2,4,0) if pole==s.Rational(9,22) else (1,3,1)
    expected.append(bb[j][r0,:].T.cross(bb[k][r0,:].T))
 assert all(any(s.Matrix(pt).cross(ell).is_zero_matrix for ell in expected) for _,w,pt in gl if w.cols==3)
 assert len({tuple(pt) for _,w,pt in gl if w.cols==3})==len(expected)
 bounds=[]
 for q,_ in s.factor_list(off,E)[1]:
    v0=v.applyfunc(lambda w:s.rem(w,q,E))
    b0=kernel(make_jac(aa,U),q,list(v0))
    assert b0.cols==1
    hits=0; cap=0
    for f,w0,_ in gl:
        if w0.cols!=1:
            cap+=w0.cols-int(any(s.rem(zz,q,E)!=0 for zz in (b0.T*w0[perm,:])))
            continue
        pol=(b0.T*w0[perm,:].subs(E,F))[0].expand()
        hits+=s.degree(s.gcd(f.subs(E,F),s.resultant(q,pol,E),F),F)
    bounds.append(hits+cap)
 assert max(bounds)<=15
 print('PASS rank',rank, [p[k] for k in [xi,m,n,h,i,o]],s.factor((rr.T*AA[0]*vv)[0].subs(p)/(t*(t+1))),bounds,flush=True)
def symbolic():
    # Extra fixed left directions on the two pole divisors
    for j,k,row,sub in [(2,4,0,{m:-n*(xi-1)/xi}),(1,3,1,{h:-i*(eta-1)/eta})]:
        p0=BB[j][row,:].T.cross(BB[k][row,:].T).subs(sub)
        assert s.cancel((BB[0][row,:]*p0)[0])==0

    # q_jk = C_j A_k B_j l, checked modulo D_j
    A=eta*(eta-1)*(rho+1-xi)/(xi*(rho+1)*(xi-1))
    B=xi*(xi-1)*(eta+rho)/(eta*rho*(eta-1))
    b3=(eta+rho)*((eta-1)*i-o*tau)/(i*(eta-1)*(rho+1))
    b4=(rho+1-xi)*((xi-1)*n-o*tau)/(n*rho*(xi-1))
    for k,j,l,qj in [(1,2,x,A*(x+z)),(1,3,x,rho/(rho+1)*x+b3*(y+z)),
                      (2,1,y,B*(y+z)),(2,4,y,(rho+1)/rho*y+b4*(x+z))]:
        T=M(*D[j].T.nullspace()).T
        assert cancel(T*(AA[j]*BB[j]*qj-AA[k]*BB[j]*l)).is_zero_matrix
    for j,k,cols in [(1,3,[1,2]),(2,4,[0,2])]:
        p=s.Matrix.vstack(R*AA[j],R*AA[k])[:,cols].det()
        val=s.cancel(p/(E*F+(rho+1)*F-rho*E))
        assert val!=0 and not val.has(E,F)
    # independent rows for the double input; columns numbered from zero
    A,B,b3,b4=s.symbols("a0 b0 b3 b4")
    rows=s.Matrix([[1,0,0,0,-B,-B],[-A,0,-A,0,1,0],
                   [-rho/(rho+1),-b3,-b3,0,0,0],[0,0,0,-b4,-(rho+1)/rho,-b4]])
    ds=[s.factor(rows[:,idx].det()) for idx in [(0,2,4,5),(0,1,2,4)]]
    assert s.cancel(ds[1]-A*b3*(rho+1)/rho)==0
    # For b3=0, first block forces the coefficient of row 2 to vanish.
    # (0,1,1) is independent of (b4,(rho+1)/rho,b4).
    assert rows[1,2]==-A and rows[0,5]==-B
    assert s.cancel(rows.subs(b3,0)[:,[0,2,3,5]].det())!=0
    print('two-input identities PASS',flush=True)

def rank4_check():
    # Row 0 of the two-input test up to a common determinant
    A=eta*(eta-1)*(rho+1-xi)/(xi*(rho+1)*(xi-1))
    B=xi*(xi-1)*(eta+rho)/(eta*rho*(eta-1))
    b3=(eta+rho)*((eta-1)*i-o*tau)/(i*(eta-1)*(rho+1))
    b4=(rho+1-xi)*((xi-1)*n-o*tau)/(n*rho*(xi-1))
    d1=-(eta-1)*(eta*i+n*xi-n-o*tau)/(rho+1)
    d2=(eta-1)*(eta*i-i+n*xi-o*tau)/(rho+1)
    e1=-(xi-1)*(eta*i+n*xi-n-o*tau)/rho
    e2=(xi-1)*(eta*i-i+n*xi-o*tau)/rho
    M0=(AA[0]*BB[0]*U[0])[1:,:]
    for k,l,pr in [(1,x,[d1,d2]),(2,y,[e1,e2])]:
        rhs=(AA[k]*BB[0]*l)[1:,:]
        assert cancel(M0.adjugate()*rhs+s.Matrix(pr)).is_zero_matrix
    L3=(e1/B-d2-d1)*(rho+1)/rho
    L4=(d2/A-e1-e2)*rho/(rho+1)
    v1=s.cancel(i*(d2+b3*L3))
    v2=s.cancel(n*(e1+b4*L4))
    for vv0,goal in [(v1,-eta*tau**2/(rho*xi)),(v2,tau**2*xi/(eta*(rho+1)))]:
        assert s.cancel(s.expand(vv0).coeff(o,2)-goal)==0
    f,g0=[s.Poly(v.subs({eta:2,xi:2,rho:3,tau:2}),i,n,o,domain=s.QQ) for v in [v1,v2]]
    assert s.gcd(f,g0).total_degree()==0
    print('rank-four exceptional equations PASS')

def witnesses():
    Q=s.Rational
    entries=[
    (2,3,-4,2,-1,t*(t-3)),(2,3,-9,2,Q(29,4),(t-1)*(t+1)),
    (2,-2,8,2,-6,(t-6)*(t+4)),(2,-3,5,2,Q(-7,4),t-1),
    (2,4,Q(-37,2),2,Q(-25,8),(t-5)**2),
    (3,4,Q(-43,7),2,Q(44,7),t**2),(2,3,-15,2,Q(59,4),(t+1)**2),
    (2,3,-42,2,44,(t+4)**2),(2,7,-15,-8,Q(67,4),s.Integer(1)),
    (2,3,-12,2,11,t*(t+1)),(2,4,-22,2,24,t*(t+4)),
    (2,4,-29,2,31,(t+1)*(t+4)),(2,7,-16,-8,19,t),
    (2,-2,1,1,Q(7,4),t+1),(2,7,-20,-8,22,t+4),
    (Q(8,5),2,3,-2,1,(t-4)*(3*t+28)),
    (2,-3,6,-2,1,(t-2)*(t-1)),(2,3,4,-3,6,(t-4)*(t+28))]
    for j,(x0,m0,n0,h0,i0,q) in enumerate(entries,1):
        if len(sys.argv)>1 and str(j) not in sys.argv[1:]:continue
        p={rho:3,xi:x0,eta:2,tau:2,m:m0,n:n0,h:h0,i:i0,o:1}
        val=s.cancel((rr.T*AA[0]*vv)[0].subs(p)/(t*(t+1)*q))
        assert val.is_Rational and val!=0
        print(j,end=' ',flush=True)
        case(p,pole={16:Q(29,69),17:Q(9,22),18:Q(29,69)}.get(j),extra=j>=17)
if __name__=='__main__':
    symbolic()
    rank4_check()
    witnesses()
