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
cone=E*F-3*E+4*F
rr=s.Matrix([t+4,t*(t+4),3*t])
vv=s.Matrix([(t+1)*(t-4),t*(t-2),(t-2)*(t-4)])
curve=s.kronecker_product(rr,(vv*z.T).reshape(9,1))
q2=t*t-t-4
q3=E**3+23*E**2-154*E+94
q3b=32*E**3-5*E**2-338*E-106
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
def right_check(jac,original):
    gs=s.groebner([s.exquo(p,cone,E,F) for p in minors(jac(R))],F,E,order='grevlex').fglm('lex')
    assert s.Poly(s.gcd_list(minors(jac(s.Matrix([[0,1,F]])))),F).monic().as_expr()==F**3
    out=[]
    on=set()
    for q,_ in s.factor_list(gs[-1],E)[1]:
        if s.degree(q,E)==1:
            e0=s.solve(q,E)[0]
            g0=s.gcd_list([p.subs(E,e0) for p in gs])
            assert g0!=0
            for f0,_ in s.factor_list(g0,F)[1]:
                assert s.degree(f0,F)==1
                u0=s.solve(f0,F)[0]
                if e0*u0-3*e0+4*u0==0:on.add(e0)
                else:out.append((E,kernel(jac,E,[1,e0,u0])))
        elif s.degree(q,E)==3:
            assert q==(q3 if original else q3b)
            lin=gs[-2]
            assert s.degree(lin,F)==1
            f0=s.rem(-lin.subs(F,0)*s.invert(lin.coeff(F),q,E),q,E)
            assert s.rem(cone.subs(F,f0),q,E)!=0
            out.append((q,kernel(jac,q,[1,E,f0])))
        else:
            assert not original and q==q2.subs(t,E)
            # Divide in QQ[E]/q. Only the point F=3E/(E+4) can occur.
            f0=s.rem(3*E*s.invert(E+4,q,E),q,E)
            assert s.rem(gs[0]-(F-f0)**2,q,E)==0
            assert all(s.rem(g0.subs(F,f0),q,E)==0 for g0 in gs)
    assert on==({0,-1,4,5} if original else {0,-1})
    assert sum(s.degree(q,E) for q,_ in out)==(7 if original else 9)
    assert all(v.cols==1 for _,v in out)
    return out

def groups_left(J):
    gl=[(q,kernel(J,q,pt),pt) for q,pt in left_points(J)]
    assert all(q==E for q,w,p in gl if w.cols>1)
    return gl
def off_test(out,gl):
    bounds=[]
    for q,v in out:
        total=hits=0
        for f,w,p in gl:
            pair=(v.T*w[perm,:].subs(E,F)).applyfunc(s.expand)
            if w.cols>1:total+=w.cols-int(not pair.is_zero_matrix)
            else:hits+=s.degree(s.gcd(f.subs(E,F),s.resultant(q,pair[0],E),F),F)
        if len(out)==7:assert hits<=3
        total+=hits
        bounds.append(total)
    print('off bounds by orbit',bounds)
    assert max(bounds)<16
def curve_test(gl,bb,original):
    prod=s.Integer(1)
    count=0
    for q,w0,pt in gl:
        pair=(w0[perm,:].T*curve).applyfunc(s.expand)
        if w0.cols>1:continue
        pol=s.resultant(q,pair[0],E)
        n0=int(s.degree(q,E))
        assert pol!=0
        count+=n0
        if not original:
            for val,idx in [(None,[0,1,2]),(0,[2,4]),(-1,[1,3]),(-4,[0,3,4])]:
                cols=M(*[bb[j]*s.Matrix(pt) for j in idx])
                if val==0:cols=cols[[0,2],:]
                if val==-1:cols=cols[[1,2],:]
                forced=s.rem(cols.det(),q,E)!=0
                if val is None:
                    assert s.degree(pol,t)==(4-int(forced))*n0
                else:
                    if forced:pol=s.exquo(pol,(t-val)**n0,t)
                    assert pol.subs(t,val)!=0
        prod*=pol
    if original:
        for val in [0,-1,-4,4,5]:
            while prod.subs(t,val)==0:prod=s.cancel(prod/(t-val))
    assert count==(12 if original else 21)
    print('remaining norm degree',s.degree(prod,t))
    print("repeated factors",s.factor(s.gcd(prod,s.diff(prod,t),t)))
    assert max(k for _,k in s.factor_list(prod,t)[1])<=(1 if original else 3)
    if original:
        blocks=[s.gcd_list(list((w0[perm,:].T*curve).applyfunc(s.expand))) for q,w0,p in gl if w0.cols>1]
        print('block gcds',list(map(s.factor,blocks)))
        assert sum(v0!=0 for v0 in blocks)==4
        mult=s.prod(v0 for v0 in blocks if v0!=0)
        assert s.factor(s.gcd(mult,s.diff(mult,t),t)/t**2/(t-2)).is_Rational
        assert prod.subs(t,2)!=0
        assert sum(v0.subs(t,2)!=0 for v0 in blocks)>=2
    else:
        assert s.gcd(prod,q2,t)==1
def fixed(pt,J):
    return kernel(J,E,list(pt))
def final_test(jac,gl,original):
    high=[fixed(v,jac) for v in (x,x-y-z,y,z)]
    if original:
        high.extend(fixed(rr.subs(t,r0),jac) for r0 in (5,4))
        assert all(w.cols==3 for w in high)
        print('span right, left',M(*high).rank(),M(*[w for q,w,p in gl if w.cols>1]).rank())
        assert M(*high).rank()==M(*[w for q,w,p in gl if w.cols>1]).rank()==17
        # Independent right and left bases exist. Their pairing is invertible,
        # but the off-diagonal equations demand a diagonal pairing.
        left_basis=M(*[w for q,w,p in gl if w.cols>1])
        pool=M(*high)
        piv=pool.rref()[1]
        pairing=pool[:,piv].T*left_basis[perm,:]
        print("independent right columns",piv,"pairing rank",pairing.rank())
        assert pairing.rank()==17
        ranks=[]
        for k in range(6):
            allcols=[]
            for q,w,p in gl:
                for j in range(6):
                    eqs=M(*[v for i0,v in enumerate(high) if i0 not in (k,j)]).T*w[perm,:]
                    if q==E:
                        allcols.extend([w*col for col in eqs.nullspace()])
                    else:
                        assert w.cols==1 and not eqs.applyfunc(s.expand).is_zero_matrix
            ranks.append(M(*allcols).rank())
        print('left dimension ceilings',ranks)
        assert ranks==[4,6,4,4,9,3]
    else:
        q=q2.subs(t,E)
        pt=rr.subs(t,E).applyfunc(lambda v:s.rem(v,q,E))
        root=kernel(jac,q,list(pt))
        assert root.cols==3 and all(w.cols==3 for w in high)
        for f,w,p in gl:
            if w.cols==1:
                assert any(not (v.T*w[perm,:]).applyfunc(s.expand).is_zero_matrix for v in high)
def jet3(jac,pt,q=E):
    j=next(ii for ii in range(3) if pt[ii]!=0)
    u0,v0=s.symbols('u0 v0')
    aff=pt+M(*[s.eye(3)[:,ii] for ii in range(3) if ii!=j])*s.Matrix([u0,v0])
    fs=minors(jac(aff.T))
    mat=s.Matrix([[p.coeff(u0,k).coeff(v0,3-k) for k in range(4)] for p in fs])
    return len(dm(mat,field(q)).rref()[1])
def run(original):
    pp={**spec,rho:s.Integer(3)}
    if not original:pp.update({m:-2,h:-2,n:3,i:1,o:1})
    aa,bb=[[v0.subs(pp) for v0 in l] for l in [AA,BB]]
    assert aa[0].det()!=0 and bb[0].det()!=0
    for ai,bi,ui,di in zip(aa,bb,U,D):assert M(ai*bi*ui,di).det()!=0
    J=make_jac(aa,U)
    K=make_jac([v0.T for v0 in bb],[M(*v0.T.nullspace()) for v0 in D])
    assert not s.gcd_list(list(vv)).has(t)
    assert (J(rr.T)*(vv*z.T).reshape(9,1)).applyfunc(s.expand).is_zero_matrix
    print('original',original,'quartic',s.factor((rr.T*aa[0]*vv)[0]),flush=True)
    gl=groups_left(K)
    assert sorted(w.cols for _,w,_ in gl if w.cols>1)==([2]+[3]*5 if original else [3]*4)
    off_test(right_check(J,original),gl)
    curve_test(gl,bb,original)
    final_test(J,gl,original)
    if not original:
        assert {tuple(pt) for q,ww,pt in gl if ww.cols>1}=={tuple(p) for p in [x,y,x+z,y+z]}
        assert all(jet3(J,p)==3 for p in (x,x-y-z,y,z))
        assert jet3(J,rr.subs(t,E),q2.subs(t,E))==3
    print('PASS',flush=True)
run(False)
run(True)
