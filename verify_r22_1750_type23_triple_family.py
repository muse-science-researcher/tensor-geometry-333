"""Exact conic and dual-basis checks. Python 3, SymPy. Run without -O."""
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
def sm(aa):
 p,q,r,s0,t0=s.symbols('p q r s0 t0')
 Z=s.Matrix([r,s0,t0]);W0=M(q*y-Z,p*x-Z,Z)
 return W0,lambda row:s.Matrix.vstack(*[(row*aa[j]*W0*L).T for j,L in enumerate([U[0],z,z,x,y])]).jacobian([p,q,r,s0,t0])
def mm(J0):
 return [J0[[k for k in range(6) if k!=j],:].det(method='domain-ge') for j in range(6)]
from itertools import combinations

j,k=s.symbols('j k')
def getJK(j,k):
 p={**pp,m:-j,n:2*j,h:-k,i:2*k}
 return [[v0.subs(p).applyfunc(s.factor) for v0 in l] for l in [AA,BB]]

def fr(u0):return s.factor(s.cancel(u0))
k=-5*j/2;aa,bb=getJK(j,k)
K=make_jac([v0.T for v0 in bb],[M(*v0.T.nullspace()) for v0 in D])
ps=[x,y,x+z,y+z,s.Matrix([j+2,-2*j,2]),s.Matrix([2*j,-j-2,-2])]
bases=[[w0.reshape(3,3).T.applyfunc(fr) for w0 in K(l.T).nullspace()] for l in ps]
wa=M(x*0,-5*x-4*y,4*y)
wb=M(-5*x-y,0*y,5*x)
Z=s.Matrix([(E+1)/(E-2),E/(E-4),1])
P0,P1,P2,P3,P4=[R*aj for aj in aa]
qq=fr((P3*Z)[0]/P3[1]);p0=fr((P4*Z)[0]/P4[0])
wc=M(qq*y-Z,p0*x-Z,Z)
def ev(ll):return s.Matrix([[fr((r0*tt*w0*ps[ll])[0]) for tt in bases[ll]] for r0,w0 in [(s.Matrix([[1,4,1]]),wa),(s.Matrix([[1,2,s.Rational(3,2)]]),wb),(R,wc)]])
m0=mm(sm(aa)[1](R))
P,Q=[s.factor_list(el,E,F)[1][-1][0] for el in m0[:2]]
et=(10*j-1)*t-5*j
ft=(et-t)/2
st={E:et,F:ft}
GT=fr(P.subs(st)/j)
def tr(v):return s.rem(v,GT,t,domain=s.QQ.frac_field(j))
def tf(v):return s.factor(v)
def tn(v):return tf(s.resultant(GT,v,t))
den=((E-2)*(E-4)*(2*F-3)*(F-1))
def gmat(ll):
 Z0=ev(ll)
 V0=Z0[2,:].applyfunc(lambda v:fr(v*den).subs(st).expand())
 mat=s.Matrix([s.Poly(tr(v),t).all_coeffs()[::-1]+[0]*(2-s.degree(tr(v),t)) if tr(v)!=0 else [0]*3 for v in V0]).T
 return mat.applyfunc(fr),Z0[:2,:]
from functools import lru_cache
ev=lru_cache(None)(ev)
exc=list(map(s.Rational,['1','-2/5','2/5','-1/15','1/10','1/5']))
bad=j*(j+1)*(j+2)*(3*j+2)
skip=bad*s.prod(j-val for val in exc)
def num(v):return fr(v).as_numer_denom()[0]
def only(v,allowed=bad):
    assert v!=0
    for poly,_ in s.factor_list(num(v),j)[1]:
        assert s.rem(allowed,poly,j)==0,(poly,allowed)
def checkv(v,allow=bad):
    only(v,allow)
    only(1/v,allow)
def checkrank(A0,d0):
    # A nonvanishing minor, plus checks at exceptional roots via gcd
    A0=A0.applyfunc(fr)
    for v in A0:
        if v!=0:only(1/v)
    B=A0.subs(j,3);idx=list(B.rref()[1])[:d0];rows=list(B[:,idx].T.rref()[1]);assert len(rows)==d0
    g0=num(A0[rows,idx].det(method='domain-ge'))
    for f0,_ in s.factor_list(g0,j)[1]:
        if s.rem(bad,f0,j)==0:continue
        for ir in combinations(range(A0.rows),d0):
            if s.rem(num(A0[list(ir),idx].det(method='domain-ge')),f0,j)!=0:break
        else:
            assert s.degree(f0,j)==1 and A0.subs(j,s.solve(f0,j)[0]).rank()>=d0
for a0,b0,l,d0 in zip(aa,bb,U,D): checkv(M(a0*b0*l,d0).det())
checkv(aa[0].det());checkv(bb[0].det())
assert fr((rr.T.subs(pp)*aa[0]*vv.subs(pp))[0]-(3*j+2)*t*(t-4)*(t-2)*(t+1)/24)==0
# Output coefficients in the A_0,...,A_4 basis
cc=[l*M(v*w*l,d0).inv()[:2,:] for v,w,l,d0 in zip(aa,bb,U,D)]
def output(idx,l):
 return s.Matrix.vstack(*[((l if b0==idx else 0*x)-cc[b0]*aa[idx]*bb[b0]*l).T for b0 in range(5)]).applyfunc(fr)
checkrank(M(output(1,x),output(2,y)).T,5)
checkrank(M(output(3,y),output(4,x)).T,3)
for ii,ll in enumerate(ps):
    checkrank(K(ll.T),6)
    checkrank(M(*[u0.reshape(9,1) for u0 in bases[ii]]),3)
    for l1 in ps[:ii]:only(s.gcd_list(list(ll.cross(l1))))
print('local blocks, outputs, six left fibres PASS',flush=True)
# left cubics and conic
q=s.symbols('q')
l0=s.Matrix([(j+2)*q-1,(j+2)*(q-1)*q,q*((j+2)*q-1)])
c0=s.Matrix([2*j*(q*j+1),-5*j*(q-1)*(q*j+2*q-2),(q*j+1)*(q*j+2*q-2)])
V0=[w*R.T for w in bb]
def det3(*inds):return fr(M(*[V0[b] for b in inds]).det())
pl,ql=det3(0,1,2),det3(0,3,4)
cl=(j+2)*F*(E-F+1)-E
def unit(v):
    v=fr(v);assert v.free_symbols<={j};checkv(v)
for i1,i2,ix in [(1,3,0),(2,4,1)]:unit(V0[i1].cross(V0[i2])[ix]/cl)
unit(pl.subs(E,F*(j+2)/2)/(F*(F*j+1)*(F*j+2*F-2)))
unit(ql.subs(F,-1/j)/((E-1)*(2*E*j+j+2)))
for v in [pl,ql]:
    pol0=fr(v.subs({E:l0[1]/l0[0],F:q})*l0[0]**3)
    unit(pol0/(q*(q-1)*(q*j+1)*(q*j+2*q-2)*(q*j+2*q-1)))
res=fr(s.resultant(pl,ql,E))
only(s.gcd_list([num(c1) for c1 in s.Poly(res,F).all_coeffs()]))
# No common component depending only on F.
co=[v.expand().coeff(E,r) for v in (pl,ql) for r in range(3)]
only(s.gcd_list([num(s.resultant(co[2],p,F)) for p in co]))
assert all(fr((c0.T*w*l0)[0])==0 for w in bb[1:])
for w in (wa,wb):unit((c0.T*w*l0)[0]/(q*(q-1)*(j*q+2*q-1)))
extra=[]
for ii,l1 in enumerate([s.Matrix([j+2,j+2,2]),s.Matrix([j,j,-1])]):
    tt=s.zeros(3);tt[0,1]=1;tt[ii+1,0]=-1;tt[ii+1,1]=1
    assert K(l1.T)*tt.T.reshape(9,1)==s.zeros(10,1) or (K(l1.T)*tt.T.reshape(9,1)).applyfunc(fr)==s.zeros(10,1)
    aa1=fr((s.Matrix([[1,4,1]])*tt*wa*l1)[0])
    bb1=fr((s.Matrix([[1,2,s.Rational(3,2)]])*tt*wb*l1)[0])
    extra.append((aa1,bb1))
    only(s.gcd(num(aa1),num(bb1)))
    v0=tr(fr((R*tt*wc*l1)[0]*den).subs(st).expand())
    only(s.gcd_list([num(v) for v in s.Poly(v0,t).all_coeffs()]),skip)
for col in zip(*extra):only(s.gcd(*map(num,col)))
print('left conic, cubics and extra points PASS',flush=True)
# Right enumeration
assert fr(3*P-2*Q-(E*F-3*E+4*F)*(10*E*j-2*E-20*F*j+2*F-5*j))==0
assert fr(Q.subs(st)-3*j*GT/2)==0
for pol0,f0 in zip(m0,[P*(E-2)*(2*F-3),Q*(E-4)*(F-1),Q*(F-1)*(E-2*F-1),P*(2*F-3)*(E-2*F),P*(E-2)*(E-2*F-1),Q*(E-4)*(E-2*F)]):unit(pol0/f0)
inf=[fr(v/(E*F)**2) for v in mm(sm(aa)[1](s.Matrix([[0,E,F]])))[:2]]
checkv(s.Matrix(inf).jacobian([E,F]).det())
for r0,w0 in [(s.Matrix([[1,4,1]]),wa),(s.Matrix([[1,2,s.Rational(3,2)]]),wb)]:
    assert (make_jac(aa,U)(r0)*w0.reshape(9,1)).applyfunc(fr)==s.zeros(10,1)
    checkrank(sm(aa)[1](r0),4)
only(s.Poly(GT,t).LC(),skip)
only(tn(den.subs(st)),skip)
for jj in [4,5]:
    assert (ev(jj)[2,:]-ev(jj)[2,0]*R).applyfunc(fr)==s.zeros(1,3)
print('right cubic and exceptional directions PASS',flush=True)
# rank drops on the cubic
J0=(15*j**2+13*j-4)*(15*j**2+16*j-2)
J1=(15*j**2+20*j-4)*(15*j**2+23*j-2)
fams=[J0,J1,2*j+1,4*j-5,5*j-9]
prod=s.prod(fams)
assert s.degree(s.gcd(prod,prod.diff(j)),j)==0
for ll,fx in zip([0,1],[J0,J1]):
    mat,AB=gmat(ll)
    for v0 in mat:
        if v0!=0:only(1/v0,skip)
    checkv(fr(mat.det()/fx),skip)
    assert AB[ll,:].is_zero_matrix and AB[1-ll,0]==0
    checkv(AB[1-ll,1])
    only(tn((s.Matrix([[1,t,t*t]])*mat)[0]),skip*fx)
    b0,b1,b2,b3=s.Poly(GT,t).all_coeffs()
    p1=-b1/b0-t;p2=b2/b0-p1*t
    W0=s.Matrix([[1,0,-p2],[0,1,p1]])*mat
    det0=fr(W0.col_join(AB[1-ll,:]).det())
    only(1/det0,skip)
    only(tn(num(det0)),skip*fx)
for v0,f0 in [(E+4*F-8,5*j-9),(2*E-3*F-1,2*j+1),(3*E-8*F,4*j-5)]:
    only(tn(v0.subs(st)),skip*f0)
    assert s.degree(v0.subs(st).subs(j,s.solve(f0,j)[0]),t)==1
for ll,sc in [(4,j*(2*E-3*F-1)/((E-2)*(F-1))),(5,-j*(3*E-8*F)/((E-4)*(2*F-3)))]:
    assert fr(ev(ll)[2,0]-sc)==0
    for idx,rr0 in enumerate([s.Matrix([[1,4,1]]),s.Matrix([[1,2,s.Rational(3,2)]])]):
        checkv(ev(ll)[idx,0])
        assert (ev(ll)[idx,:]-ev(ll)[idx,0]*rr0).applyfunc(fr)==s.zeros(1,3)
line=10*E*j-2*E-20*F*j+2*F-5*j
for e0,f0 in [(4,1),(2,s.Rational(3,2))]:only(line.subs({E:e0,F:f0}),skip)
v=fr((c0.T*wc*l0)[0]*den/(q-1)).subs(st).expand()
assert s.degree(v,q)==2
v1=s.Matrix(3,3,lambda a0,b0:fr(tr(v.coeff(q,b0)).coeff(t,a0)))
only(s.gcd_list([num(v1.extract(ir,ic).det()) for ir in combinations(range(3),2) for ic in combinations(range(3),2)]),skip)
print('ABG, AGG, BGG, GGG bounds PASS',flush=True)
for a0 in exc:
 g0=[v0 for v0,d0 in s.factor_list(GT.subs(j,a0),t)[1] if s.degree(v0,t)==2][0]
 assert s.degree(GT.subs(j,a0),t)<=3 and s.rem(den.subs(st).subs(j,a0),g0,t)!=0
 for f0,_ in s.factor_list(GT.subs(j,a0),t)[1]:
    if s.degree(f0,t)==1:
        rr0=R.subs(st).subs({t:s.solve(f0,t)[0],j:a0});u0,v0=rr0[1],rr0[2]
        assert (v0*(u0+4)-3*u0)==0 or (u0,v0) in [(4,1),(2,s.Rational(3,2))]
 for pair in [(0,1,2),(0,2,3),(1,2,3)]:
    total=0
    for ll in [0,1,4,5]:
        ba=ev(ll)
        v0=ba[2,:].applyfunc(lambda v:s.rem(fr(v*den).subs(st).subs(j,a0),g0,t))
        b1=ba[:2,:].subs(j,a0).col_join(v0).col_join(v0.diff(t))[list(pair),:]
        for n0 in [3,2,1,0]:
            if n0==0 or any(s.rem(b1.extract(ir,ic).det(),g0,t)!=0 for ir in combinations(range(3),n0) for ic in combinations(range(3),n0)):break
        total+=n0
    print(a0,pair,total,flush=True)
    assert total>=(8 if pair==(0,1,2) else 9)
print('ALL PASS')
