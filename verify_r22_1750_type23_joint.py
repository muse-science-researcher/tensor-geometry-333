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
def row3(f0):return [1,fr(2*(k-5)*f0*(f0-1)/(2*(k-5)*f0+5)),fr(f0)]
def cr(p,q):return p.cross(q)
aa,bb=getJK(1,k)
K=make_jac([v0.T for v0 in bb],[M(*v0.T.nullspace()) for v0 in D])
pts=[[1,0,0],[0,1,0],[1,0,1],[0,1,1],[3,-2,2],[2*k,5-k,5],[2,-3,-2],[2*k,-5,5],[15,2*(5-k),10],row3(10*k/(13*k-5)),row3((10*k**2-65*k+25)/(16*k**2-90*k+50))]

Q=2*E**2*k**2-5*E**2*k+3*E**2-6*E*k**2+16*E*k-12*E-4*k**2+8*k
fv=((2*k-3)*E-2*k)/(4*(k-2))
def rem(t0):
 num,den=s.cancel(t0).as_numer_denom()
 return s.factor(s.rem(num*s.invert(den,Q,E),Q,E))
def norm(t0):return s.factor(s.resultant(t0,Q,E))
# Z=(E+1)/(E-2), E/(E-4),1; q=-? P3 Z/P3y; p=P4 Z/P4x
Z=s.Matrix([(E+1)/(E-2),E/(E-4),1])
P0,P1,P2,P3,P4=[s.Matrix([[1,E,fv]])*aj for aj in aa]
qq=(P3*Z)[0]/P3[1];p0=(P4*Z)[0]/P4[0]
Wc=M(qq*y-Z,p0*x-Z,Z).applyfunc(rem)
def lp(pt):return s.Matrix(pt)
Wr=M(0*x,k*x-2*y,2*y) # at k3 example wv=(3,-2),ww=(0,2)
Ws=M(-2*k*x+y,0*y,2*k*x)

Rs=[s.Matrix([[1,4,1]]),s.Matrix([[1,2,s.Rational(3,2)]]),s.Matrix([[1,E,fv]])]
Ws0=[Wr,Ws,Wc]
def prim(v):
    den=s.lcm_list([fr(el).as_numer_denom()[1] for el in v]); w=v.applyfunc(lambda el:s.cancel(el*den))
    return (w/s.gcd_list(list(w))).applyfunc(s.cancel)
ps=[prim(s.Matrix(pt)) for pt in pts]
def factors(v):
    return {s.factor(a0) for a0,b0 in s.factor_list(v,k)[1]}
def vanish(vs):
    return factors(s.gcd_list(vs)) if any(vs) else {'all'}

def bases():

 T0=[]
 for pt in ps[:7]:
    T0.append([prim(ee).reshape(3,3).T for ee in K(pt.T).applyfunc(fr).nullspace()])
 T0+=[[prim(s.Matrix([[0,4*k-15,0],[0,0,0],[-2*(k-10),4*k-15,0]]))],
      [prim(s.Matrix([[0,2*(k-10),0],[-(4*k-15),2*(k-10),0],[0,0,0]]))],
      [prim(y*s.Matrix([[(13*k-5)/(2*k+5),2*k*(3*k-5)/(4*k**2-13*k+5),1]]))],
      [prim(z*s.Matrix([[2*(8*k-5)/(2*k+5),k*(3*k-5)/(k**2-8*k+5),1]]))]]
 return T0
def clean(v,exclude):
    assert v!=0
    return {s.Poly(q,k).monic().as_expr() for q in factors(v) if s.gcd(q,exclude,k)==1}
bad=k*(k-1)*(k-5)*(2*k-5)
special=bad*(2*k+5)
other=special*(k-2)*(2*k-3)
def numerator(t0):return s.cancel(t0).as_numer_denom()[0]
def junk(vs,exclude=special):
    return clean(s.gcd_list([numerator(el) for el in vs]),exclude)
def composite():
    a1,b1,c0=data({**pp,m:-1,n:2,h:-k,i:2*k})
    assert s.factor((rr.T*aa[0]*vv)[0].subs(pp))==-k*t*(t-4)*(t-2)*(t+1)/12 or s.cancel((rr.T*aa[0]*vv)[0].subs(pp)+k*t*(t-4)*(t-2)*(t+1)/12)==0
    assert aa[0].det()==k and bb[0].det()==-2
    for a2,b2,ui,di in zip(aa,bb,U,D):
        assert not junk([M(a2*b2*ui,di).det()],bad)
    for pairs,idx,goal in [([(1,x),(2,y)],[0,1,2,3,4],s.Rational(5,9)), ([(3,y),(4,x)],[0,2,3,4,5],s.Rational(25,96))]:
        tab=M(*[s.eye(5)[:,jj]*v.T-s.Matrix.vstack(*[(c0[j1]*aa[jj]*bb[j1]*v).T for j1 in range(5)]) for jj,v in pairs]).applyfunc(fr)
        assert fr(tab[:,idx].det(method='domain-ge'))==goal
    print('double inputs PASS',flush=True)
def right_check():
    jr=sm(aa)[1]
    cub=[max(s.factor_list(v0)[1],key=lambda a:s.Poly(a[0],E,F).total_degree())[0] for v0 in mm(jr(R))[:2]]
    a0,b0=cub
    prods=[(E-2)*(2*F-3)*a0,(E-4)*(F-1)*b0,(F-1)*(E-2*F-1)*b0,
           (2*F-3)*(E-2*F)*a0,(E-2)*(E-2*F-1)*a0,(E-4)*(E-2*F)*b0]
    for pol,g0 in zip(mm(jr(R)),prods):
        val=fr(pol/g0)
        assert not val.has(E,F) and not junk([val],bad)
    h0=s.Symbol('H0')
    gb=s.groebner([a0,b0,1-h0*k*(E*F+4*F-3*E)],h0,F,E,k,order='lex')
    for v0 in (Q,4*(k-2)*F-(2*k-3)*E+2*k):assert gb.reduce(v0)[1]==0
    for v0,ee in [(2,4),(s.Rational(3,2),2)]:
        assert s.factor(Q.subs(k,v0).subs(E,ee))==0
    assert s.factor(Q.subs(k,2))==E*(E-4)
    assert fr(Q.subs(k,s.Rational(3,2))/(E-2))!=0 and not fr(Q.subs(k,s.Rational(3,2))/(E-2)).has(E)
    assert s.gcd(a0.subs({k:2,E:4}),b0.subs({k:2,E:4}),F).as_poly(F).degree()==2
    assert s.gcd(a0.subs({k:s.Rational(3,2),F:s.Rational(3,2)}),b0.subs({k:s.Rational(3,2),F:s.Rational(3,2)}),E).as_poly(E).degree()==2
    for r0,w0 in zip(Rs[:2],Ws0[:2]):
        assert cancel(make_jac(aa,U)(r0)*w0.reshape(9,1)).is_zero_matrix
        A=jr(r0)
        assert not junk([A[list(u0),list(v0)].det() for u0 in combinations(range(6),4) for v0 in combinations(range(5),4)],bad)
    for el in [E-2,E-4,fv-1,2*fv-3,E*fv+4*fv-3*E]:
        assert not junk([norm(el)],other)
    assert all(rem(u0)==0 for u0 in make_jac(aa,U)(Rs[2])*Wc.reshape(9,1))
    for el in Wc:
        assert not clean(s.cancel(el).as_numer_denom()[1],other)
    print('right cover PASS',flush=True)
def left_check():
    vals=minors(K(R))
    # Use the labelled factors below to avoid relying on factor order.
    labels=[3*F - 2,
3*E*F - E - 3*F**2 + 3*F,
5*E + F*k - 5*F,
2*E*F*k - 10*E*F + 5*E - 2*F**2*k + 10*F**2 + 2*F*k - 10*F,
10*E**2*F*k - 10*E**2*k - 6*E*F**2*k + 7*E*F*k + 15*E*F - 5*E*k - 5*E - 4*F**3*k + 9*F**2*k - 15*F**2 - 5*F*k + 15*F,
E + F,
2*F*k - 5,
30*E**2*F*k - 30*E**2*F - 20*E**2*k + 10*E**2 - 36*E*F**2*k + 60*E*F**2 + 37*E*F*k - 40*E*F - 10*E*k + 6*F**3*k - 30*F**3 - 6*F**2*k + 30*F**2,
24*E*F**2*k - 48*E*F*k + 15*E*F + 20*E*k - 5*E - 24*F**3*k + 59*F**2*k - 15*F**2 - 45*F*k + 15*F + 10*k,
E - 2*F + 2,
10*E**3*k - 30*E**2*F + 5*E**2*k + 10*E**2 - 16*E*F**2*k + 60*E*F**2 + 7*E*F*k - 40*E*F + 6*F**3*k - 30*F**3 - 6*F**2*k + 30*F**2]
    pats=[[0, 1, 2, 3, 4], [5, 6, 1, 3, 7], [1, 2, 4, 8], [6, 1, 4, 7], [5, 3, 4, 7], [9, 1, 2, 3, 4], [1, 2, 4, 7], [6, 1, 10, 7], [0, 3, 4, 7], [9, 6, 1, 3, 7]]

    for val,pat in zip(vals,pats):
        ratio=fr(val/s.prod(labels[i0] for i0 in pat))
        assert not ratio.has(E,F) and not junk([ratio],bad)
    pairs=[*combinations([1,3,4,7],2),(2,7),(4,6),(0,5),(2,6),(0,9),(5,9)]
    for bits in range(2**11):
        if all(any(bits>>u0&1 for u0 in pat) for pat in pats):
            assert any(bits>>a0&1 and bits>>b0&1 for a0,b0 in pairs)
    for a0,b0 in pairs:
        for X,Y in [(E,F),(F,E)]:
            poly=s.resultant(labels[a0],labels[b0],X)
            assert not junk(s.Poly(poly,Y).all_coeffs())
    assert not junk([s.Poly(v,E,F).coeff_monomial(E**a0*F**(9-a0)) for v in vals for a0 in range(10)],bad)
    print('finite left support PASS',flush=True)
    f0=104*k**2-1180*k+4525
    assert s.Poly(f0,k).is_irreducible
    ll=6*F**2*k**2-14*F**2*k-8*F*k**2+23*F*k-5*F+5*k**2-20*k+15
    e0=(8*F*k-20*F-5*k+15)/(10*(k-2))
    for jj in [4,7]:assert s.rem(numerator(labels[jj].subs(E,e0)),ll,F,domain=s.QQ.frac_field(k))==0
    # A simple residue point lifts to characteristic zero.
    assert f0.subs(k,28)%37==0 and s.diff(f0,k).subs(k,28)%37!=0
    assert ll.subs({k:28,F:7})%37==0 and s.diff(ll,F).subs({k:28,F:7})%37!=0
    mod=lambda q0:int(q0.p)*pow(int(q0.q),-1,37)%37
    assert mod(e0.subs({k:28,F:7}))==8
    ell=s.Matrix([1,8,7])
    assert all(any(mod(el) for el in ell.cross(pt.subs(k,28))) for pt in ps)
    aug=K(ell.T).col_join(s.Matrix([[(Rs[0]*W.T*Wr*ell)[0]]]).jacobian(list(W))).subs(k,28).applyfunc(mod)
    assert any(aug[list(idx),:].det()%37 for idx in combinations(range(11),9))
    print('extra root at determinant exception PASS',flush=True)

def joint():
    mats=bases()
    collisions=[]
    for j0,l in enumerate(ps):
        assert s.gcd_list(list(l)) in (1,-1)
        coll=set()
        for jj in range(j0):
            hits=junk(list(l.cross(ps[jj])))
            if j0<7:assert not hits
            if jj<7:coll.update(hits)
        collisions.append(coll)
        for tt in mats[j0]:assert cancel(K(l.T)*tt.T.reshape(9,1)).is_zero_matrix
        if j0>=7:
            assert not junk(list(mats[j0][0]))
            continue
        T=M(*[tt.reshape(9,1) for tt in mats[j0]])
        assert not junk([T[list(idx),:].det() for idx in combinations(range(9),T.cols)])
        H=K(l.T).applyfunc(fr)
        cols=list(H.rref()[1]); rows=list(H[:,cols].T.rref()[1])
        assert len(cols)==9-T.cols
        for poly in junk([H[rows,cols].det(method='domain-ge')]):
            assert s.degree(poly,k)==1
            assert H.subs(k,s.solve(poly,k)[0]).rank()==len(cols)
    for j0 in range(7,11):
        for jj in range(7,j0):
            assert junk(list(ps[j0].cross(ps[jj])))<=collisions[j0]&collisions[jj]
    print('left sections and coincidences PASS',flush=True)
    pairtypes=[(0,1),(0,2),(1,2),(2,3)]
    losses={typ:{} for typ in pairtypes}
    for jj in [0,1,4,5,6,7,8,9,10]:
        blocks=[s.Matrix([[fr((r0*tt*w0*ps[jj])[0]) for tt in mats[jj]]]) for r0,w0 in zip(Rs,Ws0)]
        blocks[2]=blocks[2].applyfunc(rem)
        for q0 in blocks[2]:
            assert not clean(s.cancel(q0).as_numer_denom()[1],other)
        for a0,b0 in pairtypes:
            u0=blocks[a0];v0=blocks[b0] if b0!=3 else blocks[2].applyfunc(lambda p:s.diff(p,E))
            w0=s.Matrix.vstack(u0,v0)
            ex=special if b0==1 else other
            if jj<7 and b0!=3:
                # The nonzero rational row gives at least one.
                rat=[bl for bl in (u0,v0) if not bl.has(E) and not bl.is_zero_matrix]
                if rat: assert any(not junk(list(bl),ex) for bl in rat)
                if (jj==0 and a0==0) or (jj==1 and (a0==1 or b0==1)):
                    if b0==1: assert rat
                    else:
                        for pol in junk([norm(el) for el in v0],ex):
                            losses[a0,b0][pol]=losses[a0,b0].get(pol,0)+1
                    continue
                assert rat
            vals=[w0[:,idx].det() for idx in combinations(range(w0.cols),2)] if w0.cols>1 else list(w0)
            if b0==3:vals=[rem(el) for el in vals]
            roots=junk([norm(el) if el.has(E) else el for el in vals],ex)
            if jj>=7:
                assert roots<=collisions[jj]
            else:
                for pol in roots:
                    losses[a0,b0][pol]=losses[a0,b0].get(pol,0)+(2 if b0==3 else 1)
    assert losses[0,1]=={s.Poly(104*k**2-1180*k+4525,k).monic().as_expr():1}
    for typ in pairtypes:
        print('pair',typ,'maximum rank loss',max(losses[typ].values(),default=0))
        assert max(losses[typ].values(),default=0)<=(2 if typ==(2,3) else 1)
    print('finite-family pair bounds PASS',flush=True)

def at_three():
    p0=3
    K0=lambda r:K(r).subs(k,p0)
    g=s.groebner(minors(K0(R)),F,E,order='grevlex').fglm('lex')
    pts0=[]
    for q0,_ in s.factor_list(g[-1],E)[1]:
        assert s.degree(q0,E)==1
        e0=s.solve(q0,E)[0]
        zz=s.gcd_list([el.subs(E,e0) for el in g])
        for zz0,_ in s.factor_list(zz,F)[1]:
            assert s.degree(zz0,F)==1
            pts0.append(s.Matrix([1,e0,s.solve(zz0,F)[0]]))
    assert s.Poly(s.gcd_list(minors(K0(s.Matrix([[0,1,F]])))),F).monic().as_expr().expand()==(F**3*(F-1)**3).expand()
    assert K0(z.T).rank()==9
    pts0 += [y,y+z]
    basis=[]
    for ell in pts0:
        basis.append(M(*[s.kronecker_product(ell,v) for v in K0(ell.T).nullspace()]))
    assert sorted(b.cols for b in basis)==[1]*4+[2]+[3]*6
    vs=[s.kronecker_product(r.T,w.reshape(9,1)).subs(k,p0) for r,w in zip(Rs[:2],Ws0[:2])]
    for st,expected in [([0],16),([1],16),([0,1],12)]:
        cols=[]
        for L in basis:
            eq=M(*[vs[jj] for jj in st]).T*L[perm,:]
            cols.extend([L*v0 for v0 in eq.nullspace()])
        assert len(cols)==M(*cols).rank()==expected
        print('k=3',st,'span',expected)
    assert s.discriminant(Q.subs(k,3),E)!=0

def infinite():
    p0=-s.Rational(5,2)
    K0=lambda r:K(r).subs(k,p0)
    gc=3*E*F-E-3*F**2+3*F
    fs=[s.exquo(el,gc,E,F) for el in minors(K0(R))]
    G=s.groebner(fs,F,E,order='grevlex').fglm('lex')
    q0=1044*E**2-164*E+605
    assert s.Poly(q0,E).is_irreducible
    assert fr(G[-1]/(E**2*(E-1)*(2*E+3)**4*(3*E+2)**3*q0)).is_Rational
    for e0,values in [(0,[0,1]),(1,[-1,s.Rational(2,3)]),(-s.Rational(3,2),[-1]),(-s.Rational(2,3),[s.Rational(2,3)])]:
        poly=s.gcd_list([g.subs(E,e0) for g in G])
        assert set(s.solve(poly,F))==set(values)
    f0=9*E/8+s.Rational(11,16)
    assert s.gcd(G[-2].coeff(F),q0,E)==1
    assert all(s.rem(g.subs(F,f0),q0,E)==0 for g in G)
    assert s.rem(gc.subs(F,f0),q0,E)!=0
    bulk=K0(s.Matrix([[1,E,f0]]))
    assert any(s.rem(bulk[list(ii),list(jj)].det(method='domain-ge'),q0,E)!=0 for ii in combinations(range(10),8) for jj in combinations(range(9),8))
    assert s.Poly(s.gcd_list(minors(K0(s.Matrix([[0,1,F]])))),F).monic().as_expr().expand()==(F**3*(F-1)**3).expand()
    assert K0(z.T).rank()==9
    l0=s.Matrix([3*F-1,3*F*(F-1),F*(3*F-1)])
    a0=s.Matrix([[2*(F+1),-5*(F-1)*(3*F-2),(F+1)*(3*F-2)]])
    assert (K0(l0.T)*(x*a0).T.reshape(9,1)).applyfunc(s.expand).is_zero_matrix
    assert not s.gcd_list(list(l0)).has(F) and not s.gcd_list(list(a0)).has(F)
    q=Q.subs(k,p0)
    assert s.Poly(q,E).is_irreducible
    v=[(r.subs(k,p0),w.subs(k,p0)) for r,w in zip(Rs,Ws0)]
    v.append(tuple(el.subs(E,-E-q.coeff(E,1)/q.coeff(E,2)) for el in v[2]))
    pairs=[(0,1),(0,2),(1,2),(2,3)]
    pols=[s.expand((a0*w*l0)[0]) for r,w in v]
    for pol in pols[:2]:
        assert fr(pol/(F*(F-1)*(3*F-1))).is_Rational and pol!=0
    assert s.gcd(pols[2].coeff(E,1),pols[2].coeff(E,0),F).as_poly(F).degree()<=1
    for pair in pairs:
        cap=0
        for j0,l in enumerate([l1.subs(k,p0) for l1 in ps[:6]]+[s.Matrix([1,1,-1]),s.Matrix([3,3,2])]):
            ns=K0(l.T).nullspace()
            assert len(ns)==(3 if j0<6 else 1)
            eq=s.Matrix([[(v[jj][0]*col.reshape(3,3).T*v[jj][1]*l)[0] for col in ns] for jj in pair])
            rank=int(any(s.rem(el,q,E)!=0 for el in eq))
            if any(s.rem(eq[:,idx].det(),q,E)!=0 for idx in combinations(range(eq.cols),2)):rank=2
            cap+=len(ns)-rank
        cap+=2+int(pair==(2,3))
        assert cap<=14
        print('conic',pair,'upper',cap)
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

    delta=eta*rho-eta*xi+eta-rho*xi
    for v0,goal in [(v1,2*eta*tau**2*(eta-1)*(2*xi-1)*delta/(rho**2*xi*(rho+1)**2)),
                    (v2,2*tau**2*xi*(2*eta-1)*(xi-1)*delta/(eta*rho**2*(rho+1)**2))]:
        assert s.cancel(s.hessian(v0,[i,n,o]).det()-goal)==0
    assert s.cancel(v1.expand().coeff(i,2)+eta*(eta-1)*(eta-xi)/(rho*xi))==0
    assert v2.expand().coeff(i,2)==0
    f,g0=[s.Poly(v.subs({eta:2,xi:s.Rational(8,5),rho:3,tau:2}),i,n,o,domain=s.QQ) for v in [v1,v2]]
    assert s.gcd(f,g0).total_degree()==0
    trans={xi:1-xi,eta:1-eta,rho:-1-rho,tau:-tau,o:-o,m:n,n:m,h:i,i:h}
    X=M(x,z,y); Z0=M(y,x,-x-y-z)
    for j0,j1 in enumerate([0,3,4,1,2]):
        assert cancel(AA[j0].xreplace(trans)-X*AA[j1]).is_zero_matrix
        assert cancel(BB[j0].xreplace(trans)-(-1 if j0==0 else 1)*BB[j1]*Z0).is_zero_matrix
    print('reflection and base dimension PASS',flush=True)

if __name__=='__main__':
    rank4_check()
    composite()
    right_check()
    left_check()
    joint()
    at_three()
    infinite()
    print('ALL PASS')
