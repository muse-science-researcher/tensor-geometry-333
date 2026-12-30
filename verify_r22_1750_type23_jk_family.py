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

aa,bb=getJK(j,k)
v0=[q*R.T for q in bb]
def det(*a):return s.factor(M(*[v0[b] for b in a]).det())
p,q=det(0,1,2),det(0,3,4)
C=E*F*(j+2)-E-F**2*(j+2)+F*(j+2)
X=C
Y=2*(k-5)*F*(E-F+1)+5*E
def prim(v):
 den=s.lcm_list([fr(el).as_numer_denom()[1] for el in v]); w=v.applyfunc(lambda el:fr(el*den))
 return (w/s.gcd_list(list(w))).applyfunc(fr)
def special(f,v):
    F0=s.factor_list(s.resultant(v,f,E),F)[1][-1][0]
    ff=fr(-F0.subs(F,0)/F0.coeff(F))
    ee=fr((-f.subs(E,0)/s.diff(f,E)).subs(F,ff))
    return prim(s.Matrix([1,ee,ff]))
pts=[s.Matrix([2*k,-5*j,5]),s.Matrix([5*(j+2),2*(5-k),10])]+[special(f,v) for f in (X,Y) for v in (p,q)]
def linear(pt):
 return s.Matrix.vstack(*[s.kronecker_product(M(*d.T.nullspace()).T,(b*pt).T) for b,d in zip(bb,D)])

mm0=mm(sm(aa)[1](R))
P,Q=[s.factor_list(el,E,F)[1][-1][0] for el in mm0[:2]]
K0=E*F-3*E+4*F
et=(5*j-2*k-1)*t+2*k
ft=(et-t)/2
st={E:et,F:ft}
G=fr(P.subs(st))

wa=M(0*x,k*x-2*j*y,2*j*y)
wb=M(-2*k*x+j*y,0*x,2*k*x)
Z=s.Matrix([(E+1)/(E-2),E/(E-4),1])
P0,P1,P2,P3,P4=[R*aj for aj in aa]
qq=fr((P3*Z)[0]/P3[1]);p0=fr((P4*Z)[0]/P4[0])
wc=M(qq*y-Z,p0*x-Z,Z)
RA=s.Matrix([[1,4,1]]);RB=s.Matrix([[1,2,s.Rational(3,2)]])
den=(E-2)*(E-4)*(2*F-3)*(F-1)
def res(g):return fr(s.resultant(G,g,t))

u=5*j-4*k+10;v=2*(5*j-k+5)
ex=[M(-v*z,u*(x+z),0*z),M(-u*y,v*(x+y),0*z)]
for a0,l0,ii in zip([x+y,x+z,y,z],pts[2:],[1,3,1,3]):
    b1,b2=bb[ii]*l0,bb[ii+1]*l0
    ex.append(a0*prim(b1.cross(b2)).T)
def dot(r0,m0,w0,l0):return fr((r0*m0*w0*l0)[0])

bad=j*k*(j+1)*(j+2)*(k-5)*(2*k-5)*(j-k)*(j+k-1)*(5*j+2*k)
extra=(j-1)*(k-1)*(5*j-4*k+1)*(5*j-2*k-2)*(5*j-2*k-1)*(5*j-k-3)
# common invalid locus
def facts(g):
 return {s.Poly(e,j,k).monic().as_expr() for e,_ in s.factor_list(fr(g).as_numer_denom()[0])[1]}
ban=facts(bad)
def strip(g):return s.prod(facts(g)-ban) if g!=0 else 0
M0=(5*j**2-4*j*k+8*j-2*k-4)*(5*j*k-20*j-4*k*k+8*k+5)
M1=(5*j*j-j*k+4*j-3*k-1)*(5*j*k-15*j-k*k+4*k+5)
M4=5*j*j-15*j*k+15*j-2*k*k-8*k+10
M5=5*j*j-15*j*k+20*j-2*k*k+15*k-25
MS=9*j*k+8*j-13*k
ps=[x,y,x+z,y+z,s.Matrix([j+2,-2*j,2]),s.Matrix([2*k,5-k,5])]
aa0=[dot(RA,T,wa,pt) for pt,T in zip(pts,ex)]
bb0=[dot(RB,T,wb,pt) for pt,T in zip(pts,ex)]

def no_main(poly,pt):
 return not any(all(s.rem(v,poly,j,k)==0 for v in pt.cross(u0)) for u0 in ps)
FA=[{poly for poly in facts(el)-ban if no_main(poly,pt)} for el,pt in zip(aa0,pts)]
FB=[{poly for poly in facts(el)-ban if no_main(poly,pt)} for el,pt in zip(bb0,pts)]

from functools import lru_cache
MA=[facts(el) for el in [M0,M1,M4,M5,MS]]
special=facts(extra)
@lru_cache(None)
def points(a,b):
 for c0 in [0,1,2,3,7,13,17]:
    gb=s.groebner([f0.subs(j,j-c0*k) for f0 in (a,b)],k,j,domain=s.QQ)
    pols=list(gb)
    out=set()
    for f,_ in s.factor_list(pols[-1],j)[1]:
        f=s.Poly(f,j,domain=s.QQ).monic().as_expr()
        if f.has(k):raise ValueError(a,b)
        lin=None
        for p0 in reversed(pols[:-1]):
            pp0=s.rem(p0,f,j)
            if s.degree(pp0,k)==1:lin=pp0;break
        if lin is None:
            poly=s.gcd_list([s.rem(g,f,j) for g in pols])
            if s.degree(f,j)==1 and s.degree(poly,k)>=1:
                lin=s.sqf_part(poly,k)
                if s.degree(lin,k)!=1:break
            else:break
        w0=s.rem(-lin.subs(k,0)*s.invert(lin.coeff(k),f,j),f,j)
        z0=s.rem(j-c0*w0,f,j)
        if any(isa(v,(f,z0,w0)) for v in ban):continue
        out.add((f,z0,w0))
    else:return out
 raise ValueError(a,b)
All=set.union(*FA,*FB,*MA,special)
@lru_cache(None)
def isa(pol,pt):
 f,z0,w0=pt
 return s.rem(pol.subs(k,w0) if z0==j else pol.subs({j:z0,k:w0},simultaneous=True),f,j)==0
def counts():
 out={}
 for a,b in combinations(sorted(All,key=str),2):
    for pt in points(a,b):
        if pt not in out:
            out[pt]={c for c in All if isa(c,pt)}
 return out
def stats(pt,key):
    h0,h1,h4,h5,hs=[int(bool(f&key)) for f in MA]
    A=sum(bool(f&key) for f in FA)
    B=sum(bool(f&key) for f in FB)
    C=sum(bool(f&key) and bool(g&key) for f,g in zip(FA,FB))
    return (h0,h1,h4,h5,hs,A,B,C)

def evals():
 mats=[]
 for ii,pt in enumerate([x,y,ps[4],ps[5]]):
    ns=[prim(tt).reshape(3,3) for tt in linear(pt).applyfunc(fr).nullspace()]
    assert len(ns)==3
    D0=[(E-2)*(2*F-3),(E-4)*(F-1),(E-2)*(F-1),(E-4)*(2*F-3)][ii]
    rows=s.Matrix([[fr((r0*tt*w0*pt)[0]*d).subs(st).expand() for tt in ns] for (r0,w0,d) in [(RA,wa,1),(RB,wb,1),(R,wc,D0)]])
    mats.append(rows)
 return mats
mats=evals()
def minors0(a0,d):
 return [a0.extract(ir,ic).det() for ir in combinations(range(a0.rows),d) for ic in combinations(range(a0.cols),d)]

def wit(f,v1,v2,which):
 # simple witness over a residue field
 ff=s.Poly(f,j).clear_denoms()[1].as_expr()
 for prime in s.primerange(101,2000):
    def cast(el):return int(s.Rational(el).p)*pow(int(s.Rational(el).q),-1,prime)%prime
    def reduce0(mt):return mt.applyfunc(cast)
    for j0 in range(prime):
        if ff.subs(j,j0)%prime or not ff.diff(j).subs(j,j0)%prime:continue
        sub={j:cast(s.S(v1).subs(j,j0)),k:cast(s.S(v2).subs(j,j0))}
        if not bad.subs(sub)%prime:continue
        p1=fr(p).as_numer_denom()[0].subs(sub)
        q1=fr(q).as_numer_denom()[0].subs(sub)
        rr=s.Poly(s.resultant(p1,q1,E),F,modulus=prime)
        pts0=[reduce0(el.subs(sub)) for el in ps+pts]
        if any(el==s.zeros(3,1) for el in pts0):continue
        for u0 in range(prime):
            if rr.eval(u0)!=0:continue
            eq=s.Poly(p1.subs(F,u0),E,modulus=prime)
            for e0 in range(prime):
                if eq.eval(e0) or q1.subs({E:e0,F:u0})%prime:continue
                sub2={E:e0,F:u0}
                if not s.Matrix([p1,q1]).jacobian([E,F]).det().subs(sub2)%prime:continue
                pt=s.Matrix([1,e0,u0])
                if any(reduce0(el.cross(pt)).is_zero_matrix for el in pts0):continue
                r0,w0=[(RA,wa),(RB,wb)][which]
                mat=reduce0(linear(pt).subs(sub).col_join(s.kronecker_product(r0,(w0*pt).T).subs(sub)))
                if len(s.polys.matrices.DomainMatrix.from_Matrix(mat).convert_to(s.GF(prime)).rref()[1])==9:
                    return prime,j0,e0,u0
 raise AssertionError((f,v1,v2,which))

def lines():
 for pol,drop in [(j-1,t-1),(k-1,t),(5*j-k-3,t-2),(5*j-4*k+1,t+1),(5*j-2*k-1,1),(5*j-2*k-2,1)]:
    sub={k:s.solve(pol,k)[0]} if pol.has(k) else {j:1}
    par=j if pol.has(k) else k
    Q0=fr(G.subs(sub)/drop).expand()
    lc=Q0.coeff(t,2)
    assert s.degree(Q0,t)==2
    def fac(v):
        if v==0:return {0}
        return {s.Poly(q0,par).monic().as_expr() for q0,_ in s.factor_list(fr(v).as_numer_denom()[0],par)[1]}
    ban1=fac(bad.subs(sub))
    def fail(vs):return fac(s.gcd_list([fr(v).as_numer_denom()[0] for v in vs]))-ban1
    assert not fac(s.gcd_list(s.Poly(Q0,t).all_coeffs()))-ban1
    print('line',pol,flush=True)
    for typ in [(0,1),(0,),(1,)]:
        risks=[]
        for v0 in mats:
            a0=v0.subs(sub)
            w0=a0[2,:]
            if len(typ)==1:
                w0=w0.applyfunc(lambda el:(lc*el-el.coeff(t,2)*Q0).expand())
                a1=a0[list(typ),:].col_join(w0.subs(t,0)).col_join(w0.diff(t))
                for d in range(1,4):risks.append(fail(minors0(a1,d)))
            else:
                for d in range(1,4):risks.append(fail([s.resultant(Q0,v,t) for v in minors0(a0,d)]))
        for pa,pb in zip(aa0,bb0):
            risks.append(fail([v.subs(sub) for v in [pa,pb] if True][0 if 0 in typ else 1:2 if 1 in typ else 1]))


        for fac0 in (set.union(*risks)|{1})-{0}:
            loss=sum(fac0 in r0 or 0 in r0 for r0 in risks)
            if loss<=4:continue
            if pol in (5*j-2*k-1,5*j-2*k-2) and len(typ)==1 and fac0 in fac(lc):continue
            if fac0!=1 and s.degree(fac0,par)==1:
                val=s.solve(fac0,par)[0]
                jk=tuple(s.S(v).subs(sub).subs(par,val) for v in [j,k])
                if jk in [(1,2),(1,s.Rational(3,2)),(s.Rational(3,5),1),(s.Rational(4,5),1)]:
                    gg=G.subs(dict(zip((j,k),jk)))
                    assert s.degree(gg,t)==2
                    for tt0 in s.solve(gg,t):
                        row=R.subs(st).subs({j:jk[0],k:jk[1],t:tt0})
                        assert row==RA or row==RB or row[2]*(row[1]+4)==3*row[1]
                    continue
            assert loss==5 and par==j and fac0!=1 and pol in (5*j-k-3,5*j-4*k+1)
            print('special witness',fac0,wit(fac0,j,sub[k],typ[0]),flush=True)
def strp(f):
 if f==0:return 0
 return s.prod(facts(f)-ban-special)
def ggg():
 fl=[]
 fs1=set.union(*MA[:4])
 def uc(poly):
    return {s.Poly(u0,j,domain=s.QQ).monic().as_expr() for u0,_ in s.factor_list(poly,j)[1] if u0.has(j)}-ban-special
 for i0,(pt,T) in enumerate(zip(pts,ex)):
    v=fr(dot(R,T,wc,pt)*den).subs(st).expand()
    pols=s.Poly(s.prem(v,G,t),t).all_coeffs()
    g0=fr(s.gcd_list(pols))
    assert all(not no_main(a0,pt) for a0 in facts(g0)-ban-special)
    ar=[strp(fr(f/g0)) for f in pols]
    gb=s.groebner(ar,k,j,order="grevlex",domain=s.QQ).fglm("lex")
    ar=list(gb)
    fl.append((uc(ar[-1]),ar))
    print(i0,'done',flush=True)
 for i0,(us,ar) in enumerate(fl):
    for f in us:
        gb=s.groebner(ar+[f],k,j,domain=s.QQ)
        for p0 in gb:
            if not p0.has(k):continue
            if s.degree(p0,k)==1:
                w=s.rem(-p0.subs(k,0)*s.invert(p0.coeff(k),f,j),f,j)
                pt=f,j,w
                if any(isa(el,pt) for el in ban|special):break


                raise AssertionError((f,w))
        else:
            assert f==j+s.Rational(2,3) and gb.reduce((3*k-5)**2)[1]==0
def checknormal():
 sel=set.union(*MA,*FA,*FB)
 assert not (sel & (ban|special))
 for f0 in sel:
    assert sum(f0 in a0 for a0 in FA)<=2 and sum(f0 in a0 for a0 in FB)<=2
    assert not any(f0 in a0 and f0 in b0 for a0,b0 in zip(FA,FB))
    assert sum(f0 in a0 for a0 in MA)<=1
    if any(f0 in a0 for a0 in MA): assert not any(f0 in a0 for a0 in FA+FB)
 seen=set();num=[0,0,0];pr=[]
 for a0,b0 in combinations(sorted(sel,key=str),2):
    for pt in points(a0,b0):
        if pt in seen:continue
        seen.add(pt)
        if any(isa(el,pt) for el in special):continue
        ky={v for v in sel if isa(v,pt)}
        h0,h1,h4,h5,hs,A,B,C=stats(pt,ky)
        mu0,mu1=[len(l&ky) for l in MA[:2]]
        risk=[h0+h1+h4+h5+C,mu0+2*h1+h4+h5+A,2*h0+mu1+h4+h5+B]
        num=[max(u,v) for u,v in zip(num,risk)]
        assert risk[0]<=2 and max(risk[1:])<=3 and mu0+mu1+h4+h5<=2
        assert not (hs and C)
 print('max',num,len(seen))

def nonzero(v,allow=ban):
    assert v!=0 and not facts(v)-allow and not facts(1/v)-allow,fr(v)
def nums(vs):
    return [fr(v).as_numer_denom()[0] for v in vs]
def empty(vs):
    # Enlarge after removing factors known to be units.
    ar=[strip(el) for el in vs if el!=0]
    gb=list(s.groebner(ar,k,j,domain=s.QQ))
    assert not gb[-1].has(k),gb
    for a0 in facts(gb[-1])-ban:
        if s.degree(a0,j)==1:
            v=s.solve(a0,j)[0]
            d0=s.gcd_list([el.subs(j,v) for el in gb])
            assert d0!=0 and not facts(d0)-facts(bad.subs(j,v)),(a0,d0)
        else:
            raise AssertionError(a0)
def lefttest():
    assert fr((rr.T.subs(pp)*aa[0]*vv.subs(pp))[0]+(j+k-1)*t*(t-4)*(t-2)*(t+1)/12)==0
    cc=[]
    for ai,bi,li,di in zip(aa,bb,U,D):
        mat=M(ai*bi*li,di)
        nonzero(mat.det())
        cc.append(li*mat.inv()[:2,:])
    nonzero(aa[0].det());nonzero(bb[0].det())
    def out(idx,ll):
        return s.Matrix.vstack(*[((ll if u==idx else 0*x)-cc[u]*aa[idx]*bb[u]*ll).T for u in range(5)]).applyfunc(fr)
    empty(minors0(M(out(1,x),out(2,y)),5))
    outF=M(out(3,y),out(4,x))
    empty([outF.extract(ii,jj).det() for ii in [(1,2,3),(2,3,4)] for jj in combinations(range(6),3)])
    print('output ranks PASS',flush=True)
    for i0,l0 in enumerate(ps):
        for v0 in ps[:i0]:empty(l0.cross(v0))
        mat=linear(l0).applyfunc(fr)
        if i0<4:
            b0=mat.subs({j:3,k:7});col=list(b0.rref()[1]);row=list(b0[:,col].T.rref()[1])
            assert len(col)==6
            nonzero(mat[row,col].det(method='domain-ge'))
            vecs=[prim(w).reshape(3,3) for w in mat.nullspace()]
            assert len(vecs)==3
            vmat=M(*[v.reshape(9,1) for v in vecs])
            piv=list(vmat.T.subs({j:3,k:7}).rref()[1])
            empty(minors0(vmat,3))
        else:
            col=[u for u in range(9) if u%3!=i0-4]
            assert mat[:,[u for u in range(9) if u not in col]].is_zero_matrix
            idx=[(0,1,2,3,4,8),(0,1,2,3,4,9),(0,1,2,3,6,7),(0,1,2,3,4,6),(0,1,2,3,4,7),(0,1,2,4,6,7),(0,1,3,4,5,7),(0,1,3,4,5,9)]
            empty([mat[list(ss),col].det(method='domain-ge') for ss in idx])
    for ij in [(E,F),(F,E)]:empty(s.Poly(s.resultant(p,q,ij[0]),ij[1]).all_coeffs())
    # p,q not both divisible by the infinity equation.
    nonzero(q.expand().coeff(F,3))
    for f0 in [X,Y]:
        for u0 in [p,q]:empty(s.Poly(s.resultant(f0,u0,E),F).all_coeffs())
    for a0,b0 in [(p,5*E+(k-5)*F),(q,2*k*F-5)]:
        empty(s.Poly(s.resultant(a0,b0,E if b0.has(E) else F),F if b0.has(E) else E).all_coeffs())
    for ii,(pt,tt) in enumerate(zip(pts,ex)):
        empty(pt)
        assert (linear(pt)*tt.reshape(9,1)).applyfunc(fr)==s.zeros(10,1)
        if ii>=2:
            assert fr((X if ii<4 else Y).subs({E:pt[1]/pt[0],F:pt[2]/pt[0]}))==0
    for idx in (0,1):
        l0=pts[idx]
        for r0,ix in [(X,4+idx),(Y,5-idx)]:
            g0=fr(r0.subs({E:l0[1]/l0[0],F:l0[2]/l0[0]}))
            assert all(not no_main(f0,l0) for f0 in facts(g0)-ban)
    empty(pts[0].cross(pts[1]))
    for ii,jj in combinations(range(6),2):
        assert pts[ii].cross(pts[jj])!=s.zeros(3,1)
    for l0 in pts:
        assert all(l0.cross(v0)!=s.zeros(3,1) for v0 in ps)
    print('left fibres and sections PASS',flush=True)
def righttest():
    m1=[fr(v0/(E*F)**2) for v0 in mm(sm(aa)[1](s.Matrix([[0,E,F]])))[:2]]
    nonzero(s.Matrix(m1).jacobian([E,F]).det())
    for el,f0 in zip(mm0,[P*(E-2)*(2*F-3),Q*(E-4)*(F-1),Q*(F-1)*(E-2*F-1),P*(2*F-3)*(E-2*F),P*(E-2)*(E-2*F-1),Q*(E-4)*(E-2*F)]):
        assert fr(el/f0).free_symbols<={j,k}
        nonzero(fr(el/f0))
    line=(-5*j+2*k+2)*E+(10*j-4*k-2)*F-2*k
    assert fr(3*P-4*Q-K0*line)==0 and fr(line.subs(st))==0
    for r0,w0 in [(RA,wa),(RB,wb)]:
        assert (make_jac(aa,U)(r0)*w0.reshape(9,1)).applyfunc(fr)==s.zeros(10,1)
        assert not facts(s.gcd_list(nums(minors0(sm(aa)[1](r0),4))))-ban
        nonzero(line.subs({E:r0[1],F:r0[2]}),ban|special)
    for pt0 in [y,z]:
        mat=make_jac(aa,U)(pt0.T)
        mat0=mat.subs({j:3,k:7});co=list(mat0.rref()[1]);ro=list(mat0[:,co].T.rref()[1])
        assert len(co)==6
        nonzero(mat[ro,co].det(method='domain-ge'))
    for f0 in [G.expand().coeff(t,3),s.prod(res(q0.subs(st)) for q0 in [E-2,E-4,2*F-3,F-1])]:nonzero(f0,ban|special)
    print("right enumeration PASS",flush=True)
    for ll,fx in [(0,M0),(1,M1)]:
        bf=mats[ll][1-ll,:];v1=mats[ll][2,:]
        assert bf[0]==0 and mats[ll][ll,:].is_zero_matrix
        nonzero(bf[1])
        mat=s.Matrix.vstack(*[v1.applyfunc(lambda el:el.coeff(t,u0)) for u0 in range(3)])
        assert (s.Matrix([[1,t,t*t]])*mat-v1).applyfunc(fr).is_zero_matrix
        nonzero(fr(mat.det()/fx),ban|special)
        for f0 in facts(fx):
            assert list(s.groebner([f0,f0.diff(j),f0.diff(k)],j,k))==[1]
        nonzero(res(v1[0]),ban|special|MA[ll])
        b0,b1,b2,b3=s.Poly(G,t).all_coeffs()
        p1=-b1/b0-t;p2=b2/b0-p1*t
        det0=fr((s.Matrix([[1,0,-p2],[0,1,p1]])*mat).col_join(bf).det())
        normdet=res(det0.as_numer_denom()[0])
        assert normdet!=0 and all(s.Poly(el,j,k).monic().as_expr() in ban|special|MA[ll] for el,_ in s.factor_list(normdet)[1])
        print("norm PASS",ll,flush=True)
        nonzero(det0.as_numer_denom()[1],ban|special)
        # AB collinear with G
        tt=s.solve((E+4*F-8).subs(st),t)[0]
        K1=-8*j/(9*j-13)
        checks=[fr(el.subs(t,tt).subs(k,K1)) for el in (v1[0],bf[1]*v1[2]-bf[2]*v1[1])]
        gcd=fr(s.gcd_list(nums(checks)))
        assert not facts(gcd)-facts((j-1)*(3*j-2)*(3*j+1)*(33*j-13)*(3*j-1)*(21*j-13))
    for el,mask in [(2*E-3*F-1,MA[2]),(3*E-8*F,MA[3]),(E+4*F-8,MA[4])]:
        nonzero(res(el.subs(st)),ban|special|mask)
        sol=s.solve(s.Poly(el.subs(st),t).all_coeffs(),[j,k],dict=True)
        assert len(sol)==1 and (bad*extra).subs(sol[0])==0
    for ll,f0 in [(2,j*(2*E-3*F-1)),(3,-k*(3*E-8*F))]:
        a0=mats[ll]
        for ix,r0 in enumerate([RA,RB]):
            nonzero(a0[ix,0])
            assert (a0[ix,:]-a0[ix,0]*r0).applyfunc(fr).is_zero_matrix
        assert (a0[2,:]-(f0*R).subs(st)).applyfunc(fr).is_zero_matrix
    for u0 in [s.Rational(2,3),-s.Rational(1,3),s.Rational(1,3),s.Rational(13,33),s.Rational(13,21)]:
        print('AB witness',u0,wit(j-u0,u0,-8*u0/(9*u0-13),0),flush=True)
    print('right PASS',flush=True)

if __name__=="__main__":
    righttest()
    lefttest()
    checknormal()
    lines()
    ggg()
    print("ALL PASS (5*j+2*k != 0)")
