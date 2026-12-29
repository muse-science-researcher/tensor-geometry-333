"""Exact degeneration tests for 8336. Python 3, SymPy. Run without -O."""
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
def rational_mod(t,p):
    num,den=s.fraction(s.cancel(t))
    return int(num)*pow(int(den),-1,p)%p
def solve_chart(jac,p):
    # The last two projective charts are tested independently.
    pp=lambda f:s.Poly(f,E,modulus=p)
    ms=minors(jac(R))
    G=s.groebner(ms,F,E,modulus=p,order='grevlex')
    assert G.is_zero_dimensional
    L=G.fglm('lex')
    ps=[]
    for q,_ in pp(L[-1]).factor_list()[1]:
        if q.degree()>1:
            ff=next(ff for ff in reversed(list(L)) if s.degree(ff,F)==1 and not pp(ff.coeff(F))%q==pp(0))
            rr=(-pp(ff.subs(F,0))*pp(ff.coeff(F)).invert(q))%q
            ps.append((q,[1,E,rr.as_expr()]))
        else:
            e=int(-q.monic().nth(0))
            w=s.Poly(0,F,modulus=p)
            for j in L:w=w.gcd(s.Poly(j.subs(E,e),F,modulus=p))
            assert not w.is_zero
            for v0,_ in w.factor_list()[1]:
                ps.append((pp(v0.as_expr().subs(F,E)),[1,e,E]))
    w=s.Poly(0,F,modulus=p)
    for t0 in minors(jac(s.Matrix([[0,1,F]]))):w=w.gcd(s.Poly(t0,F,modulus=p))
    assert not w.is_zero
    for v0,_ in w.factor_list()[1]:
        ps.append((pp(v0.as_expr().subs(F,E)),[0,1,E]))
    ps.append((pp(E),[0,0,1]))
    groups=[]
    for q,pt in ps:
        q=q.monic()
        rows=[[pp(j)%q for j in row] for row in jac(s.Matrix([pt])).tolist()]
        piv=[]
        for col in range(9):
            k=len(piv)
            l=next((i0 for i0 in range(k,10) if not rows[i0][col].is_zero),None)
            if l is None:continue
            piv.append(col)
            rows[k],rows[l]=rows[l],rows[k]
            v=rows[k][col].invert(q)
            rows[k]=[(c0*v)%q for c0 in rows[k]]
            for i0 in range(10):
                t0=rows[i0][col]
                if i0!=k and not t0.is_zero:rows[i0]=[(a0-t0*b0)%q for a0,b0 in zip(rows[i0],rows[k])]
        free=[j for j in range(9) if j not in piv]
        if not free:continue
        if len(free)>1:
            assert q.degree()==1
            groups.append((q.as_expr(),None,len(free)))
        else:
            w0=[pp(1)]*9
            for ii,col in enumerate(piv):w0[col]=-rows[ii][free[0]]
            groups.append((q.as_expr(),s.Matrix([((pp(j)*w1)%q).as_expr() for j in pt for w1 in w0]),1))
    assert sorted(k for _,_,k in groups if k>1)==[2,2,3,3]
    return [(q,w) for q,w,k in groups if k==1]
def check(data,p):
    def mat(q):
        return q.subs(data).applyfunc(lambda e0:rational_mod(e0,p))
    aa,bb=map(lambda l:list(map(mat,l)),[Ag,Bg])
    assert aa[0].det()%p and bb[0].det()%p
    for j in range(5):
        assert M(aa[j]*bb[j]*U[j],D[j]).det()%p
        for k in range(5):
            if k!=j:assert all(t0%p==0 for t0 in M(*D[j].T.nullspace()).T*aa[k]*bb[j]*U[k])
    right=solve_chart(make_jac(aa,U),p)
    left=solve_chart(make_jac([t0.T for t0 in bb],[M(*t0.T.nullspace()) for t0 in D]),p)
    nr,nl=[sum(int(s.degree(q,E)) for q,_ in G) for G in [right,left]]
    num=0
    for q,r0 in right:
        hit=0
        for v0,w0 in left:
            pair=(r0[perm,:].T*w0.subs(E,F))[0]
            # degree in the opposite variable of the gcd with the norm
            P=s.Poly(pair,E,F,modulus=p)
            if P.is_zero:hit+=s.degree(v0,E)
            else:
                norm=s.Poly(q,E,F,modulus=p).resultant(P)
                hit+=s.Poly(v0.subs(E,F),F,modulus=p).gcd(norm).degree()
        if nl-hit>=22:num+=int(s.degree(q,E))
    print('p, right, left, excluded',p,nr,nl,num,flush=True)
    assert num>=21
from itertools import combinations
def jet_gcd(jac,pt,k):
 j0=next(j for j in range(3) if pt[j])
 p0=pt+M(*[s.eye(3)[:,j] for j in range(3) if j!=j0])*s.Matrix([E,F])
 mm=minors(jac(p0.T))
 mat=s.Matrix([[v.coeff(E,j).coeff(F,k-j) for j in range(k+1)] for v in mm])
 G=0
 for S in combinations(range(10),k+1):
    v0=mat[list(S),:].det(method='domain-ge')
    if v0!=0:G=s.gcd(G,v0,m)
    if G==1:break
 print(pt.T,s.factor(G),flush=True)
 return G
def linejets():
 p={t0:u0 for t0,u0 in spec.items() if t0!=m}
 aa=[v0.subs(p) for v0 in Ag];bb=[v0.T.subs(p) for v0 in Bg]
 bb[2]=(bb[2]*m).applyfunc(s.cancel)
 for J,ps in [(make_jac(aa,U),[x,x-y-z,y,z]),(make_jac(bb,[M(*v0.T.nullspace()) for v0 in D]),[x+z,y+z,x,y])]:
    for pt,k in zip(ps,[2,2,3,3]):yield jet_gcd(J,pt,k)
rat=['-19/8','-31/32','-149/148','-2/7','-3/10','1/4','3/4',
     '35/32','-315/362','-305/464','1/8','-7/18','-9/4','-9/16']
Q1=40*m**2+54*m-15
Q2=16*m**2-38*m+7
extra={'double':{m:-s.Rational(19,8),h:-s.Rational(10,7),i:s.Rational(27,14)},
       'tangent':{b:s.Rational(47,16),g:s.Rational(94,121),m:-s.Rational(37,94)}}
def check_jets():
    pol=s.Poly(s.prod(linejets()),m).sqf_part().monic()
    want=s.Poly(m*(4*m+5)*Q1*Q2*s.prod(m-s.Rational(t0) for t0 in rat),m).monic()
    assert pol.as_expr()==want.as_expr() and pol.degree()==20
    p={t0:u0 for t0,u0 in spec.items() if t0!=m}
    assert s.factor(Ag[0].subs(p).det()-(2*m+3)/8)==0
    diag=[s.factor(M(aa.subs(p)*bb.subs(p)*uu,dd).det()) for aa,bb,uu,dd in zip(Ag,Bg,U,D)]
    print('diagonal determinants',diag)
    assert s.cancel(diag[2]-(4*m+5)/(60*m))==0
    assert s.gcd(want.as_expr(),(8*m+5)*(2*m+3),m)==1
    assert s.Poly(Q1,m).is_irreducible and s.Poly(Q2,m).is_irreducible
    assert rational_mod(Q1.subs(m,-s.Rational(19,8)),659)==0
    assert Q2.subs(m,198)%1021==0
    for name,p0 in extra.items():
        p={**spec,**p0}
        jr=make_jac([v0.subs(p) for v0 in Ag],U)
        assert jet_gcd(jr,x,2)==0
        if name=='double':
            jl=make_jac([v0.T.subs(p) for v0 in Bg],[M(*vv.T.nullspace()) for vv in D])
            assert jet_gcd(jl,x,3)==0
        if name=='tangent':
            lc=(F/a-E/c+(k1-k3)*E*F).subs(p)
            nc=((F+1)/b-(E+1)/g+(k2-k4)*(E+1)*(F+1)).subs(p)
            assert s.cancel(s.resultant(lc,nc,F)/(E-1)**2).is_Rational
            assert s.resultant(lc,nc,F)!=0
            print('tangent resultant',s.factor(s.resultant(lc,nc,F)))
    # Boundary with a full conic of right directions.
    co={**spec,a:s.Rational(1,4),c:s.Rational(1,3),b:s.Rational(1,3),g:s.Rational(1,4)}
    # xi=eta=tau=2 gives k1-k3=k2-k4=1.
    assert s.expand((F/a-E/c+(k1-k3)*E*F).subs(co)-(E*F-3*E+4*F))==0
    assert s.expand(((F+1)/b-(E+1)/g+(k2-k4)*(E+1)*(F+1)).subs(co)-(E*F-3*E+4*F))==0
    for ai,bi,di,ui in zip(Ag,Bg,D,U):
        assert M(ai.subs(co)*bi.subs(co)*ui,di).det()!=0
    print('18 values and two extra degeneracies PASS')
cases={t0:({m:s.Rational(t0)},659 if t0=='-19/8' else 1009) for t0 in rat}
cases['Q2']=({m:198},1021)
cases.update({k:(v,1009) for k,v in extra.items()})
if __name__=='__main__':
    selected=sys.argv[1:] or ['jets',*cases]
    for key in selected:
        if key=='jets':check_jets()
        else:
            par,prime=cases[key]
            print('case',key,flush=True)
            check({**spec,**par},prime)
    print('PASS',selected)
