"""Python 3 + SymPy, no -O. Exact checks for docs/r22-1750-common-point-fibre.md (claim-161).
Compatibility patch: S.prod([...]) drops modulus in this SymPy version,
so two products are built explicitly from S.Poly(1,T,modulus=P).
"""
assert __debug__
import sympy as S
from itertools import combinations
q,w,T,a=S.symbols('q w T a')
def prim(X,v):
 return S.Poly(X,v).primitive()[1].as_expr()
def generate(data):
 n,l,h,b,c,d,Q,W=data
 m=Q*(b+n*W-a)/W
 k=(1+Q)*(1/(b+n*W)+1/(d+h*W))-Q
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 F=(1+q)*(C+q*B)-(k+q)*B*C
 G=(1+q)*(A+q*D)-(k+q)*A*D
 H=A-q*B
 I=C-q*D
 f=[F,G,H,I]
 P=[(k-1)*(1/B+q/C-k*T)-k*(1-T)**2/B+(1-k*T)**2*q/A,k*T*T/B+q/C-k*T,k*T*T*q/A+1/D-k*T]
 for i,j in combinations(range(4),2):
    if i==2:continue
    X,Y=f[i],f[j]
    R=prim(S.cancel(S.resultant(X,Y,w)/((q-Q)*q*(k+q) if j==1 else (q-Q)*q)),q)
    L=S.Poly(n*l*G-m*h*F if j==1 else Y,w)
    w1=-L.nth(0)/L.nth(1)
    M=prim(S.cancel(P[0 if j==1 else 1+i].subs(w,w1)).as_numer_denom()[0],T)
    out=prim(S.resultant(R,M,q),T)
    assert S.discriminant(R,q)!=0
    assert S.resultant(R,L.nth(1),q)!=0
    for t in (A,B,C,D,1+q,q,k+q):
        assert S.resultant(R,S.cancel(t.subs(w,w1)).as_numer_denom()[0],q)!=0
    yield str(i)+str(j),out
 C3=(k/b-k**2/a)*T**2+(k**2-k-k/d+k/c-k/b+k/a)*T+1/d-k/c
 yield 'C3',prim(S.cancel(C3).as_numer_denom()[0],T)
 yield 'Y',prim(S.cancel(P[1].subs({q:Q,w:W})).as_numer_denom()[0],T)
data=list(map(S.Rational,[24,31,42,32,1,34,'268/213','-268/141']))
draw=data
base=list(map(S.Rational,[24,31,42,32,2,34,'268/213',0]))
base[-1]=base[-2]*(base[5]-base[4])/(base[1]-base[2]*base[-2])

def check(L,data,P=1009):
 n,l,h,b,c,d,Q,W=data
 m=Q*(b+n*W-a)/W
 k=(1+Q)*(1/(b+n*W)+1/(d+h*W))-Q
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 def mod(z,*vars):return S.Poly(S.Poly(z,*vars).clear_denoms()[1].primitive()[1].as_expr(),*vars,modulus=P)
 def rat(z):return int(z.p)*pow(int(z.q),-1,P)%P
 def root(z):
    f=S.Poly(z,a)
    return rat(-f.nth(0)/f.nth(1))
 def ptpoly(j,t,deg):
    if t=='inf':return S.Poly(S.Poly(j,a).nth(deg),T,modulus=P)
    return S.Poly(j.subs(a,t),T,modulus=P)
 ps=[mod(f,a,T).as_expr() for _,f in L]
 L0=ps[:5];ds=[5,3,0,2,2];ts=[8,4,4,4,4]
 C3=ps[-2];Y=ps[-1]
 f=S.Poly(C3,a)
 mixed=S.Poly(1,T,modulus=P)
 for j in L0:mixed*=S.Poly(S.resultant(j,C3,a),T,modulus=P)

 assert mixed.degree()==48 and mixed.gcd(mixed.diff()).degree()==0
 assert mixed.gcd(S.Poly(Y,T,modulus=P)).degree()==0
 assert [S.degree(t,T) for t in ps]==ts+[2,2]
 assert [S.degree(t,a) for t in ps]==ds+[1,0]
 print("Mixed: 48 simple roots, coprime to Y")

 N={};Z=S.Poly(1,a,modulus=P)
 for i,z in enumerate(L0):
    for j in range(i+1):
        f=S.Poly(S.resultant(z,L0[j],T) if i!=j else S.discriminant(z,T),a,modulus=P)
        N[i,j]=f
        Z*=f**(2 if i!=j else 1)

 AB,AC,AD,HI=[root(z) for z in (a*n+m*b,a*l-m*c,a*h+m*d,m*h-n*l)]
 exc=[AB,AC,AD]
 if c!=1:exc.append(root(a*c-a-c))
 for v in exc:
    assert mixed.gcd(ptpoly(C3,v,1)).degree()==0
    assert ptpoly(C3,v,1).gcd(S.Poly(Y,T,modulus=P)).degree()==0
    assert ptpoly(C3,v,1).degree()==2
 for val in [AC,AD]:
    J=S.Poly(1,T,modulus=P)
    for z,t in zip(L0,ds): J=J*ptpoly(z,val,t)
    assert J.degree()>=22 and all(e<=2 for _,e in J.sqf_list()[1])
    assert not J.gcd(S.Poly(Y,T,modulus=P)).degree()
    assert ptpoly(C3,val,1).degree()==2
 assert len(set(exc+[HI]))==len(exc)+1
 def test(v):
    pol=[ptpoly(z,v,t) for z,t in zip(L0,ds)]
    assert all(not t.is_zero for t in pol)
    R=S.Poly(1,T,modulus=P)
    for _f in pol: R=R*_f
    if v==HI:
        assert R.degree()==24 and all(t.gcd(t.diff()).degree()==0 for t in pol)
        assert sorted((t.degree(),e) for t,e in R.sqf_list()[1])==[(4,1),(4,5)]
        return
    if v==AB:
        assert R.degree()==24 and R.eval(0)==0
        for i,t in enumerate(pol):
            assert t.degree()==ts[i]
            assert next(j for j in range(t.degree()+1) if t.nth(j))==(2 if i in (0,1,3) else 0)
        assert sorted((t.degree(),e) for t,e in R.sqf_list()[1])==[(1,6),(18,1)]
        return
    assert R.degree()>=20 and max(e for t,e in R.sqf_list()[1])<=4
 test('inf')
 hi=set()
 for f,e in Z.sqf_list()[1]:
    if e<4:continue
    roots=[v for v in range(P) if not f.eval(v)]
    assert len(roots)==f.degree()
    for v in roots:test(v)
    hi.update(roots)
 assert {HI,AB}<=hi
 for i in [0,1,3]:
    assert not N[i,i].eval(AB) and N[i,i].diff().eval(AB)
 assert any(e==4 and not f.eval(HI) for f,e in N[3,2].sqf_list()[1])
 print("Pure: discriminant degree",Z.degree(),"special residues",sorted(hi))

def geo(data):
 n,l,h,b,c,d,Q,W=data
 m=Q*(b+n*W-a)/W
 k=(1+Q)*(1/(b+n*W)+1/(d+h*W))-Q
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 F=(1+q)*(C+q*B)-(k+q)*B*C
 G=(1+q)*(A+q*D)-(k+q)*A*D
 H=A-q*B
 I=C-q*D
 assert a!=b and c!=d and k not in (0,1,S.Rational(b+d,b*d))
 assert d*n!=b*h and c*n!=-b*l and (1-k*b)*h!=(1-k*d)*n
 assert (2-k*b)*h!=(2-k*d)*n and c!=k*d
 assert Q*(1+Q)*W*(b+n*W)*(d+h*W)!=0
 assert S.expand((F.subs({q:Q,w:W})))==0
 def no_common(f,g):
    return S.gcd(S.Poly(f,a),S.Poly(g,a)).degree()==0
 assert no_common(m-k*h,a+d)
 # If proportional, ratio of w^2 coefficients also holds at q=-k,w=0 and q=0.
 assert no_common((b+c)*m*h-(a+d)*n*l, l*(1-k*b)*m*h-m*(1-k*d)*n*l)
 E=[]
 for R,t,u,v,z in [(F,b,n,c,l),(G,d,h,a,m)]:
    E.extend([(-1,-t/u),(-1,v/z),(t*z/(u*v),-t/u)])
    for i in [0,(1/k-t)/u]:
        for j in [0,(1-v)/z]:
            J=S.Poly(S.cancel(R.subs(w,i+j*q)).as_numer_denom()[0],q)
            if t==d: assert S.degree(J.as_expr(),a)==(2 if i!=0 and j!=0 else 1)
            assert S.degree(S.gcd_list(J.all_coeffs()),a)==0
 for t,u,v,z in [(b,n,a,m),(d,h,c,l)]:E.append((t*z/(u*v),-t/u))
 def ev(t):return S.solve(t,a)[0]
 for tag,expr in [('AB',a*n+m*b),('AC',a*l-m*c),('AD',a*h+m*d),('e2',a*c-a-c)]:
    if not expr.has(a):continue
    x0=ev(expr)
    es=set((S.sympify(Q1).subs(a,x0),W1.subs(a,x0)) for Q1,W1 in E)
    assert len(es)==dict(AB=6,AC=5,AD=6,e2=8)[tag]
    assert (1-a).subs(a,x0)*l!=(1-c)*m.subs(a,x0)
    maxc=0
    for (x,y),(u,v) in combinations(es,2):
        if x==u:continue
        W1=y+(q-x)*(v-y)/(u-x)
        lines=[S.Poly(S.expand(R.subs({a:x0,w:W1})),q) for R in [F,G,H,I]]
        assert all(not t.is_zero for t in lines)
        intersection=S.Poly(1,q,domain=S.QQ)
        for e,f in combinations(lines,2):
            intersection=intersection.lcm(e.gcd(f).sqf_part())
        cnt=sum(t==W1.subs(q,s) and intersection.eval(s)!=0 for s,t in es)
        maxc=max(maxc,intersection.degree()+cnt)
    assert maxc<=4

def ac(data):
 n,l,h,b,c,d,Q,W=data
 m=Q*(b+n*W-a)/W
 k=(1+Q)*(1/(b+n*W)+1/(d+h*W))-Q
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 F=(1+q)*(C+q*B)-(k+q)*B*C
 G=(1+q)*(A+q*D)-(k+q)*A*D
 H=A-q*B
 I=C-q*D
 x0=S.solve(a*l-m*c,a)[0]
 Fs=[S.expand(t.subs(a,x0)) for t in [F,G,H,I]]
 polys=[S.Poly(t,q,w).clear_denoms()[1].primitive()[1] for t in Fs]
 for p in [229 if data==draw else 227]:
    import numpy as np
    r,s=np.indices((p,p),dtype=np.int64)
    V=[]
    for pol in polys:
        V.append(sum((int(co)%p)*((r**i)%p)*((s**j)%p) for (i,j),co in pol.terms())%p==0)
    if [int((V[i]&V[j]&(r!=0)).sum()) for i,j in combinations(range(4),2)]!=[5,3,3,3,3,1]:continue
    J=np.array([[1,int(i),int(j)] for i,j in zip(*np.where((sum(V)>=2)&(r!=0)))])
    if len(J)!=13:continue
    def red(r):return int(r.p)*pow(int(r.q),-1,p)%p
    J=np.vstack((J,[[1,p-1,red(-b/n)],[1,p-1,red(-d/h)]]))
    if len(set(map(tuple,J)))<15:continue
    cnt=max((J@np.cross(x,y)%p==0).sum() for x,y in combinations(J,2))
    print('AC prime, maximum collinear',p,cnt)
    assert cnt<=3
    for i,j in combinations(range(4),2):
        P1,P2=[S.Poly(polys[t].as_expr(),q,w,modulus=p) for t in (i,j)]
        assert S.gcd(P1,P2).total_degree()==0
        for _,v,y in J:
            if not P1(int(v),int(y)) and not P2(int(v),int(y)):
                assert (int(P1.diff(q)(int(v),int(y)))*int(P2.diff(w)(int(v),int(y)))-int(P2.diff(q)(int(v),int(y)))*int(P1.diff(w)(int(v),int(y))))%p
    return
 raise AssertionError("AC certificate failed")

def special(data):
 n,l,h,b,c,d,Q,W=data
 m=Q*(b+n*W-a)/W
 k=(1+Q)*(1/(b+n*W)+1/(d+h*W))-Q
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 F=(1+q)*(C+q*B)-(k+q)*B*C
 G=(1+q)*(A+q*D)-(k+q)*A*D
 H=A-q*B
 I=C-q*D
 hi=S.solve(m*h-n*l,a)[0]
 r=S.Poly(S.cancel(S.resultant(F,I,w)/(q*(q-Q))),q)
 s=S.Poly(S.cancel(S.resultant(G.subs(a,hi),I,w)/(q*(q-Q))),q)
 assert r.degree()==2 and r.discriminant()!=0 and r.monic()==s.monic()
 L=S.Poly(I,w)
 w1=-L.nth(0)/L.nth(1)
 for t in [q,q+1,q-Q,L.nth(1),A.subs(a,hi),B,C,D]:
    assert r.gcd(S.Poly(S.cancel(t.subs(w,w1)).as_numer_denom()[0],q)).degree()==0
 fixed=[S.Poly(S.cancel(t.subs(w,W*q/Q)/(q*(q-Q))),q) for t in [F,G]]
 assert all(t.degree()==1 for t in fixed) and fixed[0].gcd(fixed[1]).degree()==0
 # Generic ordinary points and denominators
 x0=3
 eq=[t.subs(a,x0) for t in (F,G,H,I)]
 allr=S.Poly(1,q,domain=S.QQ)
 for (i,j),sz in zip(combinations(range(4),2),[4,2,2,2,2,0]):
    R=S.Poly(S.cancel(S.resultant(eq[i],eq[j],w)/(q*(q-Q)*(q+k if j==1 else 1))),q)
    assert R.degree()==sz
    allr*=R
 assert allr.gcd(allr.diff()).degree()==0
 print('HI and ordinary points OK')

if __name__=="__main__":
 for dat in [draw,base]:
    print("checking",dat)
    geo(dat)
    special(dat)
    ac(dat)
    L=list(generate(dat))
    check(L,dat)
 print("PASS")
