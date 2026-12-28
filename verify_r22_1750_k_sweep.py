"""Python 3 + SymPy, exact arithmetic. Run normally (assertions enabled)."""
import sympy as S
q,w,k,T=S.symbols('q w k T')
def forms(m,n,l,h,a,b,c,d):
 A,B,C,D=a*q+m*w,b+n*w,c*q+l*w,d+h*w
 F=(1+q)*(C+q*B)-(k+q)*B*C
 G=(1+q)*(A+q*D)-(k+q)*A*D
 H=A-q*B
 I=C-q*D
 return F,G,H,I,A,B,C,D
from itertools import combinations
def prim(z,v):
 return S.Poly(z,v).primitive()[1].as_expr()
def generate(data):
 m,n,l,h,a,b,c,d=data
 F,G,H,I,A,B,C,D=forms(*data)
 f=[F,G,H,I]
 P=[(k-1)*(1/B+q/C-k*T)-k*(1-T)**2/B+(1-k*T)**2*q/A,k*T*T/B+q/C-k*T,k*T*T*q/A+1/D-k*T]
 for i,j in combinations(range(4),2):
    X,Y=f[i],f[j]
    if i==2: g=P[1]
    elif j==1:g=P[0]
    else:g=P[1+i]
    sets=[]
    if c==d and j==3:
        sets=[(S.expand(X.subs(q,S.Rational(l,h))),g.subs(q,S.Rational(l,h)),w)]
        if i!=2: sets.append((S.cancel(X.subs(w,0)/q),g.subs(w,0),q))
    else:
        R=S.cancel(S.resultant(X,Y,w)/(q*(k+q) if j==1 else q))
        L=S.Poly(n*l*G-m*h*F if j==1 else Y,w)
        sets=[(R,g.subs(w,-L.nth(0)/L.nth(1)),q)]
    for R,Z,v in sets:
        R=prim(R,v)
        # Generic separability and chart test
        assert S.discriminant(R,v)!=0
        if v==q and not (c==d and j==3):
            assert S.resultant(R,L.nth(1),v)!=0
        M=prim(S.cancel(Z).as_numer_denom()[0],T)
        out=S.resultant(R,M,v)
        if out==0: print('zero',i,j);continue
        assert S.degree(out,T)==2*S.degree(R,v)
        out=prim(out,T)
        yield str(i)+str(j)+str(v),out
samples=[[1,73,184,253,45,33,217,217],[1,158,258,303,100,226,185,7]]
def normcheck(data,idx):
 L=list(generate(data))
 assert sum(S.degree(t,T) for name,t in L)==36
 print('degrees (T,k)',[(i,int(S.degree(t,T)),int(S.degree(t,k))) for i,t in L],flush=True)
 M={}
 for i,(key,p) in enumerate(L):
    for j in range(i+1):
        out=S.resultant(p,L[j][1],T) if i!=j else S.discriminant(p,T)
        M[i,j]=S.Poly(out,k).primitive()[1]
        assert not M[i,j].is_zero
 H=S.Poly(1,k)
 for i in range(len(L)):
    for j in range(i+1):
        for r in range(j+1):
            D=M[i,j].gcd(M[i,r]).gcd(M[j,r]) if i!=r else M[i,i].gcd(M[i,i].diff())
            H=H.lcm(D.sqf_part())
 print('triple sieve degree',H.degree(),flush=True)
 bad=[]
 for fac,e in H.factor_list()[1]:
    if fac.degree()==1:
        val=-S.Rational(fac.nth(0),fac.nth(1))
        if val in (0,1):continue
        Y=S.Poly(1,T,domain=S.QQ)
        for _,t in L:Y*=S.Poly(t.subs(k,val),T,domain=S.QQ)
        assert Y.degree()==36
        if Y.gcd(Y.diff()).gcd(Y.diff().diff()).degree():bad.append((val,Y))
        continue
    for p in [1009,1013,1019,1031,2003,3001,4001,10007,10009,10037,10039]:
        A=[int(t)%p for t in fac.all_coeffs()]
        def van(z):
            v=0
            for t in A:v=(v*z+t)%p
            return v==0
        z=next((i for i in range(p) if van(i)),None)
        if z is None:continue
        Y=S.Poly(1,T,modulus=p)
        for _,t in L:Y*=S.Poly(t.subs(k,z),T,modulus=p)
        if Y.degree()==36 and Y.gcd(Y.diff()).gcd(Y.diff().diff()).degree()==0:
            print('degree, prime, root',fac.degree(),p,z,flush=True);break
    else:raise AssertionError(fac)
 return bad
def geo(data,idx):
 m,n,l,h,a,b,c,d=data
 F,G,H,I,A,B,C,D=forms(*data)
 assert m*h!=n*l and a!=b and m!=n and b!=d
 assert (1-a)*l!=(1-c)*m and a*c!=a+c
 assert (2-a)*l!=(2-c)*m
 assert a*l!=c*m and b*h!=d*n
 E=[]
 for R,t,u,v,z in [(F,b,n,c,l),(G,d,h,a,m)]:
    E.extend([(-1,-S.Rational(t,u)),(-1,S.Rational(v,z)),(S.Rational(t*z,u*v),-S.Rational(t,u))])
    assert t+v!=0
    for i in [0,(1/k-t)/u]:
        for j in [0,S.Rational(1-v,z)]:
            J=S.Poly(S.cancel(R.subs(w,i+j*q)).as_numer_denom()[0],q)
            assert S.Poly(S.gcd_list(J.all_coeffs()),k).degree()==0
 for t,u,v,z in [(b,n,a,m),(d,h,c,l)]:E.append((S.Rational(t*z,u*v),-S.Rational(t,u)))
 assert len(set(E))==8
 assert (c+b)*m*h!=(a+d)*n*l
 for Q,W in E:
    assert sum(X.subs({q:Q,w:W})==0 for X in (A,B,C,D,1+q))==2
 J=S.cancel(S.resultant(H,I,w)/q)
 Q=S.solve(J,q)[0]
 W=S.solve(H.subs(q,Q),w)[0]
 V={q:Q,w:W}
 assert all(X.subs(V)!=0 for X in (A,B,C,D,q,w,1+q))
 K0=S.solve(F.subs(V),k)[0]
 print('common',Q,W,K0)
 assert K0 not in (0,1,S.Rational(b+d,b*d))
 Y=S.Poly((k*T*T/B+q/C-k*T).subs(V).subs(k,K0),T,domain=S.QQ)
 for K in ([K0,S.Rational(64,121)] if idx==0 else [K0]):
    assert K*b*d!=b+d
    for (x,y),(u,v) in combinations(E,2):
        if x==u:continue
        W1=y+(q-x)*(v-y)/(u-x)
        lines=[S.Poly(R.subs({k:K,w:W1}),q) for R in [F,G,H,I]]
        assert all(not t.is_zero for t in lines)
        intersection=S.Poly(1,q,domain=S.QQ)
        for e,f in combinations(lines,2):
            intersection=intersection.lcm(e.gcd(f).sqf_part())
        cnt=sum(t==W1.subs(q,s) for s,t in E)
        assert intersection.degree()+cnt<=5,(W1,cnt,intersection)
 return K0,Y

def finish(data,idx,bad):
 K0,Y=geo(data,idx)
 assert {x for x,t in bad}==({K0,S.Rational(64,121)} if idx==0 else {K0})
 for x,t in bad:
    if x==K0:
        assert Y.discriminant()!=0
        R=t.exquo(Y**6)
        assert R.gcd(Y).degree()==0 and R.gcd(R.diff()).degree()==0
    else:
        R=t.exquo(S.Poly(8*T-11,T,domain=S.QQ)**4)
        assert R.eval(S.Rational(11,8))!=0 and R.gcd(R.diff()).degree()==0
 print("geometry and exceptional roots OK",flush=True)
if __name__=="__main__":
 assert __debug__
 for idx,data in enumerate(samples):
    bad=normcheck(data,idx)
    finish(data,idx,bad)
 print("PASS")
