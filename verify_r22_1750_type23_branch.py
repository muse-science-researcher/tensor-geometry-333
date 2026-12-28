import sympy as s
# d,e=D4,f=D2, D3=e+d, D1=f+d
a,b,c,g,m,n,h,i,o=s.symbols('a b c g m n h i o')
E,F,t=s.symbols('E F t')
X=m*E+n*F
Y=h*(E+1)+i*(F+1)
Z=o*(E-F)
A,B,C,G=-a*E,-b*(E+1),-c*F,-g*(F+1)
P=B*X+C*Y+Z
Q=G*X+A*Y+Z
L={E:-t/a,F:-t/c};N={E:-1-t/b,F:-1-t/g}
# prior d,e,f = 2y-x+z,x+3z,x+z. D3=(d+e)/2, D1=(d+f)/2
# A0 z=(e-f)/2, x=(3f-e)/2, y=(d+f)/2-z
# y=(d+2f-e)/2
prev={a:s.Rational(1,4),b:-s.Rational(1,6),c:2,g:-2,m:-s.Rational(1,2),n:s.Rational(3,2),h:-s.Rational(1,2),i:1,o:s.Rational(1,2)}
M=s.Matrix.hstack
x,y,z=s.eye(3).columnspace()
zero=0*x
def lines(params):
    pol=[s.cancel(j.subs(line)/t) for line in (L,N) for j in (P,Q)]
    assert all(s.Poly(p,t).degree()<=1 for p in pol)
    return [s.factor(p.subs(params)) for p in pol]
assert lines(prev)==[(16*t-25)/24,(t+5)/4,(t-13)/4,3*(4*t+3)/8] or all(s.expand(k-j)==0 for k,j in zip(lines(prev),[(16*t-25)/24,(t+5)/4,(t-13)/4,3*(4*t+3)/8]))
# normalized X coordinates in basis d,e,f. Y standard. Z uses u,v,w.
def test(params,boundary=False):
    aa,bb,cc,gg,mm,nn,hh,ii,oo=[s.sympify(params[j]) for j in (a,b,c,g,m,n,h,i,o)]
    D=[x,x+z,z,x+y,y]
    As=[M(mm*y+nn*z,hh*(x+y)+ii*(x+z),oo*(y-z)),M(zero,x,aa*y),
        M(x,zero,bb*(x+y)),M(zero,x,cc*z),M(x,zero,gg*(x+z))]
    assert As[0].det()!=0
    s1,s2,s3,s4=-oo/hh,-oo/mm,oo/ii,oo/nn
    Bs=[M(x,y,zero),M(zero,s1*y+z,(cc-s1)*y),M(s2*x+z,zero,(-gg-s2)*x),
        M(s3*y+z,zero,-aa*y-z),M(zero,s4*x+z,bb*x-z)]
    Us=[M(x,y),M(y,z),M(x,z),M(x,z+y),M(y,z+x)]
    if boundary:
        As[1][:,1]-=As[1][:,2]
        As[2][:,0]-=As[2][:,2]
        As[3][:,1]-=2*As[3][:,2]
        As[4][:,0]-=2*As[4][:,2]
        Bzero=M(-2*x-y-2*z,-x-2*y-2*z,2*x+2*y+2*z)
        Bs=[Bzero,M(zero,s1*y+z,(cc/(1+2*cc)-s1)*y),
            M(s2*x+z,zero,(-gg/(1-2*gg)-s2)*x),
            M(s3*y+z,zero,-aa/(1+aa)*y-z),
            M(zero,s4*x+z,bb/(1-bb)*x-z)]
    Cs=[U*M(A0*B0*U,d0).inv()[:2,:] for A0,B0,U,d0 in zip(As,Bs,Us,D)]
    for j in range(5):
        assert Bs[j].rank()==(3 if boundary and j==0 else 2)
        for k in range(5):
            assert Cs[j]*As[k]*Bs[j]*Us[k]==(Us[k] if k==j else s.zeros(3,2))
    if boundary:
        R=s.Matrix([[1,E,F]])
        assert s.expand(s.Matrix.vstack(R*As[1],R*As[3])[:,1:].det()*4-(2*E*F-E+8*F))==0
        assert s.expand(s.Matrix.vstack(R*As[2],R*As[4])[:,[0,2]].det()*6-(2*E*F+3*E-10*F-9))==0
        print("outside (3,3) local PASS")
        return
    for w0,row,pair in [(y+z,1,(1,3)),(x+z,0,(2,4))]:
        H=s.kronecker_product(x,s.eye(3)[:,row]).reshape(9,1)*w0.T
        for A0,B0,C0 in zip(As,Bs,Cs):
            H-=(B0*w0)[row]*A0.reshape(9,1)*(C0*x).T
        assert H.rank()==3
    if aa==cc and bb==gg:
        J=bb*(mm+nn)+aa*(hh+ii)
        D0,vec=(y,y-x) if J else (y-z,z)
        H=s.kronecker_product(D0,z)*vec.T
        for A0,B0,C0 in zip(As,Bs,Cs):
            H-=(B0*vec)[2]*A0.reshape(9,1)*(C0*D0).T
        assert H.rank()==3 if J else H.rank()>=2
        print("coincident",J,"slice rank",H.rank())
    print('local PASS',lines(params))
test(prev)
test({**prev,a:s.Integer(2),c:s.Integer(2),b:s.Integer(1),g:s.Integer(1)})
test({**prev,a:s.Integer(4),c:s.Integer(4),b:-s.Integer(2),g:-s.Integer(2)})
special={c:a,g:b,i:-b*(m+n)/a-h}
p1=b*m*E-a*special[i]*F+b*m-o
p2=a*h*E-b*n*F-b*n-o
assert s.cancel(P.subs(special)+(E-F)*p1)==0
assert s.cancel(Q.subs(special)+(E-F)*p2)==0

# Section 4.1, coefficient comparisons.
LL,NN=A-C,B-G
def coefficient(j,var):
    return s.expand(j).coeff(E,int(var==E)).coeff(F,int(var==F))
assert s.cancel(coefficient(P-LL*(b*m/a*(E+1)-i*(F+1)),E)-(o-a*i))==0
assert s.cancel(coefficient(Q-LL*(h*(E+1)-g*n/c*(F+1)),F)+o+c*h)==0
assert s.cancel(coefficient((P-NN*(m*E-c*i/g*F)).subs({E:E-1,F:F-1}),F)-g*m+o)==0
assert s.cancel(coefficient((Q-NN*(a*h/b*E-n*F)).subs({E:E-1,F:F-1}),E)-o-b*n)==0

test(prev,True)
print("PASS")
