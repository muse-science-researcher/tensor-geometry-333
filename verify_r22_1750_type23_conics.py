"""Exact check, Python 3 + SymPy. No input files. Run without -O."""
import sympy as s
from sympy.polys.matrices import DomainMatrix
from sympy.polys.agca.extensions import MonogenicFiniteExtension
assert __debug__
M=s.Matrix.hstack
x,y,z=s.eye(3).columnspace()
E,F=s.symbols('E F')
A=[M((3*z-y)/2,(x+2*z-y)/2,(y-z)/2),
   M(0*x,x-y/4,y/4),M(x+(x+y)/6,0*x,-(x+y)/6),
   M(0*x,x-4*z,2*z),M(x+4*(x+z),0*x,-2*(x+z))]
B=[M(-2*x-y-2*z,-x-2*y-2*z,2*x+2*y+2*z),
   M(0*x,y+z,-3*y/5),M(x+z,0*x,-3*x/5),
   M(y/2+z,0*x,-y/5-z),M(0*x,x/3+z,-x/7-z)]
U=[M(x,y),M(y,z),M(x,z),M(x,z+y),M(y,z+x)]
D=[x,x+z,z,x+y,y]
C=[L*M(a*b*L,d).inv()[:2,:] for a,b,L,d in zip(A,B,U,D)]
for i in range(5):
    for j in range(5):
        assert C[j]*A[i]*B[j]*U[i]==(U[i] if i==j else s.zeros(3,2))
print('local 25 PASS')
R=s.Matrix([[1,E,F]])
L=2*E*F-E+8*F
N=2*E*F+3*E-10*F-9
assert (4*s.Matrix.vstack(R*A[1],R*A[3])[:,1:].det()-L).expand()==0
assert (6*s.Matrix.vstack(R*A[2],R*A[4])[:,[0,2]].det()-N).expand()==0
assert s.expand(s.resultant(L,N,F)-4*(2*E**2-E-18))==0
W=s.Matrix(3,3,s.symbols('w:9'))
def make_jac(A,U):
    def jac(r):
        return s.Matrix.vstack(*[(r*A[i]*W*U[i]).T for i in range(5)]).jacobian(list(W))
    return jac
def minors(J):
    return [J.extract([j for j in range(10) if j!=i],range(9)).det(method='domain-ge').expand() for i in range(10)]
def points(jac):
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

def jet(jac,pt):
    J=jac(pt.T)
    j0=next(j for j in range(3) if pt[j])
    p0=M(*[s.eye(3)[:,j] for j in range(3) if j!=j0])*s.Matrix([E,F])
    T=M(*J.T.nullspace()).T*jac(p0.T)*M(*J.nullspace())
    d=T.cols
    ff=[T.extract([j for j in range(d+1) if j!=i],range(d)).det().expand() for i in range(d+1)]
    assert s.Matrix([[g.coeff(E,i).coeff(F,d-i) for i in range(d+1)] for g in ff]).rank()==d+1
    return d

def groups(jac,left):
    out=[]
    for q,pt in points(jac):
        r=s.Matrix(pt)
        K=MonogenicFiniteExtension(s.Poly(q,E,domain=s.QQ).monic())
        def dm(mat):
            return DomainMatrix.from_list([[K.convert(e) for e in row] for row in mat.tolist()],K)
        J=dm(jac(r.T))
        ns=J.nullspace()
        k=ns.shape[0]
        assert k>0
        if k>1:
            assert q==E and jet(jac,r)==k
        elif left:
            assert pt[0]==1
            # transversality on the opposite side
            aug=J.hstack(*[dm(jac(t.T)).matmul(ns.transpose()) for t in (y,z)])
            assert len(aug.rref()[1])==10
        w=M(*[s.Matrix([K.to_sympy(v) for v in row]) for row in ns.to_list()])
        mat=M(*[s.kronecker_product(r,col) for col in w.columnspace()]) if k>1 else s.kronecker_product(r,w)
        mat=mat.applyfunc(lambda u:s.rem(u,q,E))
        out.append((q,mat,pt))
    print('left' if left else 'right',[(pt,m.cols) for q,m,pt in out if m.cols>1],flush=True)
    assert sorted(m.cols for q,m,_ in out if m.cols>1)==[2,2,3,3]
    assert sum(s.degree(q,E) for q,m,_ in out if m.cols==1)==(27 if left else 26)
    return out

right=groups(make_jac(A,U),False)
left=groups(make_jac([v.T for v in B],[M(*v.T.nullspace()) for v in D]),True)
perm=[9*k+3*j+i for i in range(3) for j in range(3) for k in range(3)]
# Right coordinates R_i B_jk paired with left coordinates l_k A^t_ji.
for q,r,pt in right:
    if r.cols!=1:continue
    hits=capacity=0
    for f,w,_ in left:
        pairing=(r[perm,:].T*w.subs(E,F)).applyfunc(s.expand)
        if w.cols>1:
            assert f==E
            capacity+=w.cols-int(not pairing.is_zero_matrix)
        else:
            p=pairing[0]
            # union over right conjugates is an upper bound for each.
            hits+=s.degree(s.gcd(f.subs(E,F),s.resultant(q,p,E),F),F)
    print(pt if q==E else q, 'single hits <=',hits,'other capacity',capacity)
    assert hits<=3 and hits+capacity<=12
print('PASS')
# Check the general chart without symbolic matrix inversions.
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
for j in range(5):
    assert Ag[j].subs(spec)==A[j] and Bg[j].subs(spec)==B[j]
    ann=M(*D[j].T.nullspace()).T
    for k in range(5):
        if j!=k:
            assert (ann*Ag[k]*Bg[j]*U[k]).applyfunc(s.cancel)==s.zeros(2,2)
print('symbolic chart PASS')
