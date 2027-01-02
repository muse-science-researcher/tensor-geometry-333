"""claim-234: characterisation of F|_{J2} = 0, both-zero pattern.

Exact rational checks in the claim-233 coordinates:
z0=e1 in P=im L, Lplane=span(e1,e3), D=ker R1=ker R2=span(e1),
f1=B1 z0=e1, f2=B2 z0=e3, J2 basis Ba (e2->e3), Bb (e3->e1).
1. B|_P = theta (x) v_B with theta=[2,1] in L-coordinates,
   v_B = b f1 - a f2 for B=a Ba + b Bb.
2. For A4 = lam A3 + xi (x) phi_L (phi_L=e2^*, vanishing on
   Lplane), F^{(i)}=0 (i=1,2) iff xi lies in
   span(D, A3 f_i); both i iff xi in the intersection.
   Random rational A3, lam, xi, both directions.
3. Rank consequence examples: xi in D nonzero, xi not in im A3,
   ker A3 not in Lplane gives rank A4=3; xi in im A3 gives
   rank A4<=2.
4. z0 not in P: with P=span(p+alpha z0, q+beta z0), B|_P in that
   basis is [a f2, b f1]; F=0 iff the two outer-product
   equations hold (random A3,A4 check of the equivalence).
"""
import random
import sympy as sp
random.seed(20270103)
B1=sp.Matrix([[1,0,0],[0,1,0],[0,0,0]]); B2=sp.Matrix([[0,0,0],[0,0,1],[1,0,0]])
R1=sp.Matrix([[0,1,0],[0,0,1]]); R2=sp.Matrix([[0,0,1],[0,1,0]])
L=sp.Matrix([[-1,0],[-2,-1],[2,1]])
Ba=sp.Matrix([[0,0,0],[0,0,0],[0,1,0]]); Bb=sp.Matrix([[0,0,1],[0,0,0],[0,0,0]])
f1=sp.Matrix([1,0,0]); f2=sp.Matrix([0,0,1]); D=sp.Matrix([1,0,0])
theta=sp.Matrix([[2,1]])
# 1
for a,b in [(1,0),(0,1),(2,-3)]:
    B=a*Ba+b*Bb; v=b*f1-a*f2
    assert B*L==v*theta
print("B|_P = theta (x) v_B: PASS")
def F(A3,A4,Rr,Bi,B):
    return A3*B*L*(Rr*A3*Bi*L).inv()-A4*B*L*(Rr*A4*Bi*L).inv()
def in_span(v,cols):
    M=sp.Matrix.hstack(*cols); return sp.Matrix.hstack(M,v).rank()==M.rank()
# 2
tested=zero=0
for trial in range(6000):
    A3=sp.Matrix(3,3,[random.randint(-3,3) for _ in range(9)])
    if A3.rank()!=2: continue
    lam=random.choice([-2,-1,1,2,3])
    xi=sp.Matrix([random.randint(-3,3) for _ in range(3)])
    if trial%2==0: xi=random.randint(-2,2)*D+random.randint(-2,2)*(A3*f1)
    A4=lam*A3+xi*sp.Matrix([[0,1,0]])
    Xs=[R1*A3*B1*L,R1*A4*B1*L,R2*A3*B2*L,R2*A4*B2*L]
    if any(X.det()==0 for X in Xs): continue
    tested+=1
    for (Rr,Bi,fi) in [(R1,B1,f1),(R2,B2,f2)]:
        fzero = F(A3,A4,Rr,Bi,Ba)==sp.zeros(3,2) and F(A3,A4,Rr,Bi,Bb)==sp.zeros(3,2)
        cond = in_span(xi,[D,A3*fi])
        assert fzero==cond, (trial,lam,xi.T.tolist(),fzero,cond)
        zero+=fzero
print(f"F^(i)=0 iff xi in span(D,A3 f_i): PASS ({tested} trials, {zero} zero cases)")
assert tested>50 and zero>0
# 3
A3=sp.Matrix([[4,-2,0],[0,1,1],[2,-2,-1]])
assert A3.rank()==2 and not in_span(D,[A3[:,0],A3[:,1],A3[:,2]])  # D not in im A3? cols span im
ker=A3.nullspace()[0]; assert ker[1]!=0  # ker not in Lplane (y=0)
A4=A3+D*sp.Matrix([[0,1,0]])
assert A4.rank()==3
# xi in im A3: rank <=2
xi=A3*sp.Matrix([1,1,0])
assert (A3+xi*sp.Matrix([[0,1,0]])).rank()<=2
print("rank consequence examples: PASS")
# 4: z0 not in P. Domain basis (z0,p,q)=(e1,e2,e3), P basis p'=e2+2e1, q'=e3-e1
Lp=sp.Matrix([[2,-1],[1,0],[0,1]])  # columns p', q'
for a,b in [(1,0),(0,1),(2,-3)]:
    B=a*Ba+b*Bb
    assert B*Lp==sp.Matrix.hstack(a*f2,b*f1)
for trial in range(200):
    A3=sp.Matrix(3,3,[random.randint(-3,3) for _ in range(9)])
    A4=sp.Matrix(3,3,[random.randint(-3,3) for _ in range(9)])
    X3,X4=R1*A3*B1*Lp,R1*A4*B1*Lp
    if X3.det()==0 or X4.det()==0: continue
    def Fp(B): return A3*B*Lp*X3.inv()-A4*B*Lp*X4.inv()
    fzero=Fp(Ba)==sp.zeros(3,2) and Fp(Bb)==sp.zeros(3,2)
    rho3=sp.Matrix([[1,0]])*X3.inv(); rho4=sp.Matrix([[1,0]])*X4.inv()
    sig3=sp.Matrix([[0,1]])*X3.inv(); sig4=sp.Matrix([[0,1]])*X4.inv()
    outer=(A3*f2*rho3==A4*f2*rho4) and (A3*f1*sig3==A4*f1*sig4)
    assert fzero==outer
print("z0 not in P outer-product form: PASS")
print("ALL PASS")
