#!/usr/bin/env python3
"""Finite dimension certificate for the (1,1,2) extension in 8336.
Python >= 3.9. Requires z3-solver or a system libz3. No input data.
See the accompanying proof for the meaning of each necessary condition.
Run without -O. --export PATH writes a stand-alone SMT-LIB instance.
"""
import argparse
import ctypes
import ctypes.util
from itertools import combinations, permutations, product
from functools import lru_cache
from pathlib import Path
import hashlib
import time

I = range(4)
ij = list(product(I, repeat=2))
off = list(permutations(I, 2))
trip = list(permutations(I, 3))
quad = list(permutations(I, 4))

# The formulas below use only integers 0..3, Booleans and linear arithmetic.
lines = []
def op(w,*args): return '(' + w + ' ' + ' '.join(map(str,args)) + ')'
def add(*args): return op('+',*args)
def sub(a,b): return op('-',a,b)
def co(a): return sub(3,a)
def eq(a,b): return op('=',a,b)
def le(a,b): return op('<=',a,b)
def lt(a,b): return op('<',a,b)
def neg(a): return op('not',a)
def both(*args): return op('and',*args)
def choose(a,x,y): return op('ite',a,x,y)
def given(*args): lines.append(op('assert',op('=>',both(*args[:-1]),args[-1])))
def require(*args): lines.extend(op('assert',a) for a in args)
def forbid(*args): require(neg(both(*args)))
def integer(name,lo=0,hi=3):
    lines.append('(declare-const '+name+' Int)')
    require(le(lo,name),le(name,hi))
    return name
def family(name): return [integer(name+str(i),1,2) for i in I]
def section(title): lines.append('; '+title)

# n(*J) is the dimension of the sum of the subspaces with indices in J.
# If base is given, the first offset elements already occur in that book.
def book(name,sizes,base=None,offset=0):
    def n(*J): return dim(tuple(sorted(set(J))))
    @lru_cache(None)
    def dim(J):
        if base and J[-1]<offset: return base(*J)
        if len(J)==1: return sizes[J[0]-offset]
        d=integer(name+'_'+'_'.join(map(str,J)))
        if len(J)==2:
            i,j=J
            require(le(n(i),d),le(n(j),d),le(d,add(n(i),n(j))))
        else:
            assert len(J)==3
            for k in J:
                i,j=[u for u in J if u!=k]
                require(le(n(i,j),d),le(add(d,n(k)),add(n(i,k),n(j,k))))
        return d
    for k in range(offset,offset+len(sizes)):
        for i in range(k):
            n(i,k)
            for j in range(i):
                for x,y,z in ((i,j,k),(i,k,j),(j,k,i)):
                    require(le(add(n(x,y),n(z)),add(n(x,z),n(y,z))))
    return n

def inc(n,i,j): return eq(n(i,j),n(j))  # ith space inside jth
def same(n,i,j): return both(inc(n,i,j),inc(n,j,i))
def meet(n,i,j): return sub(add(n(i),n(j)),n(i,j))
def flats(n,count):
    # Two subspaces contained in both k and l span at most their intersection.
    for i,j in combinations(range(count),2):
        for k,l in combinations([v for v in range(count) if v not in (i,j)],2):
            given(inc(n,i,k),inc(n,i,l),inc(n,j,k),inc(n,j,l),
                  le(n(i,j),meet(n,k,l)))

def dual(n,name):
    # In the dual problem ker A, im B become ker B^t, im A^t.
    def ix(t): return (t+4)%8 if t<8 else 17-t
    def m(*s): return dim(tuple(sorted(set(s))))
    @lru_cache(None)
    def dim(s):
        if len(s)==1: return co(n(ix(s[0])))
        if len(s)==2: return co(meet(n,ix(s[0]),ix(s[1])))
        d=integer(name+'_'+'_'.join(map(str,s)))
        for k in s:
            i,j=[x for x in s if x!=k]
            require(le(m(i,j),d),le(add(d,m(k)),add(m(i,k),m(j,k))))
        return d
    return m

def swap(n):
    return lambda *s:n(*[(t+4)%8 if t<8 else t for t in s])

section('Basic spaces. The preliminary lemma rules out invertible A,B,U,V.')
a,b,p,q=map(family,('a','b','p','q'))
X=book('X',a+p+[1,2,1])
Z=book('Z',b+q+[1,2,1])  # row spaces, in Z*
Y=book('Y',list(map(co,a))+b+[1,2])
H=book('H',list(map(co,p))+q+[1,2])
Yd,Hd=dual(Y,'Yd'),dual(H,'Hd')
# Indices 8,9 are complementary. In X and Z*, 10 is a line inside 9.
for n in [X,Z,Y,H]:
    require(eq(n(8,9),3))
    flats(n,11 if n in [X,Z] else 10)
for n in [X,Z]:
    require(inc(n,10,9))
    for i in I: require(eq(n(i,i+4),3))
    for i,j,k in combinations(I,3):
        require(eq(n(i,j,k),3),eq(n(i+4,j+4,k+4),3))
for i in I: require(le(3,add(a[i],q[i])),le(3,add(b[i],p[i])))
# u_i, v_i are the non-vanishing flags of the two scalars in the normal form.
u=[integer('u'+str(i),0,1) for i in I]
v=[integer('v'+str(i),0,1) for i in I]
for i in I:
    require(eq(u[i],sub(H(4+i,9),2)),eq(v[i],sub(H(i,8),H(i))))

def img(n,i,*s):
    # image of the sum of the argument spaces, through a map with kernel i
    return sub(n(i,*s),n(i))
R={(i,j):integer('r%d%d'%(i,j)) for i,j in ij}
S={(i,j):integer('s%d%d'%(i,j)) for i,j in ij}
for i,j in ij:
    require(eq(R[i,j],img(Y,i,j+4)),eq(S[i,j],img(H,j,i+4)))
    require(le(R[i,j],a[i]),le(R[i,j],b[j]),le(S[i,j],p[j]),le(S[i,j],q[i]))
    if i==j: require(le(3,add(R[i,i],S[i,i])))
    else: require(eq(R[i,j],S[i,j]))

def orient(N,M,X0,Z0,ev,ew,name):
    # N=Y, M=H or their dual books, X0 is the output book.
    section('Normal form and incidence '+name)
    def A(i,*js): return img(N,i,*[4+j for j in js])
    def V(j,*is_): return img(M,j,*[4+i for i in is_])
    def hit(i,j):
        # V_j h is nonzero and belongs to V_j im U_i.
        return both(eq(ew[j],1),inc3(M,8,j,4+i))
    for i in I:
        r=img(N,i,8)
        require(le(ev[i],r))
        given(eq(ew[i],1),inc(X0,8,4+i))
        given(eq(r,1),le(X0(i,9),add(X0(i),1)))
        given(eq(r,1),eq(ev[i],0),inc(X0,10,i))
        given(eq(ev[i],1),le(2,X0(i,10)))
        # V_i U_i cannot be a line contained in im A_i.
        forbid(hit(i,i),eq(V(i,i),1),inc(X0,8,i))
    for i,j in off:
        require(le(A(i,j),meet(X0,i,j+4)))
        given(hit(i,j),inc(X0,8,i))
        given(eq(A(i,j),X0(i)),inc(X0,8,i),eq(ew[j],1),hit(i,j))
        given(inc(X0,8,i),eq(ew[j],1),lt(0,A(i,j)),
              eq(meet(X0,i,4+j),1),hit(i,j))
        # Does the line A_i y occur in A_i im B_j?
        yes=both(eq(img(N,i,8),1),inc3(N,8,i,j+4))
        given(yes,le(X0(4+j,9),add(1,X0(4+j))))
        given(yes,eq(ev[i],0),inc(X0,10,4+j))
        given(yes,eq(ev[i],1),le(2,X0(4+j,10)))
        forbid(yes,hit(i,j),eq(A(i,j),1))
        given(eq(img(N,i,8),1),eq(ev[i],0),inc(X0,10,4+j),
              neg(yes),lt(A(i,j),meet(X0,i,4+j)))
        # A common kernel of B_i,B_j must map into ker V_j under U_i,
        # and the map V_i U_i is injective on this common kernel.
        require(le(co(Z0(i,j)),sub(M(i,j),M(i))))
        require(le(co(Z0(i+4,j+4)),sub(N(i,j),N(i))))
    for W,P in [(N,X0),(M,swap(X0))]:
        for i,j in off:
            # Project the diagonal identity modulo the opposite image at i.
            given(inc(P,j+4,i+4),
                  le(3,add(P(i+4),sub(W(i,4+i,4+j),W(i,4+j)))))
        for i,j,k in trip:
            d=img(W,i,j+4,k+4)
            require(le(d,P(4+j,4+k)),
                    le(add(d,P(i,4+j)),add(P(i),P(4+j,4+k))))
            given(lt(d,add(img(W,i,4+j),img(W,i,4+k))),
                  lt(P(4+j,4+k),add(P(4+j),P(4+k))))
            # B_j z=B_k z=0 implies U_i z lies in both kernels.
            T=Z0 if W==N else swap(Z0)
            T0=M if W==N else N
            require(le(T(j,i+4),add(T(j,k),meet(T0,j,k))))
    for i,j,k in trip:
        given(hit(i,j),hit(i,k),lt(A(i,j,k),add(A(i,j),A(i,k))))
        given(hit(i,j),eq(ew[k],1),eq(A(i,j,k),A(i,k)),hit(i,k))
        overlap=sub(add(A(i,j),A(i,k)),A(i,j,k))
        given(eq(ew[j],1),eq(ew[k],1),neg(hit(i,j)),
              lt(overlap,meet(X0,4+j,4+k)))
        cross=sub(add(V(j,i),V(j,k)),V(j,i,k))
        given(inc(X0,8,i),inc(X0,8,k),eq(ew[j],1),neg(hit(i,j)),
              lt(cross,meet(X0,i,k)))
    for i,k,j,l in quad:
        # Bound the intersection of all four off-diagonal images.
        left=sub(add(V(j,i),V(j,k)),V(j,i,k))
        right=sub(add(V(l,i),V(l,k)),V(l,i,k))
        low=sub(add(left,right),meet(X0,i,k))
        require(le(low,sub(add(A(i,j),A(i,l)),A(i,j,l))))
        given(eq(ew[j],1),eq(ew[l],1),neg(hit(i,j)),
              lt(low,meet(X0,4+j,4+l)))
        # Common-functional lemma (two indices i,k and complementary j,l).
        forbid(eq(M(j),1),same(M,j,l),eq(ew[j],1),inc(M,j,9),
               inc(M,j,i+4),inc(M,j,k+4),eq(M(i+4),2),eq(M(k+4),2),
               eq(ev[i],1),eq(ev[k],1),eq(M(i+4,k+4),3),eq(N(j+4,l+4),3))

    section('Images restricted to the distinguished hyperplanes '+name)
    # Index 10+j in NR is B_j ker beta, 10+i in MR is U_i ker beta,
    # 11+j in XR is V_j ker theta.
    NR=book(name+'N',[sub(Z0(j,8),1) for j in I],N,10)
    MR=book(name+'M',[sub(Z0(i+4,8),1) for i in I],M,10)
    XR=book(name+'X',[img(M,j,9) for j in I],X0,11)
    for i in I:
        require(inc(NR,i+10,i+4),inc(MR,i+10,i+4),inc(MR,i+10,9),
                inc(XR,i+11,i+4),le(2,XR(i,11+i)))
        given(eq(ew[i],1),eq(XR(i+11,8),X0(4+i)))
        given(eq(ew[i],0),eq(XR(i+11),X0(4+i)))
        given(eq(ev[i],1),eq(add(1,MR(i+10)),M(i+4)))
        require(le(2,add(img(NR,i,10+i),img(MR,i,10+i))))
    for i,j in off:
        r=img(NR,i,10+j)
        require(eq(r,img(MR,j,10+i)),le(r,meet(XR,i,11+j)),
                le(A(i,j),add(r,1)))
        given(lt(r,A(i,j)),both(inc(Z0,8,j),inc(Z0,8,4+i)))
        given(inc3(NR,8,i,10+j),eq(img(N,i,8),1),eq(ev[i],0),inc(XR,10,11+j))
        for k in [t for t in I if t!=i and t!=j]:
            d=img(NR,i,j+10,k+10)
            e=img(MR,j,i+10,k+10)
            require(le(add(d,XR(i,j+11)),add(XR(i),XR(j+11,k+11))),
                    le(add(e,XR(i,j+11)),add(XR(j+11),XR(i,k))),
                    le(add(img(NR,i,j+10,k+4),XR(i,j+11)),add(XR(i),XR(j+11,k+4))))
            given(lt(d,add(r,img(NR,i,k+10))),
                  lt(XR(11+j,11+k),add(XR(11+j),XR(11+k))))
            given(eq(r,XR(11+j)),eq(img(NR,i,k+10),XR(11+k)),eq(d,XR(11+j,11+k)))
            given(eq(r,XR(11+j)),eq(img(MR,j,k+10),r),eq(e,r))
            given(lt(e,add(r,img(MR,j,k+10))),lt(XR(i,k),add(XR(i),XR(k))))
    return MR

def inc3(n,i,j,k): return eq(n(i,j,k),n(j,k))
MR=orient(Y,H,X,Z,u,v,'P')
MD=orient(Yd,Hd,Z,X,v,u,'T')

section('Four-dimensional lift and complementary two-dimensional channel')
def raised(n,x,t):
    return add(n(t),choose(eq(x[t],1),img(n,t,8),0))
aa=[raised(X,u,i) for i in I]
bb=[raised(Z,v,j) for j in I]
pp=[img(H,j,9) for j in I]
qq=[sub(H(i+4,8),1) for i in I]
D={(i,j):integer('d%d%d'%(i,j),0,2) for i,j in ij}
W={(i,j):(D[i,j] if i!=j else integer('w%d'%i)) for i,j in ij}
for i,j in ij:
    d,w=D[i,j],W[i,j]
    active=both(eq(u[i],1),eq(v[j],1))
    for r,t,l,g,m in [(d,S[i,j],qq[i],pp[j],2),(w,R[i,j],aa[i],bb[j],4)]:
        require(le(r,l),le(r,g),le(add(l,g),add(m,r)),
                le(r,add(t,1)),le(t,add(r,1)))
        given(neg(active),eq(r,t))
    given(inc(H,8,4+i),eq(d,img(MR,j,10+i)))
    given(inc(H,j,9),eq(d,img(MD,i,10+j)))
    given(active,inc(H,8,4+i),inc(H,j,9),eq(add(d,1),S[i,j]))
    if i==j:
        require(le(3,add(d,w)))
        given(active,neg(inc(X,8,i)),neg(inc(Z,8,j)),eq(w,add(1,R[i,j])))
    else:
        # Membership in the image and row space of V_j U_i.
        x_in=inc3(H,8,j,4+i)
        beta_in=inc3(Hd,8,i,4+j)
        given(active,neg(x_in),neg(beta_in),eq(d,add(S[i,j],1)))
        given(active,neg(eq(x_in,beta_in)),eq(d,S[i,j]))
        given(active,beta_in,eq(add(1,img(MR,j,10+i)),R[i,j]))
        given(active,x_in,eq(add(1,img(MD,i,10+j)),R[i,j]))

# Subspace bound for products through a common space of dimension m.
for m,r,l,g in [(4,W,aa,bb),(2,D,qq,pp)]:
    for i,k in off:
        for j,t in off:
            require(le(add(r[i,t],l[k],g[j]),add(m,r[i,j],r[k,t],r[k,j])))
section('Exclude the three reciprocal matchings by the square lemma')
for j,k,l in permutations([1,2,3]):
    if k<l:
        forbid(*[eq(r,2) for r in a+b+p+q+aa+bb],
               *[eq(r,1) for r in pp+qq+u+v],
               *[eq(D[i,t],0) for i,t in [(0,j),(j,0),(k,l),(l,k)]])

def run_z3(code):
    # A Z3 executable can also be used on the --export output.
    try:
        import z3
    except ImportError:
        lib=ctypes.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
        def fn(name,result,*types):
            f=getattr(lib,'Z3_'+name)
            f.restype=result
            f.argtypes=types
            return f
        c,s=ctypes.c_void_p,ctypes.c_char_p
        print('Z3',fn('get_full_version',s)().decode(),flush=True)
        config=fn('mk_config',c)()
        ctx=fn('mk_context',c,c)(config)
        try:
            return fn('eval_smtlib2_string',s,c,s)(ctx,code.encode()).decode().strip()
        finally:
            fn('del_context',None,c)(ctx)
            fn('del_config',None,c)(config)
    print('Z3',z3.get_version_string(),flush=True)
    return z3.z3core.Z3_eval_smtlib2_string(z3.main_ctx().ref(),code).strip()

def check_boundary():
    # An actual local example with three invertible C's and one (1,1,2).
    # The first three blocks are taken from the earlier four-block example.
    def mat(*a):
        return [list(a[i:i+3]) for i in range(0,9,3)]
    A=[mat(-1,0,0, 1,0,0, 0,0,-1),mat(-1,0,0, 1,0,0, 0,1,0),
       mat(0,0,0, 0,-1,1, 0,0,0)]
    B=[mat(1,0,0, 0,0,0, 0,-1,0),mat(0,0,1, 0,-1,0, 0,0,0),
       mat(0,0,0, -1,0,0, 0,0,-1)]
    V=[mat(-1,0,0, 0,-1,0, 0,0,0),mat(-1,0,0, 0,1,0, 0,0,0),
       mat(0,0,1, 0,0,0, 0,1,0)]
    U=[mat(0,0,1, 0,0,1, 0,0,0),mat(1,0,0, -1,0,0, 0,0,0),
       mat(0,0,0, 0,1,0, 1,0,1)]
    As=mat(0,1,0, 0,0,0, 0,0,0)
    Bs=mat(0,0,0, 1,0,1, 0,0,0)
    L=[[1,0],[0,0],[0,1]]
    R=[[1,0,0],[0,1,0]]
    Q=[[0,0],[0,0],[-1,0]]
    Vs=[[0,0,0],[0,0,-1]]
    def mul(a,b):
        assert len(a[0])==len(b)
        return [[sum(i*j for i,j in zip(r,c)) for c in zip(*b)] for r in a]
    def diff(a,b):
        return [[i-j for i,j in zip(r,s)] for r,s in zip(a,b)]
    def det(a):
        (x,y,z),(u,v,w),(r,s,t)=a
        return x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)
    for i,j in product(range(3),repeat=2):
        d=diff(mul(A[i],B[j]),mul(V[j],U[i]))
        if i==j: assert det(d)==2
        else: assert d==[[0]*3 for _ in range(3)]
    for i in range(3):
        assert mul(As,mul(B[i],L))==mul(V[i],Q)
        assert mul(R,mul(A[i],Bs))==mul(Vs,U[i])
    delta=diff(mul(mul(R,As),mul(Bs,L)),mul(Vs,Q))
    assert delta==[[1,1],[-1,0]]
    # The stacked V has column rank three. The concatenated U has row rank three.
    assert det([V[0][0],V[0][1],V[2][0]])!=0
    assert det([[U[0][i][2],U[1][i][0],U[2][i][0]] for i in range(3)])!=0
    print('PASS: exact boundary example, 3 invertible blocks plus (1,1,2)')

def main():
    if not __debug__: raise SystemExit('Run without -O')
    check_boundary()
    parser=argparse.ArgumentParser()
    parser.add_argument('--export',type=Path)
    parser.add_argument('--write-only',action='store_true')
    parser.add_argument('--test',choices=['rank2','A1','U1','without-square','all'],default='all')
    cfg=parser.parse_args()
    if cfg.test=='rank2':require(*[eq(w,2) for w in a+b+p+q])
    if cfg.test=='A1':require(eq(a[0],1))
    if cfg.test=='U1':require(eq(q[0],1))
    if cfg.test=='without-square':del lines[-3:]
    code='\n'.join(lines)+'\n(check-sat-using qffd)\n'
    print(cfg.test,code.count('(declare-const'), 'variables,', code.count('(assert'), 'constraints')
    print('sha256',hashlib.sha256(code.encode()).hexdigest(),flush=True)
    if cfg.export:cfg.export.write_text(code,encoding='utf-8')
    if cfg.write_only:return
    start=time.monotonic()
    result=run_z3(code)
    print(result,'seconds',round(time.monotonic()-start,2),flush=True)
    expected='sat' if cfg.test=='without-square' else 'unsat'
    if result!=expected:raise SystemExit('Unexpected solver result')
    if expected=='sat':print('PASS: control relaxation only, not an example of matrices')
    else:print('PASS: inconsistent necessary dimension conditions')

if __name__=='__main__': main()
