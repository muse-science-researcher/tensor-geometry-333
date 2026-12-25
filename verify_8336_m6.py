"""8336 m=6. Python 3, SymPy, z3-solver or system libz3. --export writes SMT-LIB to stdout."""
import ctypes, ctypes.util, sys
from itertools import permutations, combinations, product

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
        print('Z3',fn('get_full_version',s)().decode(),file=sys.stderr)
        config=fn('mk_config',c)()
        ctx=fn('mk_context',c,c)(config)
        try:
            return fn('eval_smtlib2_string',s,c,s)(ctx,code.encode()).decode().strip()
        finally:
            fn('del_context',None,c)(ctx)
            fn('del_config',None,c)(config)
    print('Z3',z3.get_version_string(),file=sys.stderr)
    return z3.z3core.Z3_eval_smtlib2_string(z3.main_ctx().ref(),code).strip()

statements = []

def post(a):
    statements.append('(assert ' + a + ')')

def op(a, *args):
    return '(' + a + ' ' + ' '.join(map(str, args)) + ')'

def eq(a, b):
    return op('=', a, b)

def OR(*a):
    return op('or', *a)

def AND(*a):
    return op('and', *a)

def no(a):
    return op('not', a)

def implies(*a):
    post(op('=>', AND(*a[:-1]), a[-1]))

def incidence(n):
    statements.clear()
    I = range(n)
    off = list(permutations(I, 2))

    def bit(t):
        statements.append('(declare-const ' + t + ' Bool)')
        return t

    def mat(t):
        return {(i, j): bit(t + str(i) + str(j)) for i in I for j in I}
    # See section 2 for X,Y,Z and equality matrices for each family.
    X, Y, Z, LX, RX, LY, RY, LZ, RZ, P, Q = map(mat, 'xyzabcdefpq')
    A = [bit('A%d' % i) for i in I]
    B = [bit('B%d' % i) for i in I]
    for i in I:
        for t in [X, Y, Z]:
            post(t[i, i])
        for t in [LX, RX, LY, RY, LZ, RZ]:
            post(t[i, i])
    for i, j in off:
        implies(A[i], no(X[i, j]))
        implies(B[j], no(Z[i, j]))
        implies(OR(A[i], B[j]), Y[i, j])
        for c, d in combinations([X, Y, Z], 2):
            post(OR(no(c[i, j]), no(d[i, j])))
        implies(Z[i, j], P[i, j])
        implies(X[i, j], Q[i, j])
        implies(P[i, j], no(X[i, j]))
        implies(P[i, j], no(Y[i, j]))
        implies(P[i, j], no(B[j]))
        implies(Q[i, j], no(Z[i, j]))
        implies(Q[i, j], no(Y[i, j]))
        implies(Q[i, j], no(A[i]))
        post(OR(P[i, j], Q[i, j], Y[i, j]))
        post(OR(no(A[i]), no(B[j])))
    # Equivalence, substitution, and two points on two lines.
    for W, L, R in [(X, LX, RX), (Y, LY, RY), (Z, LZ, RZ)]:
        for i, j in off:
            post(eq(L[i, j], L[j, i]))
            post(eq(R[i, j], R[j, i]))
            for k in I:
                if W != Y:
                    implies(L[i, j], no(B[k]) if W == Z else 'true', eq(W[i, k], W[j, k]))
                    implies(R[i, j], no(A[k]) if W == X else 'true', eq(W[k, i], W[k, j]))
                else:
                    implies(L[i, j], no(B[k]), eq(W[i, k], W[j, k]))
                    implies(R[i, j], no(A[k]), eq(W[k, i], W[k, j]))
                for M in (L, R):
                    implies(M[i, j], M[j, k], M[i, k])
            for k, l in combinations(I, 2):
                implies(*([no(A[i]), no(A[j])] if W == X else [no(B[k]), no(B[l])] if W == Z else []), no(W[i, k]), no(W[i, l]), no(W[j, k]), no(W[j, l]), OR(L[i, j], R[k, l]))
    for i, j in off:
        implies(A[i], no(LX[i, j]))
        implies(A[i], no(LY[i, j]))
        implies(B[j], no(RZ[i, j]))
        implies(B[j], no(RY[i, j]))
    # P and Q determine preimages.
    for i, j, k in permutations(I, 3):
        implies(P[i, j], P[i, k], eq(RY[j, k], RX[j, k]))
        implies(Q[j, i], Q[k, i], eq(LZ[j, k], LY[j, k]))
        implies(P[i, j], RY[j, k], RX[j, k], P[i, k])
        implies(Q[j, i], LZ[j, k], LY[j, k], Q[k, i])
    # Any two conditions in (3) imply the third.
    for i, j in off:
        for k in I:
            if k == j:
                continue
            for l in I:
                if l == i:
                    continue
                implies(Y[i, j], LZ[i, k], Q[k, j], no(Y[k, l]), no(Y[i, l]), P[i, l], RX[j, l])
                implies(Y[i, j], RX[j, l], P[i, l], no(Y[k, l]), no(Y[k, j]), Q[k, j], LZ[i, k])
                implies(Y[i, j], RX[j, l], P[i, l], LZ[i, k], Q[k, j], no(Y[k, l]))
    return '\n'.join(statements + ['(check-sat)'])

def local():
    # Each triple (i,j,k) contributes Eij, Ejk, Eki to A,B,C.
    pairs=['222 333','212 331','111 323','133 221']
    def mul(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
    def unit(p,q):
        return [[int((i,j)==(p,q)) for j in '123'] for i in '123']
    def mat(t,k):
        a,b=t.split()
        return [[x+y for x,y in zip(r,s)] for r,s in zip(
            unit(a[k],a[(k+1)%3]),unit(b[k],b[(k+1)%3]))]
    for t in pairs:
        assert all(len(set(c))==2 for c in zip(*t.split()))
    for s,t in product(pairs,repeat=2):
        a,b,c,d=mat(s,0),mat(t,1),mat(s,2),mat(t,2)
        assert mul(mul(d,a),mul(b,c))==(c if s==t else unit('0','0'))

def grids():
    # Zero positions: pairs of disjoint permutation matrices.
    # After fixing one permutation to the identity, classify the other.
    I=range(5)
    count={}
    for p in permutations(I):
        if any(i==p[i] for i in I):continue
        size=1
        j=p[0]
        while j:
            size+=1
            j=p[j]
        key='10' if size==5 else '4+6'
        count[key]=count.get(key,0)+1
    assert count=={'10':24,'4+6':20}
    # C10: check which x-coefficients are forced nonzero by consecutive bases.
    def triple(a):return {i%5 for i in (a,a+1,a+2)}
    bases=[triple(i) for i in I]
    for j in I:
        a,b,c,d,e=[(j+k)%5 for k in I]
        assert {a,d,e} in bases and {b,c,d} in bases
        assert {a,b,c} in bases
    for mask in range(1<<10):
        edges=[(j,(j+s)%5) for j in I for s in (-1,1)]
        used=[e for k,e in enumerate(edges) if mask>>k&1]
        parts=[]
        for a,b in used:
            w={a,b}
            for t in parts[:]:
                if t&w:
                    parts.remove(t)
                    w.update(t)
            parts.append(w)
        assert len(parts)<=2
    # 4+6: columns left when testing row i and w_k.
    N=[{2,3,4},{2,3,4},{0,1,2},{0,1,3},{0,1,4}]
    for i,j,k in permutations([2,3,4]):
        assert set(I)-N[i]=={j,k}
        assert N[j]&N[k]=={0,1}
    print('grids',count)

def ranks():
    import sympy as s
    from random import Random
    rng=Random(8336)
    kron=s.kronecker_product
    def invertible(m):
        v=s.eye(m)
        for _ in range(2*m):
            i,j=rng.sample(range(m),2)
            v[i,:]+=rng.choice([-1,1])*v[j,:]
        return v
    def basis(A):
        return s.Matrix.hstack(s.zeros(A.cols,0),*A.nullspace())
    def family(x,mode):
        h=6-x
        if mode==0:
            return invertible(6)[:h,:]
        M=s.eye(h)
        return M.row_join(s.Matrix(h,x,lambda i,j:int(i%2==j)))
    count=unequal=0
    for f,x,y in product(range(7),range(3),range(3)):
        if x<y:continue
        n=6-f
        A=family(x,f%2)
        B=family(y,1-f%2)
        alpha,beta=basis(A),basis(B)
        C=[];inv=[]
        for i in range(6):
            U,V=invertible(3),invertible(3)
            if i<n and i%2==0:V=s.eye(3)
            H=s.diag(1,1,int(i>=n))
            C.append(U*H*V)
            inv.append(V.inv()*H*U.inv())
        vals=[]
        for tr in [False,True]:
            cs=[c.T if tr else c for c in C]
            gs=[c.T if tr else c for c in inv]
            ra=s.zeros(0,3*x)
            rb=s.zeros(0,3*y)
            big=s.zeros(3*A.rows,3*B.rows)
            T=s.zeros(3*y,3*x)
            for i,(c,g) in enumerate(zip(cs,gs)):
                assert c*g*c==c
                big+=kron(A[:,i]*B[:,i].T,c)
                if i<n and x:
                    ra=ra.col_join(kron(alpha[i,:],basis(c.T).T))
                if i<n and y:
                    rb=rb.col_join(kron(beta[i,:],basis(c).T))
                if x*y:
                    T+=kron(beta[i,:].T*alpha[i,:],g)
            k=(basis(rb).T*T*basis(ra)).rank()
            predicted=12+f-3*(x+y)+ra.rank()+rb.rank()+k
            direct=big.rank()
            assert direct==predicted,(f,x,y,tr,direct,predicted)
            count+=1
            vals.append(direct)
        unequal+=int(vals[0]!=vals[1])
    print('exact ranks:',count,'comparisons,',unequal,'unequal pairs')
    assert unequal>0

if __name__=='__main__':
    if '--export' in sys.argv:
        print(incidence(6))
        sys.exit()
    ranks()
    local()
    grids()
    code='\n'.join('(reset)\n'+incidence(n) for n in (4,5,6))
    ans=run_z3(code).split()
    print('incidence 4/5/6:',ans)
    assert ans==['sat','sat','unsat']
    print('PASS')
