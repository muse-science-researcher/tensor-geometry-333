"""Checks for 8336_defect_two.md. Run python verify_defect_two.py with SymPy.
All computations are exact. The universal exclusions are proved in the note.
"""
from itertools import product, permutations, combinations
import sympy as sp

M = sp.Matrix
I = sp.eye(3)
e = [I[:, i] for i in range(3)]
idx = range(3)


def patterns():
    # An entry 0,1,2,3 records (p==2)+2*(q==2).
    def canonical(w):
        opposite = tuple((d % 2)*2 + d//2 for d in w)
        return min(tuple(sorted(w)), tuple(sorted(opposite)))
    keep = set()
    for w in product(range(4), repeat=3):
        P = {i for i, b in enumerate(w) if b & 1}
        Q = {i for i, b in enumerate(w) if b & 2}
        if any(len(Q-{t}) > 1 for t in P):
            continue
        if any(len(P-{s}) > 1 for s in Q):
            continue
        if not P or not Q:
            kind = 'I'
        elif len(P) == 1 and P == Q:
            kind = 'II'
        else:
            kind = 'III'
            assert any(s in Q and t in P and k not in (P | Q)
                       for s, t, k in permutations(idx))
        keep.add((canonical(w), kind))
    assert len(keep) == 8
    print('Necessary patterns up to duality/permutation:', sorted(keep))


def check_blocks(items, delta):
    # Each tuple holds A,B,L,R,V,Q. Check the actual blocks, before any
    # cancellation of L on the right. Rows indexed by t, columns by s.
    assert all(L.rank() == R.rank() == L.cols == R.rows
               and A.rank() and B.rank() for A,B,L,R,V,Q in items)
    for s,t in product(range(len(items)), repeat=2):
        A, _, L, _, _, Q = items[s]
        _, B, _, R, V, _ = items[t]
        rhs = sp.eye(L.cols) if s == t else sp.zeros(R.rows, L.cols)
        assert R*A*B*L + V*Q == rhs, (s, t)
    V = M.vstack(*(i[4] for i in items))
    Q = M.hstack(*(i[5] for i in items))
    assert (V*Q).rank() == delta
    return Q*V


def boundary():
    k = [M([1,1]), M([1,2]), M([1,1])]
    ell = [M([[0,1]]), M([[1,0]]), M([[1,0]])]
    items = []
    for s in idx:
        A, B = sp.zeros(3), sp.zeros(3)
        for t,r in permutations([i for i in idx if i != s]):
            A[t,r] = -(ell[t]*k[s])[0]
            B[r,t] = 1
        U = k[s]*e[s].T
        V = e[s]*ell[s]
        C = (A*B + V*U).inv()
        items.append((A,B,C,I,V,U*C))
    A = e[0]*(e[1]+e[2]).T
    B = (e[0]+e[2])*e[1].T
    L0 = I[:,1:3]
    R = M.vstack(e[0].T, e[2].T)
    V = M([2,1])*M([[-1,1]])
    Q0 = M([0,1])*M([[-1,-1]])
    T = R*A*B*L0 + V*Q0
    assert T == M([[-1,-2],[-1,-1]])
    items.append((A,B,L0*T.inv(),R,V,Q0*T.inv()))
    assert [(x[2]*x[3]).rank() for x in items] == [3,3,3,2]
    result = check_blocks(items, 2)
    print('Boundary: 16/16 ordered blocks, local rank 2, local QV =',result)
    # This is a proper principal block, not the entire defect.
    assert result != sp.eye(2)


def check_profile():
    rows = [(16,5-f,f,21+5+f,21+5+f-27) for f in range(6)]
    assert rows[3] == (16,2,3,29,2)
    print('r=21 m=5 (n1,n2,n3,sum,delta):',rows)
    # rank sum 29, exactly three full matrices and at most one rank-2.
    assert [(29-n2-6,n2) for n2 in range(2)] == [(23,0),(22,1)]


def zero(m):
    return all(sp.cancel(x) == 0 for x in m)


def symbolic():
    x,y,z = sp.symbols('x y z', nonzero=True)
    a,b,c,d,g,h = sp.symbols('a b c d g h', nonzero=True)
    N = M([[0,a,b],[c,0,d],[g,h,0]])
    D = sp.diag(x,y,z)
    pencil = M([[0,a*z,b*y],[c*z,0,d*x],[g*y,h*x,0]])
    assert zero(pencil - x*y*z*D.inv()*N*D.inv())
    assert sp.expand(pencil.det() - (a*d*g+b*c*h)*x*y*z) == 0
    # Ratio of the two opposite entries for each anchor position.
    for j,k in permutations(idx,2):
        assert sp.expand(N.adjugate()[j,k]*N[k,j] -
                         N.adjugate()[k,j]*N[j,k]) in (a*d*g-b*c*h, b*c*h-a*d*g)
    H = sp.ones(3)/2 - I
    assert H*(sp.ones(3)-I) == I
    v = M([x,y,z])
    assert sp.expand(4*((v.T*H*D*H*v)[0]-x*y*z) +
                     (y+z-x)*(x+z-y)*(x+y-z)) == 0
    print('Pencil, inverse cofactor ratios, signed-sum cubic: PASS')


def sign_geometry():
    signs = [M([1,a,b]) for a,b in product([1,-1],repeat=2)]
    assert all(M.hstack(*p).rank() == 3 for p in combinations(signs,3))
    rays, cols = [], []
    H = sp.ones(3)/2-I
    for i,j in combinations(idx,2):
        for t in [1,-1]:
            w, r = e[i]+t*e[j], e[i]-t*e[j]
            rays.append(w)
            cols.append((w*r.T).reshape(9,1))
            for s in signs:
                D = sp.diag(*s)
                assert (w.T*D*H*D*r)[0] == 0
    G = M.hstack(*cols)
    assert G.rank() == 5
    assert all(G[:,list(h)].rank() == 5 for h in combinations(range(6),5))
    assert all(M.hstack(*p).rank() == 3 for p in combinations(rays,4))
    print('Four signs, six projective lines, dimension 5, single relation: PASS')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    patterns()
    boundary()
    check_profile()
    symbolic()
    sign_geometry()
    print('PASS')
