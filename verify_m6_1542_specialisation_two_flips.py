import itertools
def matvec(S,v,q): return tuple(sum(S[i][j]*v[j] for j in range(2))%q for i in range(2))
def dot(a,b,q): return sum(x*y for x,y in zip(a,b))%q
def det(v,w,q): return (v[0]*w[1]-v[1]*w[0])%q
def count(Ss,q):
    return sum(1 for v in itertools.product(range(q),repeat=2) for w in itertools.product(range(q),repeat=2)
               if det(v,w,q)!=0 and all(dot(v,matvec(S,w,q),q)==0 for S in Ss))
# 1. single equation v2*w1=0: S=E21, count (q-1)^2(2q-1)
for q in [3,5,7,11]:
    n=count([[[0,0],[1,0]]],q); print('v2w1=0 q',q,n,'formula',(q-1)**2*(2*q-1)); assert n==(q-1)**2*(2*q-1)
# 2. arithmetic family S1=I, S2=[[0,-1],[-t,0]] over F7: squares open 72, nonsquares 0; t=0 open
for q in [7,11,13]:
    sq={x*x%q for x in range(1,q)}
    for t in range(q):
        S2=[[0,q-1],[(-t)%q,0]]; n=count([[[1,0],[0,1]],S2],q)
        print(f'arith q={q} t={t} square={t in sq} det!=0 sols={n}')
        if t==0: assert n>0
        elif t==q-1: assert n==0  # t=-1 geometric exception: d=0 on Q-zero lines
        elif t in sq: assert n>0
        else: assert n==0
# 3. Q,d formulas symbolic check over integers, random-ish grid
for t in range(-3,6):
    for v1 in range(-3,4):
        for v2 in range(-3,4):
            S2=[[0,-1],[-t,0]]
            Stv=(-t*v2,-v1); Q=v1*Stv[1]-v2*Stv[0]
            assert Q==-(v1*v1-t*v2*v2)
            d1=v1*v1+v2*v2; d2=v1*(-v2)+v2*(-t*v1)
            assert d2==-(1+t)*v1*v2
print('Q,d formulas OK; t=-1: d2 identically 0, d1=-Q so d=0 on Q-zero lines')
# 4. t=-1 over F5 (Q isotropic there since -1 is square): still closed?
# t=-1=4 in F5 is a square, but d vanishes on zero lines -> count 0, unlike other squares
for q,t in [(5,4),(13,12),(7,6)]:
    S2=[[0,q-1],[(-t)%q,0]]; n=count([[[1,0],[0,1]],S2],q)
    print(f't=-1 q={q} det!=0 sols={n}'); assert n==0
# 5. geometric flip: common kernel v!=0 for both S_k^T always opens (sample all pairs F3 with common kernel)
q=3; mats=[[[a,b],[c,d]] for a in range(q) for b in range(q) for c in range(q) for d in range(q)]
checked=0
for S1 in mats:
    for S2 in mats:
        def tr(S): return [[S[j][i] for j in range(2)] for i in range(2)]
        if any(v!=(0,0) and matvec(tr(S1),v,q)==(0,0) and matvec(tr(S2),v,q)==(0,0)
               for v in itertools.product(range(q),repeat=2)):
            checked+=1; assert count([S1,S2],q)>0
print('common-kernel pairs F3',checked,'all open')
print('ALL PASS')
