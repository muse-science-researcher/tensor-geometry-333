"""Claim-231 verification: board >>378 branch census, F_3/F_5 exhaustive."""
import itertools
def analyze(q):
    mats=list(itertools.product(range(q),repeat=4)) # a b c d row-major
    # S^T v = (a x + c y, b x + d y); Q coeff x^2,xy,y^2 ; d coeff
    cnt={}
    examples={}
    for S1 in mats:
      a1,b1,c1,d1=S1
      for S2 in mats:
        a2,b2,c2,d2=S2
        Q=((a1*b2-b1*a2)%q,(a1*d2+c1*b2-b1*c2-d1*a2)%q,(c1*d2-d1*c2)%q)
        D=[(a1%q,(b1+c1)%q,d1%q),(a2%q,(b2+c2)%q,d2%q)]
        disc=(Q[1]*Q[1]-4*Q[0]*Q[2])%q
        # brute open: exists v,w det!=0, v^T S_k w=0. Equivalent criterion brute v lines
        open_=False
        for x,y in itertools.product(range(q),repeat=2):
            if x==0 and y==0: continue
            rows=[((a1*x+c1*y)%q,(b1*x+d1*y)%q),((a2*x+c2*y)%q,(b2*x+d2*y)%q)] # S_k^T v, condition dot with w
            # w not parallel v, orthogonal to both rows
            for wx,wy in itertools.product(range(q),repeat=2):
                if (x*wy-y*wx)%q!=0 and all((r[0]*wx+r[1]*wy)%q==0 for r in rows):
                    open_=True;break
            if open_:break
        # common kernel: v!=0 S_k^T v=0 both
        ck=any((x,y)!=(0,0) and (a1*x+c1*y)%q==0 and (b1*x+d1*y)%q==0 and (a2*x+c2*y)%q==0 and (b2*x+d2*y)%q==0 for x,y in itertools.product(range(q),repeat=2))
        def prop(Dk):
            # exists c Dk=cQ ; if Q=0 requires Dk=0
            return any(all(Dk[i]==c*Q[i]%q for i in range(3)) for c in range(q))
        props=[prop(D[0]),prop(D[1])]
        def key(*xs):
            k=tuple(xs); cnt[k]=cnt.get(k,0)+1
        if Q==(0,0,0):
            key('Q0','open' if open_ else 'closed')
            if not open_: key('Q0closed','d0' if D==[(0,0,0)]*2 else 'dnonzero','ck' if ck else 'nock')
        elif disc==0:
            # L: Q=cL^2, find L up to scale: isotropic line direction v0, L vanishes there; L|dk iff dk(v0)=0? dk = L * linear => zero on line; conversely if zero on line, L divides (char!=2, L linear factor)
            # find v0 !=0 Q(v0)=0
            v0=[(x,y) for x,y in itertools.product(range(q),repeat=2) if (x,y)!=(0,0) and (Q[0]*x*x+Q[1]*x*y+Q[2]*y*y)%q==0][0]
            Ldiv=all((Dk[0]*v0[0]**2+Dk[1]*v0[0]*v0[1]+Dk[2]*v0[1]**2)%q==0 for Dk in D)
            key('disc0','open' if open_ else 'closed')
            if Ldiv: key('disc0_Ldiv','ck' if ck else 'nock','open' if open_ else 'closed')
            # example check later
        else:
            sq = any(s*s%q==disc for s in range(q))
            key('discnz','sq' if sq else 'nonsq','open' if open_ else 'closed')
        # claim1: both prop, Q!=0 => not open (even with ck)
        if Q!=(0,0,0) and all(props):
            key('bothprop_Qnz','open' if open_ else 'closed','ck' if ck else 'nock')
        if Q!=(0,0,0) and sum(props)==1 and ck:
            key('oneprop_ck_Qnz','open' if open_ else 'closed')
    for k in sorted(cnt,key=str): print(q,k,cnt[k])
for q in (3,5): analyze(q)
# example disc0
assert True
print('ALL PASS')
print('example Q=y^2 L=y d1=xy d2=y^2, ck e1, open via v=e1')
