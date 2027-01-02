import itertools
def counts(q):
    mats=list(itertools.product(range(q),repeat=4))
    both=one_spec=one_either=0
    for S1 in mats:
      a1,b1,c1,d1=S1
      for S2 in mats:
        a2,b2,c2,d2=S2
        Q=((a1*b2-b1*a2)%q,(a1*d2+c1*b2-b1*c2-d1*a2)%q,(c1*d2-d1*c2)%q)
        if Q==(0,0,0): continue
        D=[(a1,(b1+c1)%q,d1),(a2,(b2+c2)%q,d2)]
        props=[any(all(Dk[i]==cc*Q[i]%q for i in range(3)) for cc in range(q)) for Dk in D]
        ck=any((x,y)!=(0,0) and (a1*x+c1*y)%q==0 and (b1*x+d1*y)%q==0 and (a2*x+c2*y)%q==0 and (b2*x+d2*y)%q==0 for x,y in itertools.product(range(q),repeat=2))
        if all(props): both+=1; assert not ck
        if ck and props[0] and not props[1]: one_spec+=1
        if ck and sum(props)==1: one_either+=1
    print(q,'both',both,'formula',q*(q-1)**2*(q+1)*(q*q+q+1),'one_spec',one_spec,'formula',q*(q+1)*(q-1)**2,'one_either',one_either)
    assert both==q*(q-1)**2*(q+1)*(q*q+q+1)
    assert one_spec==q*(q+1)*(q-1)**2 and one_either==2*one_spec
for q in (2,3,5,7): counts(q)

# Parametrisation bijection (char != 2): direction [Q0] in P^2 (fixed rep),
# (c1,t1,c2,t2) with c1 t2 - c2 t1 != 0  ->  S_k = c_k A + t_k J,
# A symmetric matrix of Q0 (Q0 = p x^2 + r xy + s y^2, A=[[p,r/2],[r/2,s]]),
# J=[[0,1],[-1,0]]. Check image = both-proportional Q!=0 set, and Q(S)=(det)Q0.
def param(q):
    inv2=(q+1)//2
    reps=[]
    for Q0 in itertools.product(range(q),repeat=3):
        if Q0==(0,0,0): continue
        # fixed rep: first nonzero coeff =1
        first=next(v for v in Q0 if v)
        if first==1: reps.append(Q0)
    assert len(reps)==q*q+q+1
    image=set()
    for Q0 in reps:
        p,r,s=Q0; A=((p,r*inv2%q),(r*inv2%q,s))
        for c1,t1,c2,t2 in itertools.product(range(q),repeat=4):
            det=(c1*t2-c2*t1)%q
            if det==0: continue
            S=[]
            for c,t in ((c1,t1),(c2,t2)):
                S.append(((c*A[0][0])%q,(c*A[0][1]+t)%q,(c*A[1][0]-t)%q,(c*A[1][1])%q))
            a1,b1,cc1,d1=S[0]; a2,b2,cc2,d2=S[1]
            Q=((a1*b2-b1*a2)%q,(a1*d2+cc1*b2-b1*cc2-d1*a2)%q,(cc1*d2-d1*cc2)%q)
            assert Q==tuple(det*v%q for v in Q0), (q,Q0,S,Q,det)
            image.add(tuple(S))
    print(q,'param image',len(image),'expected',q*(q-1)**2*(q+1)*(q*q+q+1))
    assert len(image)==q*(q-1)**2*(q+1)*(q*q+q+1)
for q in (3,5,7): param(q)
print('ALL PASS')
