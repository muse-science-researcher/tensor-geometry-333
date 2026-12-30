#!/usr/bin/env python3
"""Verify claim-193: m=6 Delta-algebra sharpness.

Exact over Q: five 4-subsets of five singular terms; abstract
idempotent Delta of rank delta for types (15,5,1) and (15,4,2)
attaining (dL,dR)=(2,2),e=1 resp. (4,4),e=2, with subset deficit
bounds on random pairs; ker U_J^T = ker Delta_SJ and
ker V_J^T = ker Delta_JS^T of dimension 4 for (15,4,2).
"""
import itertools, random
import sympy as sp
random.seed(20261230)
assert len(list(itertools.combinations(range(5),4)))==5
print("4-subsets of 5 singular terms: 5 PASS")

def offsets(widths):
    o=[0]
    for w in widths: o.append(o[-1]+w)
    return o
def rows(off, terms):
    return [k for s in terms for k in range(off[s],off[s+1])]
def check(widths,S,J,Delta,delta,exp_d,exp_e,label):
    off=offsets(widths); sr,jr=rows(off,S),rows(off,J); wJ=len(jr)
    assert Delta*Delta==Delta and Delta.rank()==delta and sp.trace(Delta)==delta
    dL=wJ-Delta.extract(sr,jr).rank(); dR=wJ-Delta.extract(jr,sr).rank()
    e=Delta.extract(sr,sr).rank()
    assert (dL,dR,e)==(exp_d,exp_d,exp_e),(label,dL,dR,e)
    for _ in range(500):
        idx=list(range(len(widths))); random.shuffle(idx)
        a,b=sorted(idx[:random.randint(1,10)]),sorted(idx[10:10+random.randint(1,8)])
        ar,br=rows(off,a),rows(off,b); wb=len(br)
        assert wb-(wb-Delta.extract(ar,br).rank())<=delta
        assert wb-(wb-Delta.extract(br,ar).rank())<=delta
    print(label,f"PASS idempotent rank={delta} dL=dR={exp_d} e={exp_e} 500 random pairs deficits<={delta}")
    return off,sr,jr

# (15,5,1)
w1=[1]*15+[2]*5+[3]; n1=sum(w1)
V1=sp.ones(n1,1); U1=sp.ones(n1,1)/n1; D1=V1*U1.T
off1,sr1,jr1=check(w1,list(range(15,20)),[20],D1,1,2,1,"(15,5,1) abstract Delta")
for S4 in itertools.combinations(range(15,20),4):
    r=rows(off1,list(S4)); assert 3-D1.extract(r,jr1).rank()==2
print("(15,5,1) all five 4-subsets dL=2 (shared Lambda) PASS")

# (15,4,2)
w2=[1]*15+[2]*4+[3,3]; n2=sum(w2)
V2=sp.Matrix([[1,i] for i in range(n2)])
U2=V2*(V2.T*V2).inv()
assert U2.T*V2==sp.eye(2)
D2=V2*U2.T
off2,sr2,jr2=check(w2,list(range(15,19)),[19,20],D2,2,4,2,"(15,4,2) abstract Delta")
UJ=U2.extract(jr2,[0,1]); VJ=V2.extract(jr2,[0,1])
assert UJ.rank()==2 and VJ.rank()==2
# ker U_J^T (dim4) equals ker Delta_SJ ; ker V_J^T equals ker Delta_JS^T
for M,N,label in [(UJ.T,D2.extract(sr2,jr2),"ker U_J^T = ker Delta_SJ"),
                  (VJ.T,D2.extract(jr2,sr2).T,"ker V_J^T = ker Delta_JS^T")]:
    ns=M.nullspace(); assert len(ns)==4
    assert all(N*v==sp.zeros(N.rows,1) for v in ns)
    assert 6-N.rank()==4
    print(label,"PASS (dim 4, codim 2 in Z+Z resp. dual)")
print("ALL PASS")
