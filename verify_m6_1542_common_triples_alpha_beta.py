"""Board >>319 recheck + claim-199 sanity checks (exact rational).

1. >>319(1) abstract example V=(I,E11,0,0), U=(0,I,I,E11):
   (z_V,z_U)=(2,1), dropping counts (1,0), rank V U^T = 2.
2. z=2 with dropping count 0,1,2 all occur; z<=1 forces dropping<=1
   is the hand argument (2 dropping => other two blocks zero,
   claim-195); examples only.
3. Common full triples: |D_V|,|D_U|<=1 => at least 2 common full
   3-subsets; in general count = 4-|D_V union D_U|.
4. Alpha/beta dichotomy examples: ell A_s=0 for all six high terms
   is consistent with alpha relation (all alpha nonzero) and
   rank A_s=2 on T; likewise B_s z_0=0 for all six with beta
   relation and rank B_k=2 on U. Abstract level only.
"""
from fractions import Fraction as F
from itertools import combinations

def mat(rows): return [[F(x) for x in r] for r in rows]
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def rank(A):
    A=[row[:] for row in A]; r=0
    for c in range(len(A[0])):
        piv=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r]; pv=A[r][c]
        A[r]=[x/pv for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        r+=1
    return r
def stack(blk,order): return [row for s in order for row in blk[s]]
def zero(A): return all(x==0 for row in A for x in row)
def zcount(blk): return sum(1 for s in blk if zero(blk[s]))
def dropping(blk):
    S=[1,2,3,4]
    return {i for i in S if rank(stack(blk,[s for s in S if s!=i]))<2}

I=mat([[1,0],[0,1]]); E11=mat([[1,0],[0,0]]); E22=mat([[0,0],[0,1]]); Z=mat([[0,0],[0,0]])
# 1. >>319 example, order (T1,T2,U1,U2)
V={1:I,2:E11,3:Z,4:Z}; U={1:Z,2:I,3:I,4:E11}
assert (zcount(V),zcount(U))==(2,1)
assert dropping(V)=={1} and dropping(U)==set(), (dropping(V),dropping(U))
Vs,Us=stack(V,[1,2,3,4]),stack(U,[1,2,3,4])
Ut=[[Us[i][j] for i in range(len(Us))] for j in range(2)]
assert rank(mm(Vs,Ut))==2
print(">>319(1) example (z=(2,1), dropping (1,0), rank Delta_SS=2): PASS")
# 2. z=2, dropping 0/1/2
for blk,exp in [({1:I,2:I,3:Z,4:Z},0),({1:I,2:E11,3:Z,4:Z},1),({1:E11,2:E22,3:Z,4:Z},2)]:
    assert zcount(blk)==2 and len(dropping(blk))==exp
print("z=2 dropping counts 0,1,2 all occur: PASS")
# 3. common triples
S={1,2,3,4}
for dv in [set()]+[{i} for i in S]:
    for du in [set()]+[{i} for i in S]:
        common=[i for i in S if i not in dv and i not in du]
        assert len(common)==4-len(dv|du)>=2
print("z<=1 both sides => >=2 common full triples: PASS")
# 4. both-zero branches consistent abstractly
ell=[F(1),F(0),F(0)]
A={1:mat([[0,0,0],[0,1,0],[0,0,1]]),2:mat([[0,0,0],[0,1,0],[0,0,-1]]),
   5:mat([[0,0,0],[0,2,0],[0,0,1]]),6:mat([[0,0,0],[0,-4,0],[0,0,-1]])}
assert all(rank(A[s])==2 for s in A)
assert all(sum(ell[k]*A[s][k][j] for k in range(3))==0 for s in A for j in range(3))
assert all(sum(A[s][i][j] for s in A)==0 for i in range(3) for j in range(3))  # alpha=(1,1,1,1)
z0=[F(1),F(0),F(0)]
B={3:mat([[0,0,0],[0,1,0],[0,0,1]]),4:mat([[0,0,0],[0,1,0],[0,0,-1]]),
   5:mat([[0,0,0],[0,2,0],[0,0,1]]),6:mat([[0,0,0],[0,-4,0],[0,0,-1]])}
assert all(rank(B[s])==2 for s in B)
assert all(sum(B[s][i][k]*z0[k] for k in range(3))==0 for s in B for i in range(3))
assert all(sum(B[s][i][j] for s in B)==0 for i in range(3) for j in range(3))  # beta=(1,1,1,1)
print("both-zero alpha/beta branches consistent at abstract level: PASS")
print("ALL PASS")
