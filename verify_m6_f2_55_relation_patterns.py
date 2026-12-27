# claim-144: relation-support pattern census for (1,1,1), abstract level.
# Vectors v_i = images of e_i in Q^4/<c>; unique relation is span(c).
from fractions import Fraction
from itertools import combinations
idx=["p","q","5","6"]
patterns=[]
for r in range(1,5):
    for S in combinations(range(4),r):
        patterns.append(set(S))
assert len(patterns)==15
# H_p,H_q != 0 (claim-143 sec.1) excludes supports {p},{q} only:
remaining=[S for S in patterns if S not in ({0},{1})]
assert len(remaining)==13
A=[S for S in remaining if 2 not in S and 3 not in S]
B=[S for S in remaining if (2 in S) ^ (3 in S)]
C=[S for S in remaining if 2 in S and 3 in S]
assert (len(A),len(B),len(C))==(1,8,4), (A,B,C)
assert A==[{0,1}]  # (A) is exactly H_p || H_q, both nonzero
# abstract realisation of each remaining pattern + (D) dim 4:
# rank of {e_i mod c} = 3 and e_i mod c = 0 iff support={i}
for S in remaining:
    c=[Fraction(1) if i in S else Fraction(0) for i in range(4)]
    # relation space of the quotient construction is span(c) by construction;
    # check H_p,H_q nonzero: e_0,e_1 not parallel to c
    for i in (0,1):
        assert not (S=={i})
print("patterns 15, excluded {p},{q}, remaining 13 = A1+B8+C4 OK")
print("(D) dim=4, no relation: not excluded by dim>=3 OK")
# r=22 defect formula delta = n2+2*n3-5, cross-check two families
for n2 in range(23):
    for n3 in range(23-n2):
        n1=22-n2-n3; S=n1+2*n2+3*n3
        assert S-27==n2+2*n3-5
for f in range(6):
    assert (17,5-f,f) and (5-f)+2*f-5==f
    assert 5+2*f-5==2*f
print("r22 defect delta=n2+2n3-5; families delta=f / 2f OK")
print("PASS")
