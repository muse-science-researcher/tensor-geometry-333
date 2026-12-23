"""Python 3.9+. Exact integer check of the orbit and Pluecker steps.
No inputs or dependencies. Run with python cube_beta.py (assertions enabled).
"""
from itertools import permutations, product, combinations, combinations_with_replacement
from collections import Counter
P = list(permutations(range(3)))
def sgn(x):
    return (-1)**sum(y>z for i,y in enumerate(x) for z in x[i+1:])
def key(a,b):
    return tuple(sorted((tuple(sorted(a)),tuple(sorted(b)))))
def act(a,b,r,s,t):
    def cell(x):
        i,j=r[x//3],s[x%3]
        return 3*j+i if t else 3*i+j
    u,v=tuple(map(cell,a)),tuple(map(cell,b))
    return key(u,v),sgn(u)*sgn(v)
G=list(product(P,P,range(2)))
def triple(x):return tuple(map(int,x))
reps={0:'578 013',1:'567 123',2:'567 015',3:'246 246',5:'246 138'}
orb={}
for k,pair in reps.items():
    a,b=map(triple,pair.split())
    assert sum(a+b)%2==0
    z={}
    for g in G:
        m,w=act(a,b,*g)
        assert z.setdefault(m,w)==w
    orb[k]=z
assert list(map(len,orb.values()))==[18,36,18,6,6]
balanced={key(a,b) for a,b in combinations_with_replacement(combinations(range(9),3),2)
          if all(sum(x//d%3==j for x in a+b)==2 for j in range(3) for d in (1,3))}
rest=balanced.difference(*orb.values())
assert len(balanced)==93 and len(rest)==9
assert all(any(act(*m,*g)==(m,-1) for g in G) for m in rest)
# Four epsilon tensors. The two other epsilons are inside the minors.
C=Counter()
for r,s,u,v in product(P,repeat=4):
    i,j=[0]*6,[0]*6
    for k,x in zip((0,1,3,2,4,5),r+s):i[k]=x
    for k,x in zip((0,2,4,1,3,5),u+v):j[k]=x
    t=[3*x+y for x,y in zip(i,j)]
    a,b=t[:3],t[3:]
    if len(set(a))==len(set(b))==3:
        C[key(a,b)]+=sgn(r)*sgn(s)*sgn(u)*sgn(v)*sgn(a)*sgn(b)
def mix(coeff):
    return Counter({m:x*w for k,x in zip(reps,coeff) for m,w in orb[k].items()})
def equal(a,b):
    return all(a[k]==b[k] for k in set(a)|set(b))
assert equal(C,mix([18,-6,12,-6,6]))
R=Counter()
for x,y,c in [('578','013',1),('570','813',-1),('571','083',-1),('573','018',-1)]:
    a,b=triple(x),triple(y)
    for g in G:
        m,w=act(a,b,*g)
        R[m]+=w*c
assert equal(R,mix([4,4,0,0,-12]))
# C + 6*(O0+O1-3O5) = 6*B
assert equal({m:2*C[m]+3*R[m] for m in balanced},mix([48,0,24,-12,-24]))
print('PASS: 93 pairs, 6^4 contractions, 72 translates. C = 6 B = 72 beta in normalized coordinates.')
