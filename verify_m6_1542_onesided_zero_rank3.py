from fractions import Fraction as F
# basis e1,e2,e3 domain; f1,f2,f3 codomain. B as columns images of e_i
B2=[[F(1),F(0),F(0)],[F(0),F(0),F(1)],[F(0),F(0),F(0)]]  # e1->f1,e2->0,e3->f2
B1=[[F(0),F(0),F(1)],[F(0),F(1),F(0)],[F(1),F(-1),F(-1)]] # e1->f3,e2->f2-f3,e3->f1-f3
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def apply(M,v): return [sum(M[i][j]*v[j] for j in range(3)) for i in range(3)]
P=[ [F(1),F(1),F(0)],[F(1),F(0),F(1)] ]  # e1+e2, e1+e3
Q1=[apply(B1,v) for v in P]; Q2=[apply(B2,v) for v in P]
print("rankB1,B2",rank(B1),rank(B2))
print("Q1 gens",Q1,"Q2 gens",Q2)
print("Q1=span f1,f2?", all(v[2]==0 for v in Q1), rank(Q1))
print("Q2=span f1,f2?", all(v[2]==0 for v in Q2), rank(Q2))
# ker A1=Kf1: A1B2|P1: B2 e1=f1, B2 e2=0 -> in ker yes
print("B2|P1 images",apply(B2,[F(1),F(0),F(0)]),apply(B2,[F(0),F(1),F(0)]))
# A2B1|P2: ker A2=Kf3; B1 e1=f3 (killed), B1 e3=f1-f3 -> rank1 nonzero mod f3
print("B1|P2 images",apply(B1,[F(1),F(0),F(0)]),apply(B1,[F(0),F(0),F(1)]))
# diagonal injectivity: A1 on im(B1|P1)=span(f3,f2-f3): ker=Kf1 disjoint? f1 not in span
print("im B1|P1",apply(B1,[F(1),F(0),F(0)]),apply(B1,[F(0),F(1),F(0)]))
print("im B2|P2",apply(B2,[F(1),F(0),F(0)]),apply(B2,[F(0),F(0),F(1)]))
# 2374 arithmetic
cum=[68117,133776,45182,23126,8361,2361,261,14]
new=[24570,52425,18041,9402,3685,1430,210,9]
print("2374 cum r-dist sum",sum(cum),"new sum",sum(new))
print("profiles 539432+125148=",539432+125148)
print("patterns check 434328287-132483342=",434328287-132483342)
