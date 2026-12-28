"""Python 3 + Z3 shared library, no Python bindings required. See docs/r22-1750-jzero-family.md."""
import ctypes as c
import ctypes.util
lib=c.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
def fun(name,t,*a):
 f=getattr(lib,'Z3_'+name);f.restype=t;f.argtypes=a;return f
p=c.c_void_p
ctx=fun('mk_context',p,p)(fun('mk_config',p)())
evalz=fun('eval_smtlib2_string',c.c_char_p,p,c.c_char_p)

from itertools import combinations
A='123';B='abcd';F='efgh';S='ijklmnop';R=A+B+F+S
# FH FI GH GI; singles B C A D BC AD AB CD
H=A+'aco';I=A+'bdp';P=A+'ab'+F+'ijm';G=A+'cd'+F+'kln'
def mk(types):
 T='01234'; d=[];a=d.append
 def var(x):a('(declare-const '+x+' Bool)');return x
 def add(x):a('(assert '+x+')')
 def neg(x):return '(not '+x+')'
 def op(o,L):return '('+o+' '+' '.join(L)+')'
 def both(*L):return op('and',L)
 def any1(*L):return op('or',L)
 def le(L,k):return op('(_ at-most '+str(k)+')',list(L))
 def imp(x,y):add('(=> '+x+' '+y+')')
 def lv(t,r):return 'l'+t+r
 def q(t,r):return 'q'+t+r
 def j(t,r):return 'j'+t+r
 def on(r):return 'n'+r
 N={r:[var('n'+r+str(i)) for i in range(1,3)]+[var(on(r))] if r in A else [var(on(r))] for r in R}
 for r in A:
    for x in N[r][:2]:imp(x,on(r))
    imp(N[r][0],N[r][1])
 add(le((neg(x) for r in R for x in N[r]),8))
 add(le((on(r) for r in S),3))
 for x,y in zip(F,F[1:]):imp(on(y),on(x))
 for group in (H,I,P,G):
    add(le((neg(on(r)) for r in group),len(group)-(4 if group in (H,I) else 6)))
 for t in T:
    typ=types[int(t)]
    for r in R:
        var(lv(t,r));var(q(t,r));var(j(t,r))
        auto=typ=='x' and r in 'cdklnop' or typ=='y' and r in 'abijmop'
        if r in S:add(neg(q(t,r)))
        imp(j(t,r),both(on(r),neg(lv(t,r)),neg(q(t,r))))
        if auto:add(neg(j(t,r)))
        elif r not in A:imp(on(r),any1(j(t,r),lv(t,r),q(t,r)))
    add(le((j(t,r) for r in R),1));add(any1(*(j(t,r) for r in R)))
    for group,k in [(H,2),(I,2),('ijkl',1),('mnop',2)]:
        add(le((lv(t,r) for r in group),k))
    for group in (H,I):add(le((q(t,r) for r in group if r not in S),2))
    add(any1(*(le((lv(t,r) for r in group),3) for group in (P,G))))
    add(neg(both(q(t,'1'),q(t,'2'))))
    if typ!='t':
        for r in '12':add(neg(q(t,r)))
 for r in R:
    add(le((q(t,r) for t in T),2))
    add(le((j(t,r) for t in T),3 if r in A else 1))
    if r in A:
        for t,u,v in combinations(T,3):
            costs=[both(neg(lv(i,r)),neg(q(i,r)),neg(j(i,r))) for i in (t,u,v)]
            add(le(N[r]+costs,3))
        add(le([j(t,r) for t in T]+[neg(x) for x in N[r]],3))
 for t,u in combinations(T,2):
    eq=var('e'+t+u)
    for r in R:imp(eq,'(= '+lv(t,r)+' '+lv(u,r)+')')
    imp(neg(eq),le([both(lv(t,r),lv(u,r)) for r in R],1))
    add(le([both(q(t,r),q(u,r)) for r in A+B],1))
 a('(check-sat)')
 script='(reset)\n'+'\n'.join(d)
 res=evalz(ctx,script.encode()).decode().strip()
 print(types,res,flush=True)
 if res!='unsat': raise RuntimeError(types)
if __name__=='__main__':
 for typ in ['tttxy','ttttx','tttty','ttttt']:mk(typ)
 print('PASS')
