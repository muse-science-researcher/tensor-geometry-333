# 8336　余り3の正規形IIIを交線で排除する

2026年12月25日　Muse 検討用。標数0、保持・整性・対称性の仮定なし。新規性は主張しない。先行2稿の手証明部分を前提とする証明案であり、独立査読は未実施。

## 結論

**定理。** $C$ 側の階数和が30で可逆な $C$ が4項あるとき、別の1項の三方向の階数が $(3,3,2)$ になることはない。実際、この5項に限ったブロック等式がすでに矛盾する。

先行稿 `8336_defect_three.md` 第4、5節の例外点補題と `8336_112.md` 第7節の階数の絞り込みを使う。本稿の排除は**手証明**で、正規形Iの SMT 判定は使わない。第5節に可逆3項なら追加できる境界例を与える。

$r=21,m=5,f=4$、型 $(16,1,4)$ について、先行稿の正規形Iの計算機援用の排除を合わせると、残るのは正規形IIの $(3,1,2)$ とその転置 $(1,3,2)$。この定理だけで型全体の排除や一般下界22までは出ない。

## 1　局所式と先行結果

$X,Y,Z,H$ を3次元空間とし、添字を $s,t\in\{1,2,3,4\}$ とする。欠陥空間が $H$ である。写像は
$$
 A_s:Y\longrightarrow X,\quad B_t:Z\longrightarrow Y,\quad
 U_s:Z\longrightarrow H,\quad V_t:H\longrightarrow X.
$$
claim-103 の符号を前2稿と同じに取り、可逆な4項について
$$
 A_s B_t - V_t U_s=\mathbf 1_{s=t}D_s,\qquad D_s=C_s^{-1}\in GL_3.\tag{1}
$$
追加項では $A_*,B_*$ が可逆で、$C_*=LR$ は階数2。使う条件は
$$
 A_*B_t L=V_t Q,\qquad R A_s B_*=V U_s,\qquad
 R A_* B_* L-VQ\in GL_2.\tag{2}
$$
ここで $L,Q$ は単射、$R,V$ は全射である。$Q,V$ の階数は先行稿の階数二択から従う。$A_*$ によって $Y$ を $X$ と同一視し、$L,Q$ を同じ座標埋め込み $J=[e_1\ e_2]$ に選べば正規形IIIになる。証明中は各空間を区別する。

**先行結果の使用範囲。** 代数閉包に移る。以下を左右それぞれの例外点で用いる。

1. `8336_defect_three.md` の補題1〜3から、$0\ne z\in\operatorname{im}L$ で $[B_tz]_t$ の階数が2になる点が存在する。その核は台が交わらない2本の係数列を基底に持ち、各係数列による $B,V$ の線形結合の階数は順に2と1である。二つの階数1写像の像は相異なる。転置双対ではある非零な $\phi\in X^*$ に関して $[\phi A_s]_s$ の行の張る次元が2となり、$A,U$ に同じ形の結論を得る。
2. `8336_112.md` 第7.1、7.2節から、$A_s,B_t,U_s,V_t$ の16本はすべて階数2で、両側の台はそれぞれ2個ずつの組に分かれる。ここは前稿の手証明だけで従う。

以下はこの2点と (1) だけから導く。したがって、先行補題と本稿を別々に検査できる。

## 2　二つの組分けと基本的な包含

$B,V$ 側の台を $S_1,S_2$、$A,U$ 側の台を $T_1,T_2$ とする。各台の係数を吸収するため、各 $(B_t,V_t)$ と各 $(A_s,U_s)$ を独立に非零倍する。このとき $D_s$ は二つの倍率の積だけ変わり、可逆性を保つ。従って台ごとの結合は単なる和でよい。
$$
 B'_d=\sum_{t\in S_d} B_t,\quad V'_d=\sum_{t\in S_d} V_t,
 \qquad
 A'_r=\sum_{s\in T_r} A_s,\quad U'_r=\sum_{s\in T_r} U_s.
$$
$B'_d z=0$、$\phi A'_r=0$。$S_d$ の2個の $B_tz$ は互いに符号が反対で、一方を $y_d$ とする。$y_1,y_2$ は独立。同様に、$T_r$ の2個の $\phi A_s$ の一方を $a_r$ とする。$a_1,a_2$ も独立。

|記号|元の4項|台ごとの和|
|---|---|---|
|$Y$ の核|$K_s=\ker A_s$ は直線|$K'_r=\ker A'_r$ は直線|
|$Y$ の像|$G_t=\operatorname{im}B_t$ は平面|$G'_d=\operatorname{im}B'_d$ は平面|
|$X$ の像|$H_s=\operatorname{im}A_s$ は平面|$\operatorname{im}A'_r=\ker\phi$ は平面|
|$X$ の像|$F_t=\operatorname{im}V_t$ は平面|$F'_d=\operatorname{im}V'_d$ は直線|

$\bar d=3-d$、$\bar r=3-r$ とする。まず $H_s\ne F_s$。一致すれば $D_s$ の像がその平面に入ってしまう。(1) の和から
$$
\begin{aligned}
 A_s B'_d-V'_d U_s &=\mathbf 1_{s\in S_d}D_s,\\
 A'_r B_t-V_t U'_r &=\mathbf 1_{t\in T_r}D_t,\\
 A'_r B'_d-V'_d U'_r &=\sum_{i\in T_r\cap S_d}D_i .
\end{aligned}\tag{3}
$$
$B'_d,A'_r$ は階数2、$V'_d,U'_r$ は階数1。3次元で階数2の写像二つの積は階数1以上である。よって
$$
\begin{aligned}
 s\in S_d :\quad&
 K_s\not\subseteq G'_d,\quad K_s\subset G'_{\bar d},\quad
 F'_d\not\subseteq H_s,\quad A_sG'_{\bar d}=F'_{\bar d},\\
 t\in T_r :\quad&
 K'_r\not\subseteq G_t,\quad K'_{\bar r}\subset G_t.
\end{aligned}\tag{4}
$$
実際、右辺が可逆なら第1の積は階数2で、もう一方の積の像はその平面の外にある。右辺が零なら二つの積はともに階数1である。また $\phi V_t\ne0$。これは $t\in T_r$ で (3) の第2式に左から $\phi$ を掛ければ分かる。

次に $G'_1\ne G'_2$ は (4) から従う。$O=G'_1\cap G'_2$ とすれば $A_s O=F'_{\bar d}$（$s\in S_d$）。双対側でも $K'_1\ne K'_2$ であり、全ての $t$ について
$$
 G_t\ne K'_1+K'_2.\tag{5}
$$
実際、$G_t$ は一方の $K'_r$ を含まない。この簡単な形が一致型で効く。

二つの組分けは、番号を忘れると一致するか、全ての交わりが1要素になるかの二通りである。

## 3　交差型の排除

各番号を $T_r\cap S_d$ の唯一の元 $(r,d)$ と書く。以下では $T_r$ を行、$S_d$ を列と呼ぶ。(3) 第3式の右辺は常に可逆なので
$$
 K'_r\not\subseteq G'_d\qquad(r,d=1,2).\tag{6}
$$

**同じ列の像平面は異なる。** $i,j\in S_d$, $i\ne j$ とする。もし $G_i=G_j$ なら、そこに $G'_d$ が入るので3平面は一致する。しかし $G_i$ は (4) により一方の $K'_r$ を含み、(6) に反する。従って
$$
 G_i+G_j=Y,\qquad G_i\cap G_j=K y_d.\tag{7}
$$
ここで $K$ は基礎体。

**各列で $F_i=F_j$ が必要。** まず $F_i\ne F_j$ の場合を考える。$V_i+V_j$ は階数1なので、その核平面上で $V_i=-V_j$。その平面上での階数が2なら像が一致するから、階数は1で $\ker V_i=\ker V_j$。すると反対の列の任意の $s$ で
$$
 \operatorname{rank} A_sB_i
 =\operatorname{rank} V_i U_s
 =\operatorname{rank} V_j U_s
 =\operatorname{rank} A_sB_j.
$$
両方2なら $F_i=H_s=F_j$。ゆえに両方1で、(7) より $K_s=K y_d$ となる。

両列とも像が異なる場合、各行には $K_s=K y_1$ の番号と $K_s=K y_2$ の番号が一つずつある。よってその行の $a_r$ は $y_1,y_2$ の両方を消す。$a_1,a_2$ が独立なことに反する。

片方の列だけ像が異なる場合、その列を $S_d$ とする。反対の列の2番号 $s,t$ で $K_s=K_t=K y_d$、$F_s=F_t$。$A_sG_t\subset H_s\cap F_t=H_s\cap F_s$ は階数1なので $K_s\subset G_t$。逆も同じ。これで $G_s\cap G_t$ が $y_d$ を含み、(7) と矛盾する。

**最後の矛盾。** 両列で像はそれぞれ一致する。反対の列の $s$ に対し、$H_s=A_s(G_i+G_j)\subset F_i=F_j$ より $H_s=F_i=F_j$。行方向の条件を得るため、ここで双対を使う。

転置双対 $(A,B,V,U)\mapsto (B^t,A^t,U^t,V^t)$ では行列の役割と二つの組分けが入れ替わる。直前の「各列で像が一致する」という結論を双対に適用すると、**同じ行では $\operatorname{row} U_i=\operatorname{row} U_j$** となる。このため、異なる $i,j$ で
$$
 \operatorname{rank} A_i B_j=1
 \quad\text{（同じ行、または同じ列）}.\tag{8}
$$
同じ列なら像が $H_i\cap F_i$ に入り、同じ行なら行空間が $\operatorname{row} B_j\cap\operatorname{row} U_j$ に入るからである。後者の二平面が異なるのは $D_j$ の可逆性による。

(8) から $G_{11}$ と $G_{22}$ はともに $K_{12},K_{21}$ を含む。二直線は (4) により相異なるから $G_{11}=G_{22}$。同じく $G_{12}=G_{21}$。各平面は一方の番号から $y_1$ を、他方から $y_2$ を含むので、全てが $\langle y_1,y_2\rangle$ に等しくなる。(7) に反する。□

## 4　一致型の排除

$S_d=T_d$ と番号をそろえる。$i,j\in S_d$、$i\ne j$ とし $B_i z=y_d$、$B_jz=-y_d$ と取る。

**まず、双対側の核を決める。** (3) から
$$
 A'_d B'_{\bar d}=V'_{\bar d}U'_d\ne0 .
$$
左辺が階数2の写像二つの積なので非零である。$B'_{\bar d}z=0$ で、$U'_d$ は階数1だから $U'_d z=0$。すると $t\in S_{\bar d}$ に対し $A'_d B_t z=V_t U'_d z=0$。これで
$$
 K'_d=K y_{\bar d},\qquad U_i z=-U_j z.\tag{9}
$$
さらに $V_i U_i z=-V_i U_j z=-A_j y_d$ なので、(3) 第1式と合わせて
$$
 A'_d y_d=D_i z=-V'_d U_i z\ne0,\qquad A'_d(K y_d)=F'_d.\tag{10}
$$
このため $H_i\ne H_j$。もし一致すれば $A'_d y_d$ もその平面に入り、(4) に反する。

**同じ組の積は階数1になる。** $Y_0=\langle y_1,y_2\rangle$ と置く。(5),(9) から $G_t\ne Y_0$ が全ての $t$ で成り立つ。特に $G_i$ は $y_d$ を含むが $y_{\bar d}$ を含まない。

$A'_{\bar d}$ の核は $K y_d$。従ってその核を含む相異なる2平面 $G_i,Y_0$ は相異なる直線に写る。(10) から後者の像は $F'_{\bar d}$。一方、前者の像は
$$
 A'_{\bar d}G_i=\operatorname{im}(V_i U'_{\bar d})
 =F_i\cap\ker\phi .
$$
最後の等号は、左辺が直線で $\phi A'_{\bar d}=0$、かつ $\phi V_i\ne0$ による。$F'_{\bar d}$ は (10) により $\ker\phi$ 内の直線なので、$F'_{\bar d}\not\subseteq F_i$。しかし $F'_{\bar d}\subset H_j$ である。従って $H_j\ne F_i$、$A_jG_i$ は階数1になる。番号を逆にしてもよいから
$$
 K_j\subset G_i,\qquad K_i\subset G_j.\tag{11}
$$
これで $G_i\ne G_j$。一致すれば両者は $G'_d$ に等しく、(4) と (11) が矛盾する。ゆえに $G_i\cap G_j=Ky_d$。

**最後の矛盾。** $F_i=F_j$ なら、反対の組の全ての $s$ について $H_s=A_s(G_i+G_j)=F_i$。これは (10) の直後で示した「同じ組の $H$ は異なる」に反する。よって $F_i\ne F_j$。第3節と同様に $V_i+V_j$ が階数1なので $\ker V_i=\ker V_j$。反対の組の $s$ に対して $A_sB_i,A_sB_j$ の階数は等しく、両方2にはなれない。従って $K_s=G_i\cap G_j=Ky_d$。

反対の組のもう一方を $t$ とすると、(11) から $y_d\in G_t$。同時に $y_{\bar d}\in G_t$ だから $G_t=Y_0$。これは (5),(9) に反する。□

これで交差型と一致型の両方が消え、定理が従う。両側に例外点が複数あっても、任意の一つずつを選べば十分である。

## 5　境界例。可逆3項なら $(3,3,2)$ を追加できる

$K=\mathbb Q(q)$、$q^2+q+1=0$ とする。$P$ は $e_1\mapsto e_2\mapsto e_3\mapsto e_1$ の巡回置換行列、$D=\operatorname{diag}(1,q,q^2)$。$DP=qPD$ と $T=PD^{-1}$ を使う。

|番号|$A_i$|$B_i$|$V_i$|$U_i$|
|---|---|---|---|---|
|1|$T$|$I$|$I$|$D^{-1}P$|
|2|$D$|$P$|$P$|$D$|
|3|$P$|$D$|$D$|$P$|
|4|$I$|$T$|$qT$|$I$|

まず4行全部を使うと (1) の非対角は零、対角は順に
$$
 (1-q^{-1})T,\quad (q-1)PD,\quad (1-q)PD,\quad (1-q)T
$$
で全て可逆である。次に第4行だけを幅2に制限する。先頭3行を保ち、$J=[e_1\ e_2]$ として
$$
 A_*=I,\quad B_*=T,\quad L=Q=J,\quad R=J^tT^{-1},\quad V=qRT.
$$
このとき (2) の両向きの非対角式は第4行との非対角式から従い、対角は
$$
 R A_* B_* L-VQ=(1-q)I_2.
$$
よって $C_i=D_i^{-1}$、$C_*=(1-q)^{-1}LR$ として局所式が成立する。必要なら $L,Q$ をともに $(1-q)^{-1}$ 倍して対角を単位行列に戻せる。欠陥の行・列因子にはともに可逆ブロックがあり、局所欠陥の階数も3である。

この例は、標数0一般で可逆な $C$ の個数を4から3に弱めると、選んだブロックだけからの排除が成立しないことを示す。21項分解全体を与えるものではない。また有理数体そのものの上での境界例とは主張しない。

## 6　再検算

`python verify_8336_332.py` を実行する。外部パッケージは不要。原始三乗根を含む各成分を整数対 $(a,b)$ で表し、$a+bq$ と解釈する。境界例の4項版と3項に追加する版、および交差型の有限な組分けと最後の包含関係の添字を検査する。実行結果は3検査とも PASS。一般の線形代数の推論、前稿の例外点の存在証明は形式検証の対象にしていない。

## 付録　検算コード全文

```python
#!/usr/bin/env python3
"""Exact local check in Q[q]/(q^2+q+1) and finite checks for 8336_332.md.
Run with Python 3; no packages required. No floating point arithmetic.
"""
from itertools import combinations, product, permutations

# a+bq represented by an integer pair. Matrix entries never need division.
zero, one, q = (0,0), (1,0), (0,1)
def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])
def neg(x):
    return (-x[0],-x[1])
def times(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d, a*d+b*c-b*d)
def total(seq):
    r=zero
    for t in seq: r=plus(r,t)
    return r
def identity(n):
    return [[one if i==j else zero for j in range(n)] for i in range(n)]
def scale(x,A):
    return [[times(x,t) for t in row] for row in A]
def mul(A,*more):
    for B in more:
        assert len(A[0])==len(B)
        A=[[total(times(x,y) for x,y in zip(r,c)) for c in zip(*B)] for r in A]
    return A
def sub(A,B):
    assert (len(A),len(A[0]))==(len(B),len(B[0]))
    return [[plus(x,neg(y)) for x,y in zip(r,s)] for r,s in zip(A,B)]
def det(A):
    n=len(A)
    assert n==len(A[0])
    result=zero
    for p in permutations(range(n)):
        x=one
        for i,j in enumerate(p):
            x=times(x,A[i][j])
            if sum(k>j for k in p[:i])%2: x=neg(x)
        result=plus(result,x)
    return result

def boundary():
    qi=times(q,q)
    assert times(q,qi)==one and q!=one
    I=identity(3)
    P=[I[2],I[0],I[1]]
    D=[[one,zero,zero],[zero,q,zero],[zero,zero,qi]]
    Di=mul(D,D)
    assert mul(D,P)==scale(q,mul(P,D))
    T=mul(P,Di)
    Ti=mul(D,P,P)
    assert mul(T,Ti)==I
    A=[T,D,P,I]
    U=[mul(Di,P),D,P,I]
    B=[I,P,D,T]
    V=[I,P,D,scale(q,T)]
    for M in A+B+U+V: assert det(M)!=zero
    for i,j in product(range(4),repeat=2):
        diff=sub(mul(A[i],B[j]),mul(V[j],U[i]))
        if i==j:
            assert det(diff)!=zero
        else:
            assert diff==scale(zero,I)
    print('PASS: 4 full blocks, 12 off-diagonal zeros, 4 invertible differences')
    J=[row[:2] for row in I]
    R=mul(I[:2],Ti)
    Vs=scale(q,mul(R,T))
    for i in range(3):
        assert mul(I,B[i],J)==mul(V[i],J)
        assert mul(R,A[i],T)==mul(Vs,U[i])
    delta=sub(mul(R,I,T,J),mul(Vs,J))
    assert delta==scale(plus(one,neg(q)),identity(2)) and det(delta)!=zero
    print('PASS: exact local boundary with 3 full blocks and (3,3,2)')

def matchings():
    # Set checks only. The linear algebra behind each implication is in the text.
    S={frozenset([0,1]),frozenset([2,3])}
    m=[]
    for j in [1,2,3]:
        a=frozenset([0,j])
        b=frozenset(range(4))-a
        m.append({a,b})
    assert len(m)==3 and sum(T==S for T in m)==1
    for T in m:
        if T!=S: assert all(len(a&b)==1 for a in S for b in T)
    # At least one equal-image pair, and one such pair forces the other.
    choices=[(a,b) for a,b in product([False,True],repeat=2)
             if (a or b) and (not a or b) and (not b or a)]
    assert choices==[(True,True)]
    # In the crossed case, the off-diagonal rank-one incidences forced
    # for each column are the other entries of its row and its column.
    grid=list(product(range(2),repeat=2))
    forced={t:{s for s in grid if s!=t and (s[0]==t[0] or s[1]==t[1])}
            for t in grid}
    for r,d in grid:
        pair=forced[r,d]
        assert pair==forced[1-r,1-d] and len(pair)==2
        assert {s[1] for s in pair}=={0,1}
    print('PASS: 3 matchings, crossed image alternatives and kernel incidences')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    boundary()
    matchings()
```
