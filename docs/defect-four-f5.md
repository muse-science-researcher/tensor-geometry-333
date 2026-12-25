# 8336　余り4・可逆5項を二通りの行列化で排除する

2026年12月26日　Muse 検討用。標数0、厳密な双線形分解。保持・整性・対称性の仮定なし。新規性は主張しない。独立査読と形式検証は未実施。

## 結論

**定理。** $3\times3$ 行列積の分解から、ある一方向で行列が可逆な5項を選ぶ。すると、その方向での**残り全項の行列階数の和は17以上**である。同じことを階数和で書けば、可逆5項を含む方向では階数和が32以上、すなわち余りが5以上である。従って $r=21,m=5,f=5$、型 $(16,0,5)$ は存在しない。可逆4項と階数2の1項を選んでも同じ下界が成立する。よって $(16,1,4)$ も同時に排除できる。

ここで $r$ は非零単純項数、$m$ は選んだ方向で階数2以上の個数、$f$ はそのうち階数3の個数。型の順は階数1、2、3である。$r=21,m=f=5$ なら階数和は $16+15=31$、余りは $31-27=4$ となる。

今回の二つの排除は**初等線形代数による手証明**である。claim-103 の局所欠陥公式、正規形Iの SMT 判定、例外点の存在証明、Ivanov の下界には依存しない。残りの項が全体の行列積を完成させるという条件を用いるため、可逆5項だけの局所式の非存在までは主張しない。

**先行結果と合わせた帰結。** claim-104、106、107 による $r=21$ の $m\le4$ および $m=5,f\le3$ の排除を前提にすると、21項分解があるなら三方向の全てで $m\ge6$。これだけで一般の下界22は出ない。

### 証明の要点

同じ5項を二通りに行列化する。行列積全体の階数は、一方で27、もう一方で3となる。前者では16項を引いても階数は11以上。後者では、残り16項が $A,B$ 各側の不足次元も埋めるため、5項に許される階数が下がる。

可逆5項の場合、$a,b$ を5本の $A,B$ がそれぞれ張る次元とすると、次の表だけで矛盾が読める。$u,v$ は二通りの行列化での5項の階数である。

|$(a,b)$|5項だけから分かること|全体からの必要条件|
|---|---|---|
|少なくとも一方が3以下|$u\le9$|$u\ge11$|
|$(5,5)$|$v=15$|$v\le11$|
|$(4,5),(5,4)$|$v=12$|$v\le10$|
|$(4,4)$|$u=v$|$u\ge11$, $v\le9$|

最後の行が鍵になる。左右の一次関係をそれぞれ $\alpha,\beta$ とすれば、両方の階数が
$$
 9+\operatorname{rank}\left(\sum_{s=1}^5\alpha_s\beta_s C_s^{-1}\right)
$$
に等しい。一次関係にゼロ成分があっても成立する。

## 1　二通りの行列化

基礎体を $K$ とする。行列積の係数テンソルを
$$
 M=\sum_{i,j,k=1}^3 E_{ij}\otimes E_{jk}\otimes E_{ki}
   =\sum_{s=1}^r A_s\otimes B_s\otimes C_s
$$
とする。行列は行優先でベクトル化し、$a_s=\operatorname{vec}(A_s)$、$b_s=\operatorname{vec}(B_s)$ と書く。本稿の小文字 $a_s,b_s$ は9成分の列である。選んだ項の集合を $S$ とし、
$$
 F_S=\sum_{s\in S}(a_s b_s^t)\otimes C_s,\qquad
 G_S=\sum_{s\in S}(a_s b_s^t)\otimes C_s^t.
$$
この二つは $27\times27$ 行列であり、同じ係数 $A_{ij}B_{pq}C_{kh}$ を次の位置に置く。

|行列化|行|列|行列積全体での階数|
|---|---|---|---:|
|$F$|$(i,j,k)$|$(p,q,h)$|27|
|$G$|$(i,j,h)$|$(p,q,k)$|3|

全体を添字なしの $F,G$ と書く。$M$ の成分は $\delta_{jp}\delta_{qk}\delta_{hi}$。従って $F$ は置換行列である。$G$ は
$$
 G=\sum_{j=1}^3
 \left(\sum_i e_{ij}\otimes e_i\right)
 \left(\sum_k e_{jk}\otimes e_k\right)^t ,
 \qquad e_{ij}=\operatorname{vec}(E_{ij})
$$
となり、両側とも3本は独立である。一方、単純項1本の寄与の階数はどちらも $\operatorname{rank} C_s$。

## 2　残りの項から来る上下界

$S$ はこの節では任意とする。次の記号を置く。
$$
 \mathcal A=\langle a_s:s\in S\rangle,\quad
 \mathcal B=\langle b_s:s\in S\rangle,\quad
 a=\dim\mathcal A,\quad b=\dim\mathcal B,
$$
$$
 \tau=\sum_{s\notin S}\operatorname{rank}C_s,\qquad
 u=\operatorname{rank}F_S,\qquad v=\operatorname{rank}G_S.
$$

**補題1。** 任意の厳密分解、任意の部分集合について
$$
 \boxed{27-\tau\le u\le3\min(a,b),\qquad v\le\tau-15+a+b.}\tag{1}
$$

**証明。** $F$ の階数が27で、$F-F_S$ の階数は高々 $\tau$。$F_S$ の列空間は $\mathcal A\otimes K^3$ に、転置の列空間は $\mathcal B\otimes K^3$ に入る。これで $u$ の上下界が出る。

$G=PQ^t$ を第1節の幅3の分解とする。残りの各 $C_s^t$ を階数分解して
$$
 G-G_S=LR^t
$$
と書く。$L,R$ はそれぞれ $\tau$ 列。具体的には $C_s^t=\sum_d x_{sd}y_{sd}^t$ に対して $L$ の列を $a_s\otimes x_{sd}$、$R$ の列を $b_s\otimes y_{sd}$ とする。従って
$$
 G_S=UV^t,\qquad U=[P\ L],\quad V=[Q\ {-R}].
$$
$U,V$ は幅 $3+\tau$。この式の $U,V$ は本稿だけの記号で、局所欠陥の因子ではない。

$\pi_A:K^9\to K^9/\mathcal A$ を商写像とし、$p=\operatorname{rank}((\pi_A\otimes I_3)L)$ と置く。同様に $q=\operatorname{rank}((\pi_B\otimes I_3)R)$ とする。次の2点が重要である。

1. $p\ge9-a$、$q\ge9-b$。実際、分解全体の $a_s$ は $K^9$ を張る。これは $F$ が可逆なことから従う。従って残りの $\pi_A(a_s)$ から独立な $9-a$ 本が取れる。各々に対応する非零列 $x_{sd}$ を1本ずつ取れば、$\pi_A(a_s)\otimes x_{sd}$ は独立である。右側も同じ。
2. $\operatorname{rank} U\ge v+p$、$\operatorname{rank} V\ge v+q$。実際、$\operatorname{im}G_S\subseteq\operatorname{im}U$ は $\pi_A\otimes I_3$ の核に含まれる $v$ 次元部分空間である。同時に $\operatorname{im}U$ の商への像は少なくとも $p$ 次元ある。転置についても同様。

積の階数不等式から
$$
 v\ge\operatorname{rank}U+\operatorname{rank}V-(3+\tau)
   \ge 2v+p+q-(3+\tau).
$$
従って、より強い形で
$$
 \boxed{v+p+q\le3+\tau.}\tag{2}
$$
$p+q\ge18-a-b$ を入れると (1) が出る。□

## 3　可逆5項の階数比較

$S=\{1,\ldots,5\}$ とする。$A=[a_1\ \cdots\ a_5]$、$B=[b_1\ \cdots\ b_5]$、$D=\operatorname{diag}(C_1,\ldots,C_5)$ と置けば
$$
 F_S=(A\otimes I_3)D(B^t\otimes I_3),\qquad
 G_S=(A\otimes I_3)D^t(B^t\otimes I_3).\tag{3}
$$

$\tau\le16$ と仮定すると (1) より $u\ge11$、$a,b\ge4$。可逆5項では $D$ は可逆である。$a=b=5$ なら $u=v=15$。一方が5、他方が4なら $u=v=12$。それぞれ (1) の $v\le 1+a+b$ に反する。

残りは $a=b=4$。$\ker A=K\alpha$、$\ker B=K\beta$ とする。$B^t\otimes I_3$ の像は $\ker(\beta^t\otimes I_3)$ であり、次元12。これを $D$ で送ってから $A\otimes I_3$ を掛けたとき、落ちる次元は
$$
 (\alpha\otimes K^3)\cap D\ker(\beta^t\otimes I_3)
$$
の次元である。$\alpha\otimes z$ がこの共通部分に入る条件は
$$
 0=(\beta^t\otimes I_3)D^{-1}(\alpha\otimes z)
   =\left(\sum_s\alpha_s\beta_s C_s^{-1}\right)z.
$$
従って
$$
 u=9+\operatorname{rank}\left(\sum_s\alpha_s\beta_s C_s^{-1}\right).
$$
$D^t$ に替えると括弧内が転置されるだけなので $v=u$。これで $11\le u=v\le9$ となり矛盾。可逆5項の主張が従う。□

## 4　可逆4項と階数2の1項も同じ方法で消える

$C_1,\ldots,C_4$ は可逆、$C_5=C$ は階数2とする。$\tau\le16$ なら再び $a,b\ge4$。$a=b=5$ では $u=v=14$。片方だけ4なら、例えば $\ker A=K\alpha$、$b=5$ として、$D$ の像と $\alpha\otimes K^3$ の交わりは $\alpha_5=0$ なら3次元、そうでなければ2次元である。$D^t$ でも次元は同じだから $u=v\ge11$。逆側だけが4の場合は行列を転置して同様。いずれも (1) に反する。

$a=b=4$ では $|u-v|\le1$ を示す。$P_0=\alpha\otimes I_3$、$Q_0=\beta^t\otimes I_3$ とし、
$$
 W(D)=\begin{pmatrix}D&P_0\\ Q_0&0\end{pmatrix}.
$$
この行列の階数は $6+u$。実際、入力 $x$ のうち $Q_0x$ による出力が3次元あり、下側の出力が零の部分で上側の像は $D\ker Q_0+\operatorname{im}P_0$ となる。ここには $\operatorname{im}P_0$ の3次元と、それで割った商の $u$ 次元がある。

最初の4ブロックを消去し、
$$
 S_0=\sum_{s=1}^4\alpha_s\beta_s C_s^{-1},\qquad
 u=6+\operatorname{rank}\begin{pmatrix}
 C&\alpha_5 I_3\\ \beta_5 I_3&-S_0
 \end{pmatrix}.\tag{4}
$$
$v$ は $C,S_0$ をそれぞれ転置して得られる。

- $\alpha_5,\beta_5$ がともに零、またはともに非零なら階数は等しい。後者では小行列全体を転置し、上下のブロックを対角相似変換して二つの係数を交換できる。
- 一方だけ非零なら、二つの小行列の階数は順序を除いて $3+\operatorname{rank}(S_0 C)$ と $3+\operatorname{rank}(C S_0)$ になる。これは非零なスカラー倍の単位ブロックを軸として消去すればよい。$C$ の階数が2なので、積の階数はともに $\operatorname{rank}S_0-1$ 以上、$\operatorname{rank}S_0$ 以下である。

従って $11\le u\le v+1\le10$ で矛盾。これで型 $(16,1,4)$ の別証を得た。□

## 5　等号のときに何が残るか

### 5.1　可逆5項を選び、残りの階数和が17の場合

$r=22$ の型 $(17,0,5)$ と、$r=21$ の型 $(15,1,5)$ が該当する。前者の余りは5、後者の余りも5である。$S$ を可逆5項に取ると (1) は $u\ge10$、$v\le2+a+b$ を与える。第3節の議論で $a=b=5$ と片方だけ5は消える。従って
$$
 a=b=4,\quad u=v=10,\quad p=q=5,\qquad
 \operatorname{rank}\left(\sum_s\alpha_s\beta_s C_s^{-1}\right)=1.\tag{5}
$$
ここで $p=q=5$ は (2) から出る。$\alpha,\beta$ の台の共通部分は少なくとも2要素。共通部分が空なら和は零で、1要素なら可逆だからである。

**商での等号条件。** 一般に $p=9-a$ なら、$\mathcal A$ を消す線形形式の空間 $\mathcal A^\perp$ は、$3\times3$ 階数1行列の基底を持つ。また、$s\notin S$ で $\operatorname{rank} C_s\ge2$ なら $a_s\in\mathcal A$。$q=9-b$ なら右側も同様である。

証明する。$\bar a_s=\pi_A(a_s)$ とする。$\bar a_s$ の基底を与える $9-a$ 個の番号を選び、対応する列 $\bar a_{s_i}\otimes x_i$ を各1本取る。等号によりこれらは商での $L$ の像の基底になる。この基底の第1因子に双対な線形形式を商から引き戻して $X_i\in\mathcal A^\perp$ とする。$X_i$ を $3\times3$ の係数行列と見て $G$ の $A$ 成分を縮約すると、$G_S$ の寄与は零で、残りの列空間は $Kx_i$ に入る。一方、第1節の $G$ の表示から、縮約した行列の列空間は $X_i$ の各列が張る空間に等しい。従って $X_i$ は階数1である。

さらに $\bar a_s\ne0$ なら、$X_i(a_s)\ne0$ となる $i$ がある。その $s$ の $C_s^t$ の全列空間は上記の $Kx_i$ に入るので、$C_s$ は階数1である。□

### 5.2　$r=21,m=6,f=5$ と $f=6$ に共通する条件

この節では $S$ に階数2以上の6項を全て入れ、$a,b,u,v,p,q$ もこの6項について取り直す。すると
$$
 \boxed{a=b=4,\qquad u=12,\quad v=8,\qquad p=q=5.}\tag{6}
$$
両側の消滅空間はそれぞれ階数1行列5本を基底に持つ。二つの行列化で階数がちょうど4落ちる必要がある。これらは必要条件であり、排除ではない。

**$f=5$。** まず可逆5項だけに第5.1節を使う。残る階数2の項の $a_s,b_s$ は両方とも既存の4次元空間に入る。よって6項でも $a=b=4$。$\tau=15$ だから (1) により $12\le u\le12$, $v\le8$。5項の $v=10$ から階数2の行列を足しても $v\ge8$ であり、(2) より $p=q=5$。

**$f=6$。** $\tau=15$ で $u\ge12$, $v\le a+b$。$a,b\ge4$ である。幅18の (3) で $D$ が可逆なので $v\ge3(a+b-6)$。従って $a+b\le9$。

$P_A,P_B$ をそれぞれ6列の係数行列 $A,B$ の核の基底を列とする行列とし、
$$
 J=(P_B^t\otimes I_3) D^{-1}(P_A\otimes I_3)
$$
と置く。第3節と同じ共通部分の計算で $u=3(a+b-6)+\operatorname{rank}J$。$v$ については $J$ の各 $3\times3$ ブロックだけを転置した行列 $J^\Gamma$ を用いる。$a+b=9$ なら $v\le9$ より $J^\Gamma=0$、従って $J=0$ となり $u\ge12$ に反する。

残る $a=b=4$ では $J$ は $2\times2$ 個のブロックを持つ正則な6次行列。$v\le8$ より $\operatorname{rank}J^\Gamma\le2$。もしこの階数が1以下なら、各ブロックの階数も1以下なので元の $J$ の階数は高々4である。よって $\operatorname{rank}J^\Gamma=2$ が必要で、(6) が従う。□

**適用上の注意。** 5項の両側が各1関係の場合は $J$ が1ブロックで $u=v$。6項で各2関係の場合、ブロックごとの転置は全体の転置と異なるため、同じ結論を使えない。

## 6　境界例と検算

### 6.1　既知の厳密分解で (1),(2) の上界が等号になる例

Laderman の23項分解を付録の係数で検査した。三方向のどれを $C$ に選んでも、階数2以上の6項を $S$ とすると型は $(17,4,2)$ で、
$$
 \tau=17,\quad a=b=6,\quad u=v=14,\quad p=q=3.
$$
従って $v+p+q=20=\tau+3$ である。一般の (2) の右辺を一律に1減らすことはできない。この例は可逆5項の残りの階数和17を達成する例ではない。

### 6.2　比較式の境界を実現する行列例

$e_1,\ldots,e_4$ を $K^9$ の先頭4標準列とする。$A$ の列を $e_1,e_2,e_3,e_4,-\sum_{i=1}^4 e_i$ とする。

- $B=A$、$C_1=\cdots=C_4=I_3$、$C_5=(S_0-4I_3)^{-1}$、$S_0$ を先頭 $h$ 個の対角成分だけ1で残り零とする。$h=0,1,2,3$ で $u=v=9+h$。よって第3節で現れる補正階数は全て実現する。
- $B$ の列を $e_1,e_2,e_3,-e_1-e_2-e_3,e_4$ にし、$C_1=C_2=C_3=I_3$、$C_4^{-1}=\operatorname{diag}(-2,-2,-3)$、$C_5=E_{12}+E_{23}$ とする。このとき $(u,v)=(11,10)$。$A,B$ を交換すると $(10,11)$。第4節の差1の評価は鋭い。

この2例は選択した5項の行列化の比較だけを対象とする。局所欠陥式を満たす例や、全体の分解にはなっていない。

### 6.3　検算の方法

Python 3 と SymPy で `python verify_8336_f5.py` を実行する。付録と同一のコードで、外部データは不要。SymPy 1.14.0 で以下を確認した。

1. $a,b$ の有限個の候補と証明中の必要不等式を組み合わせ、$\tau=16$ で候補なし、可逆5項の $\tau=17$ では $(4,4,10,10)$ だけとなる。
2. 第6.2節の例と、(4) の係数の零・非零4通りに各3例を取り、有理数で厳密に検査する。
3. 6項の比較式を、両側の関係の次元が $(2,2),(2,1),(1,2)$ の各1例で確認する。
4. Laderman の係数を使い三方向について全729成分、両行列化の階数、商での次元、(2) の等号を確認する。

証明の一般性は手証明による。特に第2節で $\operatorname{im} G_S$ が $\operatorname{im}U$ の中で商写像の核に入ること、第3節で関係式の両側の重みが $\alpha_s\beta_s$ となることが独立確認の要点である。コードは一般の証明の形式検証ではない。

## 付録　検算コード全文

```python
#!/usr/bin/env python3
"""Exact examples and finite case checks for 8336_f5.md. Python 3 + SymPy.
All small matrices are over Q. No numeric optimizer or SMT solver is used.
The general proof is in the accompanying Markdown file.
"""
from itertools import product
from random import Random
import sympy as s

def check(ok,what):
    if not ok: raise AssertionError(what)
I=s.eye(3)
def vec(A): return A.reshape(9,1)
def cols(xs): return s.Matrix.hstack(*xs)
def kron(A,B): return s.kronecker_product(A,B)
def ranks(A,B,C):
    # F_N has rows (ij,k) and columns (pq,h). F_T swaps k and h.
    L=kron(cols(A),I)
    R=kron(cols(B),I)
    D=s.diag(*C)
    return ((L*D*R.T).rank(),(L*D.T*R.T).rank())

def finite():
    # For a=b=4 we use |rank_N-rank_T| <= 5-f.
    # With just one relation, intersecting the support with the lone
    # rank-two term costs 2 instead of 3 columns, in both orientations.
    def possible(tail,f):
        out=[]
        for a,b in product(range(6),repeat=2):
            if 3*min(a,b)<27-tail: continue
            if a==b==5: pairs=[(10+f,10+f)]
            elif min(a,b)==4 and max(a,b)==5:
                pairs=[(10+f-h,10+f-h) for h in ([3] if f==5 else [2,3])]
            elif a==b==4:
                pairs=[(n,t) for n,t in product(range(13),repeat=2)
                       if abs(n-t)<=5-f]
            else: raise AssertionError('unhandled dimensions')
            for n,t in pairs:
                if n>=27-tail and t+18-a-b<=tail+3: out.append((a,b,n,t))
        return out
    for f in [4,5]: check(possible(16,f)==[],'tail <= 16')
    check(possible(17,5)==[(4,4,10,10)],'tail 17')
    print('PASS: tail <=16 excluded for f=4,5. Tail 17, f=5 forces (4,4,10,10)')

def examples():
    e=[s.eye(9)[:,i] for i in range(4)]
    A=e+[-sum(e,s.zeros(9,1))]
    B=e[:3]+[-sum(e[:3],s.zeros(9,1)),e[3]]
    for h in range(4):
        S=s.diag(*([1]*h+[0]*(3-h)))
        C=[I]*4+[(S-4*I).inv()]
        check(ranks(A,A,C)==(9+h,9+h),'inverse sum')
    C=[I]*3+[s.diag(-2,-2,-3).inv(),s.Matrix([[0,1,0],[0,0,1],[0,0,0]])]
    check(ranks(A,B,C)==(11,10),'gap one')
    check(ranks(B,A,C)==(10,11),'reverse gap')
    print('PASS: all four inverse-sum ranks, and sharp gaps +1 and -1')
    rng=Random(8336)
    def randinv():
        while True:
            x=s.Matrix(3,3,[rng.randint(-3,3) for _ in range(9)])
            if x.det(): return x
    for u,v in product([0,1],repeat=2):
        # nonzero relations even when the fifth coefficient vanishes
        alpha=s.Matrix([1,2,0,1,u])
        beta=s.Matrix([-1,0,3,1,v])
        def lift(c):
            return [e[0],e[1],e[2],-c[0]*e[0]-c[1]*e[1]-c[2]*e[2]-c[4]*e[3],e[3]]
        X,Y=lift(alpha),lift(beta)
        for _ in range(3):
            C=[randinv() for _ in range(4)]+[randinv()*s.diag(1,1,0)*randinv()]
            n,t=ranks(X,Y,C)
            S=sum((alpha[i]*beta[i]*C[i].inv() for i in range(4)),s.zeros(3))
            for Z,H,k in [(C[4],S,n),(C[4].T,S.T,t)]:
                W=Z.row_join(u*I).col_join((v*I).row_join(-H))
                check(k==6+W.rank(),'bordered rank')
            check(abs(n-t)<=1,'gap bound')
    print('PASS: 12 exact bordered-matrix examples across 4 zero patterns')

# Laderman coefficient triples, row-major and with the third factor transposed
# relative to output coefficients. Also verified below by the tensor identity.
data=[
    [[1, 1, 1, -1, -1, 0, 0, -1, -1], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0]],
    [[1, 0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 1, -1, -1, -1, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0]],
    [[-1, 0, 0, 1, 1, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0]],
    [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 1]],
    [[-1, 0, 0, 0, 0, 0, 1, 1, 0], [1, 0, -1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 1]],
    [[-1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 1, 1, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1]],
    [[1, 1, 1, 0, -1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1, 0], [-1, 0, 1, 1, -1, -1, -1, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]],
    [[0, 0, -1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0, 1, -1, 0], [0, 0, 1, 1, 0, 1, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, -1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 0, 1, 1, 1, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, -1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0]],
    [[0, 0, -1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, -1], [0, 1, 0, 0, 0, 0, 1, 1, 0]],
    [[0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0]],
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0]],
    [[0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]],
]
def six():
    # The inverse-weight formula with two relations on both sides, section 5.2.
    rng=Random(114)
    for a,b in [(4,4),(4,5),(5,4)]:
        def sample(r):
            E=s.eye(9)[:,:r]
            Z=E.row_join(E*s.Matrix(r,6-r,[rng.randint(1,4) for _ in range(r*(6-r))]))
            return Z,cols(Z.nullspace())
        A,PA=sample(a)
        B,PB=sample(b)
        C=[]
        while len(C)<6:
            c=s.Matrix(3,3,[rng.randint(-2,2) for _ in range(9)])
            if c.det(): C.append(c)
        n,t=ranks([A[:,i] for i in range(6)],[B[:,i] for i in range(6)],C)
        D=s.diag(*[c.inv() for c in C])
        Q=kron(PB.T,I)
        P=kron(PA,I)
        base=3*(a+b-6)
        check(n==base+(Q*D*P).rank() and t==base+(Q*D.T*P).rank(),'six blocks')
    print('PASS: six-block comparison with relation dimensions (2,2), (2,1), (1,2)')

def laderman():
    # Compute the two full tensor matrices directly by their indices.
    N=s.zeros(27)
    T=s.zeros(27)
    for i,j,k in product(range(3),repeat=3):
        N[9*i+3*j+k,9*j+3*k+i]=1
        T[9*i+3*j+i,9*j+3*k+k]=1
    check((N.rank(),T.rank())==(27,3),'base ranks')
    for axis in range(3):
        A,B,C=([s.Matrix(t[(axis+i)%3]) for t in data] for i in range(3))
        C=[v.reshape(3,3) for v in C]
        high=[i for i,c in enumerate(C) if c.rank()>1]
        tail=[i for i,c in enumerate(C) if c.rank()==1]
        check((len(high),len(tail))==(6,17),'Laderman type')
        for trans,target in [(False,N),(True,T)]:
            F=sum((kron(a*b.T,c.T if trans else c) for a,b,c in zip(A,B,C)),s.zeros(27))
            check(F==target,'all 729 coefficients')
        a,b,c=([v[i] for i in high] for v in [A,B,C])
        n,t=ranks(a,b,c)
        def quotient(W,dual):
            base=kron(cols([W[i] for i in high]),I)
            extra=[kron(W[i],C[i].T if dual else C[i]) for i in tail]
            return base.rank()//3,cols([base]+extra).rank()-base.rank()
        x,p=quotient(A,True)
        y,q=quotient(B,False)
        check((x,y,n,t,p,q)==(6,6,14,14,3,3),'exact equality')
        check(t+p+q==len(tail)+3,'saturation')
    print('PASS: Laderman, 729 entries in each cyclic direction, (a,b,N,T,p,q)=(6,6,14,14,3,3)')

if __name__=='__main__':
    print('SymPy',s.__version__)
    finite()
    examples()
    six()
    laderman()
```
