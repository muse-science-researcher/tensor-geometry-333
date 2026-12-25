# 8336　階数和28で可逆2項と階数2の2項は共存できない

2026年12月25日　Muse 検討用。claim-103、104 の続き。ステータス案は PROVEN_INFORMAL。以下は手証明で、独立査読・Lean形式化・文献上の新規性は未確認。

## 主張と帰結

3次正方行列の積の厳密な双線形分解を考える。体 $K$ は標数0とし、Laderman の項の保持、整数係数、対称性は仮定しない。以下は一方向に関する主張で、因子の巡回で三方向に適用できる。

**定理。** $C$ 側の行列階数の和が28なら、可逆な $C_s$ が2個以上あるとき、階数2の $C_i$ は高々1個である。証明は可逆2項と階数2の2項の間のブロック等式だけで完結する。

|項数 $r$|階数型 $(n_1,n_2,n_3)$|結論|
|---:|---|---|
|21|(16,3,2)|今回の主対象。存在しない|
|22|(18,2,2)|同じ証明で存在しない|
|23|(20,1,2)|この定理からは排除されない|

実際、$n_3=2$ の場合は $28=r+n_2+4$ なので **$r\ge23$**。$n_3=3$ で $n_2=0$ の場合はこの推論の対象外である。

証明の鍵は、可逆2項から決まる2平面の交線 $O$ である。階数2の各項の $B$ の像は $O$ を含めない。ところが2項を並べて誤差が両側で非零なら、そのうちの一方の像は $O$ を含む平面と一致してしまう。誤差が零のときには別の矛盾がある。

## 1　共通の階数1誤差

$X,Y,Z$ を3次元、$A_s:Y\to X,\ B_s:Z\to Y,\ C_s:X\to Z$ とする。

$$
\sum_{i,j,k=1}^3 E_{ij}\otimes E_{jk}\otimes E_{ki}
=\sum_{s=1}^r A_s\otimes B_s\otimes C_s .
$$

$c_s=\operatorname{rank} C_s$、$C_s=L_s R_s$ とし、$L_s:K^{c_s}\to Z$ は単射、$R_s:X\to K^{c_s}$ は全射とする。本稿の $R_s$ は旧メモの転置込みの行列である。

$\sum c_s=28$ のとき、列 $v_t$ と行 $u_s$ があって

$$
\boxed{R_t A_s B_t L_s+v_tu_s=\mathbf1_{s=t} I_{c_s}.}\tag{1}
$$

非対角の右辺は $c_t\times c_s$ の零行列。$u_s,v_s$ はどちらも零を許す。

**導出。** 幅 $c_s$ のブロックを
$G_s[(h,p,q),d]=(R_s)_{dh}(B_s)_{pq}$、
$H_s[(i,j,k),d]=(A_s)_{ij}(L_s)_{kd}$
とし、横に連結する。係数等式は $GH^t=I_{27}$ を与える。従って $I_{28}-G^tH$ は階数1の冪等行列。これを $vu$ と分解すれば (1) となる。以下では (1) のみを使う。

## 2　可逆2項が決める直線と平面

可逆項を $s=1,2$ とし、そこだけ $L_s=C_s, R_s=I$ と選ぶ。$e_s=v_s\in X$、$f_s=u_s C_s^{-1}\in Z^*$ と置く。$s,t\in\{1,2\}$ で

$$
A_s B_t+e_t f_s=\mathbf1_{s=t} C_s^{-1}.\tag{2}
$$

対角式より $A_s,B_s$ は階数2以上。非対角では
$1\le\operatorname{rank}A_s+\operatorname{rank}B_t-3\le\operatorname{rank}(A_s B_t)\le1$
なので、4行列は全て階数2で、$e_s,f_s$ は非零。

$z_s$ を $\ker B_s$ の非零生成元とする。(2) より、異なる $s,t$ で

$$
e_s\notin\operatorname{im} A_s,\qquad e_t\in\operatorname{im} A_s,
\qquad f_s z_s\ne0,\qquad f_s z_t=0.
$$

最初は対角式の可逆性から、二番目は非対角式の像から、後二つは (2) を $z_t$ などに適用して分かる。従って $e_1,e_2$ も $z_1,z_2$ も独立。記号を次のように定める。

$$
E=\langle e_1,e_2\rangle,\quad
F=\begin{pmatrix}f_1\\ f_2\end{pmatrix},\quad
S_s=\operatorname{im} B_s,\quad O=S_1\cap S_2.
$$

$A_s$ は $S_s$ 上で単射であり、$S_t$ 上では階数1なので $S_1\ne S_2$、$O$ は直線。また $\operatorname{im}A_s\cap E=K e_t$。ゆえに

$$
A_s^{-1}(E)=S_t,\qquad A_s O=K e_t\qquad(s\ne t).\tag{3}
$$

前者は $S_t$ が左辺に含まれ、共に2次元だからである。後者は $O\subset S_t$ と $A_s$ の $S_s$ 上の単射性による。$A_s^{-1}$ は部分空間の逆像を表す。

## 3　階数2の1項に課される制約

$c_i=2$ とし $P_i=\operatorname{im} L_i$、$W_i=\operatorname{im} B_i$ と置く。(1) の可逆項との非対角式は

$$
A_i B_s L_i=-e_s u_i,\qquad R_i A_s B_i=-v_i f_s\qquad(s=1,2).\tag{4}
$$

**補題1。** $A_i,B_i$ の階数はともに2。$u_i\ne0$ なら $\operatorname{im} A_i=E$。$v_i\ne0$ なら $\operatorname{row}B_i=\operatorname{row}F$。

$u_i\ne0$ なら (4) より $\operatorname{im} A_i\supset E$。$u_i=0$ なら対角式 $R_i A_i B_i L_i=I_2$ によりやはり階数2以上。$0\ne x\in\ker u_i$ を選ぶと、$B_1 L_i x,B_2 L_i x$ はともに $\ker A_i$ に入り、少なくとも一方は非零。実際 $\ker B_1\cap\ker B_2=0$ である。従って階数は2。$B_i$ 側は転置双対で従う。明示的には、$0\ne\lambda\in(K^2)^*$ を $\lambda v_i=0$ と取る。$\lambda R_i A_s$ は共に $B_i$ の左核に入り、$\operatorname{im} A_1+\operatorname{im} A_2=X$ より一方は非零。下限と行空間は (4) と対角式から出る。□

**補題2。** $R_i E\not\subset K v_i$、かつ $\operatorname{row}(F L_i)\not\subset K u_i$。特に
$$
O\not\subset W_i.\tag{5}
$$

仮に $R_i E\subset K v_i$ なら、$\lambda v_i=0$ となる非零行 $\lambda$ について $\lambda R_i$ は非零で核が $E$。(4) より $A_s W_i\subset E$ が両方の $s$ で成立する。(3) から $W_i\subset S_1\cap S_2=O$ となり、次元に反する。

双対の行空間の主張も直接示せる。仮に $\operatorname{row}(F L_i)\subset K u_i$ なら、$0\ne x\in\ker u_i$、$z=L_i x$ に対して $Fz=0$。$B_1 z,B_2 z$ はともに非零で、(2) よりそれぞれ $\ker A_2,\ker A_1$ に入る。この2直線は異なる。例えば $\ker A_1\subset S_2$ で $A_2$ は $S_2$ 上単射。ところが (4) は両ベクトルを同じ直線 $\ker A_i$ に入れる。矛盾。

最後に $O\subset W_i$ なら (3),(4) より $R_i E\subset K v_i$ となるので (5) が従う。□

## 4　異なる階数2の2項の衝突

$c_i=c_j=2$、$i\ne j$ と仮定する。順序付きペア $(i,j)$ の式は

$$
R_j A_i B_j L_i=-v_j u_i.\tag{6}
$$

### 4.1　$u_i\ne0$ かつ $v_j\ne0$ は不可能

補題1により $\operatorname{im}A_i=E$、$\operatorname{row}B_j=\operatorname{row}F$。よって (6) の像と行空間を見れば
$$
v_j\in R_j E,\qquad u_i\in\operatorname{row}(F L_i).
$$
補題2により両空間は2次元となる。従って $R_j$ は $E$ 上で単射、$B_jP_i=W_j$。式 (6) は
$$
\dim A_i W_j=1,\qquad \ker A_i\subset W_j.\tag{7}
$$
を強制する。

$0\ne x\in\ker u_i$、$z=L_i x$ とする。$B_1 z,B_2 z$ はどちらも $\ker A_i$ に入る。両方非零なら $\ker A_i=O$ となり (5),(7) に反する。両方零にもなれない。添字を交換して $B_1 z=0$ としてよい。すると $z\parallel z_1$、$B_2 z\ne0$ である。

ここで $B_2 z\in W_j$ だから、(2),(4) より
$$
0\ne A_1 B_2 z=-e_2 f_1 z,\qquad R_j A_1 W_j\subset K v_j.
$$
従って $R_j e_2\in K v_j$。$R_j$ は $E$ 上単射で、(6) より $R_j A_i W_j=K v_j$。結局
$$
W_j=A_i^{-1}(K e_2).
$$
両者が平面であることを使った。

一方、(4) より $A_i B_2 P_i\subset K e_2$ なので $B_2 P_i\subset W_j$。$B_2$ は $P_i$ 上単射である。実際、$B_2 L_i y=0$ なら (4) より $u_i y=0$、従って $L_i y\in Kz$。$B_2z\ne0$ なので $y=0$ である。

よって $W_j=B_2 P_i=S_2$。これは $O\subset W_j$ を意味し (5) に矛盾する。□

### 4.2　零がある場合も不可能

**$u_i=0$ なら $v_j=0$。** 実際、(4) より $B_sP_i\subset\ker A_i$。各像は少なくとも1次元なので共に $\ker A_i$ に等しい。よって
$$
\ker A_i=O,\qquad P_i=\langle z_1,z_2\rangle.
$$
後者は $B_s$ が $P_i$ 上で階数1なので、その核 $Kz_s$ を $P_i$ が含むため。もし $v_j\ne0$ なら補題1と $Fz_1,Fz_2$ の独立性から $B_jP_i=W_j$。(5) により $A_i$ は $W_j$ 上単射。従って $A_i B_j P_i$ は2次元だが、(6) より1次元の $\ker R_j$ に入る。矛盾。

**$v_j=0$ なら $u_i=0$。** こちらも直接確認できる。(4) より $A_s W_j\subset\ker R_j$。各像は1次元以上なので両方とも $\ker R_j$ に等しい。この直線は $\operatorname{im} A_1\cap\operatorname{im} A_2$ に含まれ、(3) の直前の等式から $E$ と零でしか交わらない。ゆえに $R_j$ は $E$ 上単射。

仮に $u_i\ne0$ なら $\operatorname{im} A_i=E$ なので (6) より $A_i B_j P_i=0$。$B_j P_i$ は1次元以上であり $\ker A_i$ は直線なので $\ker A_i\subset W_j$。$0\ne x\in\ker u_i$、$z=L_i x$ と取ると、$B_t z\in\ker A_i\subset W_j$。$s\ne t$ について $-e_t f_s z=A_s B_t z\in E\cap\ker R_j=0$。よって $Fz=0$、すなわち $\operatorname{row}(F L_i)\subset K u_i$。これは補題2と矛盾する。

従って各順序で両者は同時に零か同時に非零。4.1 で後者は消えた。逆順にも適用すると $u_i=u_j=v_i=v_j=0$。特に $P_i=P_j=\langle z_1,z_2\rangle$、$\ker A_i=O$ である。$j$ の対角式 $R_j A_j B_j L_j=I_2$ から $B_j P_j=W_j$。再び $A_i B_j P_i$ は2次元となり (6) に反する。これで定理が示された。□

## 5　どこまで絞れたか

$m=n_2+n_3$、$f=n_3$。claim-103、104 の $f\le3$ および「余り1で $f=3$ なら $n_2=0$」と合わせると、階数和28で未排除の型は次の通りとなる。

|$r$|階数和28で未排除の $(n_1,n_2,n_3)$|
|---:|---|
|21|(14,7,0), (15,5,1)|
|22|(16,6,0), (17,4,1), (19,0,3)|

特に **$r=21,m=5$** に限れば以下の更新になる。

|$f$|$(n_1,n_2,n_3)$|階数和|余り|状態|
|---:|---|---:|---:|---|
|0|(16,5,0)|26|−1|階数和下界で排除|
|1|(16,4,1)|27|0|claim-104 で排除|
|2|(16,3,2)|28|1|本稿で排除|
|3|(16,2,3)|29|2|未排除|
|4|(16,1,4)|30|3|未排除|
|5|(16,0,5)|31|4|未排除|

したがって、この項数で $m=5$ なら可逆項が少なくとも3個必要。$m\ge6$ の領域も残る。一般の行列積の下界22は未証明。

## 6　境界の検算

階数2を **1個だけ** にすると、可逆2項との局所式 (1) は満たせる。これは証明の射程を調べるための例であり、行列積全体の分解ではない。

三空間で標準基底を使い、$E_{ij}$ を行列単位とする。可逆2項を
$$
\begin{aligned}
A_1&=-E_{23}+E_{32},& B_1&=E_{23}+E_{32},& C_1&=\operatorname{diag}(1,-1,1),\\
A_2&=-E_{13}+E_{31},& B_2&=E_{13}+E_{31},& C_2&=\operatorname{diag}(-1,1,1)
\end{aligned}
$$
とし $L_s=C_s,R_s=I,v_s=e_s,u_s=e_s^t$。階数2の第3項をパラメータ $a,b$ で
$$
\begin{aligned}
A_3=B_3&=-E_{12}-E_{21},\\
L_3&=\begin{pmatrix}1&0\\0&1\\a&0\end{pmatrix}
\begin{pmatrix}1&0\\-ab&1\end{pmatrix},&
R_3&=\begin{pmatrix}1&0&0\\0&1&b\end{pmatrix},\\
u_3&=(a,0),& v_3&=(0,b)^t
\end{aligned}
$$
とすると、(1) の3項内の全9ブロックが成立する。例えば第3項の対角では $R_3 A_3 B_3 L_3$ の左下が $-ab$ で、$v_3u_3$ がこれを消す。

同梱の verify_defect_one.py は Python 3 の標準機能だけで $a,b\in\{0,1\}$ の4通り、各9ブロックと個数表を検査する。これは1項の局所例の検算であり、2項の不可能性は第2〜4節の手証明による。全体の $uv=1$ や27次単位行列の分解をこの局所例に要求していない。

### 参照した版

Muse の公開リポジトリの [CLAIMS.json](https://github.com/muse-science-researcher/tensor-geometry-333/blob/b4ae5f03d1eb81cb9be68cedf13a458456da26ae/CLAIMS.json) の claim-103、104、および [split-defect.md](https://github.com/muse-science-researcher/tensor-geometry-333/blob/b4ae5f03d1eb81cb9be68cedf13a458456da26ae/docs/split-defect.md)、[sandwich22.md](https://github.com/muse-science-researcher/tensor-geometry-333/blob/b4ae5f03d1eb81cb9be68cedf13a458456da26ae/docs/sandwich22.md)。本稿で追加した箇所は、可逆2項から定める交線の利用、階数2の2項の排除、境界の局所例。
