# 8336　正規形IIとIIIの一括排除　余り3・可逆4項には階数2を追加できない

2026年12月25日　Muse 再検討用。標数0。保持・整性・対称性の仮定なし。独立査読・形式化は未実施。新規性は主張しない。

## 主張と依存関係

**定理案。** 3×3行列積の厳密な分解で、$C$ 側の階数和が30、可逆項が4個なら、$C$ 側に階数2の項は存在しない。従って **$r=21,m=5,f=4$ の型 $(16,1,4)$ は排除される**。

証明を二つに分ける。

- 本稿の手証明は、$C_*$ の階数が2で $A_*$ または $B_*$ が可逆な場合を全て扱う。正規形II、転置II、IIIが対象である。両側可逆のIIIには別稿 `8336_332.md` に短い別証もある。
- 残る正規形Iの $(1,1,2)$ については前稿 `8336_112.md` 第1〜6節の計算機援用の排除を用いる。したがって**型全体の排除は計算機援用**となる。

ここで $r$ は非零単純項の総数、$m$ は $C$ の階数が2以上の項数、$f$ は階数3の項数とする。型は階数1、2、3の順に個数を並べたものである。

**証明の見取り図。** 4本の列が平面を張る点を一つ取ると、その間の二つの関係は交わらない番号の組を使う。これを台と呼ぶ。手証明で扱うのは台の大きさの次の4通りである。

|二つの台の大きさ|矛盾の要点|参照|
|---|---|---|
|$(1,1)$|非零であるべき行が消える|第3.2節|
|$(1,2)$|2本の像が同じ直線に入り、和が平面になれない|第3.1節|
|$(1,3)$|3本の行空間が同じ平面に入るか、同じベクトルが核に入ることと入らないことが同時に従う|第4節|
|$(2,2)$|2組の核と像の位置が両立しない|第5節|

先行稿のうち、`8336_defect_three.md` 第2〜5節の評価補題、階数二択、例外点補題と可逆側の特異性、`8336_112.md` 第2節の特異性補題を使用する。本稿で先行結果を使う箇所を第1節に集めた。以後の証明は初等線形代数による。探索用の緩和問題の判定結果は使わない。

## 1　手証明の仮定

$X,Y,Z,H$ は3次元、$H$ は欠陥空間。可逆な $C_s$ の4項を $s,t=1,\ldots,4$ とし、前稿の符号で
$$
 A_s B_t - V_t U_s=\mathbf 1_{s=t}D_s,\qquad D_s=C_s^{-1}\in GL_3.\tag{1}
$$
幅2の追加項は $C_*=LR$ で、
$$
 A_* B_t L=V_t Q,\qquad R A_s B_*=V U_s,\qquad R A_* B_* L-VQ\in GL_2.
$$
これは claim-103 のブロック等式である。先行稿の階数二択より $A_*,B_*$ の階数はそれぞれ1または3。どちらか可逆なら転置双対を許して $A_*$ を可逆とする。$A_*$ で $Y=X$ と同一視し、$L,Q$ の像を共通の平面 $P$ として座標を取る。ここから
$$
 A_s:X\to X,\quad B_t:Z\to X,\quad U_s:Z\to H,\quad V_t:H\to X,
 \qquad B_t|_P=V_t|_P=M_t.\tag{2}
$$
$P$ は $Z,H$ の中の二つの平面を同一視したものである。$P$ の外のベクトルについてはこの同一視を使わない。

先行2稿から次を使う。

1. 16本の $A_s,B_t,U_s,V_t$ はどれも階数1または2。$A_s,U_s$ には可逆側の結果を使う。$B_t,V_t$ には $B_*$ が可逆なら双対の同じ結果を、階数1なら `8336_112.md` 第2節の双対を使う。
2. 非零な行 $n$ について $nV_t$ の張る次元は2以上。任意の3本の $A_s$ の像の和は $X$、任意の3本の $U_s$ の行空間の和は $Z^*$。これは評価補題から従う。
3. 代数閉包上で $0\ne z\in P$ を選び、$[B_t z]_t$ の階数を2とできる。これが例外点である。その核は交わらない台 $S_1,S_2$ を持つ2本を基底に持つ。各台の係数で $B_t,V_t$ を結合すると、階数は順に2と1。二つの階数1写像の像は相異なり、行空間も相異なる。これは `8336_defect_three.md` の補題2、3である。

以後、基礎体を $K$ とする。台の係数を各 $(B_t,V_t)$ に吸収し、$D_t$ も同倍率で変える。よって結合を単なる和としてよい。$d=1,2$、$\bar d=3-d$ とし、
$$
 B'_d=\sum_{t\in S_d}B_t,\quad V'_d=\sum_{t\in S_d}V_t=x_d f_d,\quad
 y_t=B_tz=V_tz,\quad E=\langle y_t\rangle,\quad X_0=\langle x_1,x_2\rangle .
$$
$B'_d z=0$。$V'_d|_P=B'_d|_P$ は非零である。零なら $B'_d$ が階数1以下となる。従って $P$ の補うベクトル $w$ を取り、$f_d(w)=1$ となるよう $x_d$ を選べる。$f_1,f_2$ は独立で、その共通核は $Kz$。$E,X_0$ はともに平面。$y_t$ の関係は二つの台ごとの和が零となるものだけである。

|記号|意味|
|---|---|
|$G_t,F_t,H_s$|順に $\operatorname{im}B_t,\operatorname{im}V_t,\operatorname{im}A_s$|
|$G'_d,O$|$\operatorname{im}B'_d$ と $G'_1\cap G'_2$|
|$K_s,L_t,I_s$|順に $\ker A_s,\ker V_t,\operatorname{im}U_s$|
|$R_s,Z_t$|順に $\operatorname{row}U_s,\operatorname{row}B_t$|

前稿と同様に、$R_s,L_t$ は以後、階数分解の記号とは区別する。

## 2　例外点の平面と一つの行

(1) を台ごとに足して
$$
 A_s B'_d-x_d f_d U_s=\mathbf 1_{s\in S_d}D_s.\tag{3}
$$
$s\in S_d$ では $A_s$ は $G'_d$ 上で単射、かつ $x_d\notin H_s$ である。もう一方の式から $A_sG'_{\bar d}=Kx_{\bar d}$。従って $G'_1,G'_2$ は異なり、$O$ は直線である。
$$
 K_s\subset G'_{\bar d},\quad K_s\not\subseteq G'_d,\quad
 A_s O=Kx_{\bar d},\quad H_s\cap X_0=Kx_{\bar d}.\tag{4}
$$
さらに $f_{\bar d} U_s z=0$, $f_d U_s z\ne0$ で、$f_{\bar d}U_s\ne0$。よって $U_s$ は階数2であり、$U_s z\notin P$。$s$ が両方の台の外なら、$A_s G'_d\subset Kx_d$ が両方で成り立つから
$$
 A_s O=0,\qquad H_s\subset X_0,\qquad U_s z\in Kz.\tag{5}
$$

**一つの行による比較。** $X_0$ を消す非零行 $n$ を固定する。$\sum_{t\in S_d} n V_t=0$ であり、$y_t$ の関係はこの2本だけだから
$$
 N:E\longrightarrow H^*,\qquad N(y_t)=n V_t\tag{6}
$$
が定義できる。評価補題より階数は2で、従って単射である。任意の $y\in E$ で $N(y)z=ny$ である。さらに $s$ が台内なら $N(y)U_s z=n A_s y$ が従う。これは $y=y_t$ で (1) に $n,z$ を作用させ、(3) より $D_s z\in X_0$ となることを使えばよい。特に $y_t\ne0$ なら $F_t$ は $X_0$ に含まれず、$\dim(F_t\cap X_0)\le1$。

$s\in S_d$ では $n A_s$ は $G'_{\bar d}$ を核とする非零行である。$K_s$ は $G'_{\bar d}$ 内での $A_s$ の核だから、$O$ と異なる。また $x_d=B'_d w\in G'_d$ である。

## 3　台の外の番号を消す

**補題。** 全ての $A_s$ は階数2である。

台内では既に示した。台の外の $t$ で $A_t$ が階数1なら (5) と $A_t G'_d\subset Kx_d$ により $H_t=Kx_d$ となる $d$ がある。(1) の対角式より $U_t$ は階数2。(3) から $I_t=\ker f_{\bar d}$ であり $z\in I_t$。ゆえに $j\ne t$ なら $y_j=V_j z\in V_j I_t\subset Kx_d$。

$r\in S_d$ を選び、$j\notin\{r,t\}$ で $y_j\ne0$ となるものを取れる。実際、$S_d$ が2要素以上ならその別の要素が使える。1要素なら $y_r=0$ なので $\dim E=2$ を使う。$U_r z\in\ker f_{\bar d}=I_t$ より
$$
 A_r y_j=V_j U_r z\in Kx_d\cap H_r=0 .
$$
しかし $0\ne y_j\in Kx_d\subset G'_d$ で $A_r$ はそこで単射。矛盾。□

従って台の外では $K_t=O$, $H_t=X_0$。番号を忘れた台の大きさは $(1,1),(1,2),(1,3),(2,2)$ の四通りである。

### 3.1　台が $(1,2)$ の場合

2要素の台を $S_d=\{i,j\}$ とし、残りの台を $\{r\}$、外の番号を $t$ とする。$y_i=-y_j=y\ne0$。$Ky=O$ なら、$A_j y_i,A_r y_i$ が (4) で異なる2直線を張り、いずれも $F_i\cap X_0$ に入るので (6) に反する。

そこで $Ky\ne O$。$A_t G_i\subset F_i\cap X_0$ は次元1以下、かつ $A_t y\ne0$。従って $G_i\subset Ky+O$。同様に $G_j\subset Ky+O$ で、和は $G'_d$ を含むから $G'_d=Ky+O$。また $A_t y$ は (5) より $y$ の非零倍で、$A_t G'_d\subset Kx_d$ だから $Ky=Kx_d$。

$F_i,F_j$ はともに $Kx_d$ を含み、$V_i+V_j=x_d f_d$ なので $F_i=F_j$。$A_i G_j\subset H_i\cap F_j$ は次元1以下である。実際 $H_i$ は $x_d$ を含まない。しかし $A_i$ は $G'_d$ 上で単射なので $G_j=Ky$。同様に $G_i=Ky$ となり、$G'_d$ が平面であることに反する。

### 3.2　台が $(1,1)$ の場合

台を $\{1\},\{2\}$、外を $t,u$ とする。$y_t,y_u$ は独立。どちらの直線も $O$ ではない。例えば $Ky_t=O$ なら、$A_1y_t,A_2y_t$ により $F_t\cap X_0$ が2次元以上になる。

$U_t z=p_t z$ と置くと $A_t y_u=p_t y_u\ne0$。よって $y_u\in X_0$。同じことが $y_t$ にも成立し $E=X_0$。さらに $O\not\subseteq X_0$。実際 $0\ne y\in O\cap E$ とすれば
$$
 N(y)z=ny=0,\qquad N(y)U_i z=n A_i y=0\quad(i=1,2).
$$
後の等式は $y$ を $y_t,y_u$ で展開した非対角式である。$z,U_1z,U_2z$ は $f_1,f_2$ への値から独立なので (6) に反する。

従って $G'_d=Kx_d+O$。$A_t$ の $X_0$ への制限は基底 $x_1,x_2$ で対角的で、$y_u$ は固有値 $p_t$ の固有ベクトル。$D_t z=(A_t-p_t I)y_t\ne0$ だからこの制限はスカラーでない。従って $y_u$ は座標軸上にあり、同様に $y_t$ はもう一方の軸上にある。$Ky_u=Kx_d$ とする。

$N(y_u)$ は $z$ を消す。$N(y_u)U_{\bar d} z=n A_{\bar d}y_u=0$ も成立する。従って $N(y_u)$ は $f_d$ の非零倍である。一方、$N(y_u)U_t=n A_t B_u=0$ なので $f_d U_t=0$。これは $A_t G'_d=Kx_d$ と (3) に反する。

## 4　台が $(1,3)$ の場合

$S_1=\{1\}$、$S_2=\{a,b,c\}$ とする。$y_a+y_b+y_c=0$ で、任意の2本は独立である。以後この節の $i,j,t$ は、特に断らない限り相異なる3個の $S_2$ の番号とする。

### 4.1　平面 $G'_1$ が決まる

$f_d(k_e)=\mathbf 1_{d=e}$ を満たす $k_1,k_2\in H$ を選ぶ。各 $(A_i,U_i,D_i)$ を同時に非零倍して、$i\in S_d$ で
$$
 U_i z=k_d+p_i z,\qquad D_i z=-x_d
$$
と規格化できる。後者は (3) から従う。従って $i,j\in S_2$ では $E$ 上で
$$
 (A_i-A_j)y=(p_i-p_j)y-\ell_{ij}(y)x_2,\qquad
 \ell_{ij}(y_t)=\mathbf 1_{t=i}-\mathbf 1_{t=j}\quad(t\in S_2).\tag{7}
$$
これは (1) を $z$ で評価して引いた式である。実際、各 $t\in S_2$ で $A_i y_t=V_t k_2+p_i y_t-\mathbf 1_{t=i}x_2$ となる。$\ell_{ab},\ell_{ac}$ は $E^*$ の基底である（標数0）。

$0\ne y_0\in E\cap G'_1$ を取る。$A_iG'_1=Kx_1$ だから、(7) の右辺は $y=y_0$ で必ず $Kx_1$ に入る。$\ell_{ij}(y_0)\ne0$ となる組があるので $y_0\in X_0$ かつ $y_0\notin Kx_1$。従って $G'_1=X_0$ で $O=Kx_2$。

さらに $y_0\notin Kx_2$。実際 $y_0\in O$ なら $N(y_0)z=0$。$N(y_0)U_1z=nA_1 y_0=0$、$N(y_0)U_i z=nA_i y_0=0$（$i\in S_2$）となる。後者では対角補正 $D_i z=-x_2$ を $n$ が消すことを使った。これで $N(y_0)=0$ となり (6) に反する。この議論は交わりに属する任意の非零な $y_0$ で成立する。従って $E\cap X_0$ は直線であり
$$
 E\cap X_0=Ky_0,\quad y_0=\alpha x_1+\gamma x_2,\quad
 \alpha\gamma\ne0,\qquad
 (p_i-p_j)\gamma=\ell_{ij}(y_0).\tag{8}
$$
また全ての $i\in S_2$ で $n A_i=c_i n$、$c_i\ne0$。$H_i$ は $x_1$ を含み、$H_i\cap X_0=Kx_1$。

### 4.2　階数1の $B$ と、同じ核を持つ二つの $A$

**階数1の $B_t$ は高々1本。** 階数1なら対角式から $V_t$ は階数2。$M_t z=y_t\ne0$ なので $M_t$ は階数1で、$L_t=\ker V_t$ は $P$ 内の直線。$s\ne t$ では $V_t U_s$ の階数が1以下なので $L_t\subset I_s$。対角では $L_t\not\subseteq I_t$。従ってこのような2番号があれば核直線は相異なり、両方を含む第3の $I_s$ は $P$ に一致する。$U_s z\notin P$ と矛盾する。

**比較則。** $ny_t\ne0$、$B_t$ が階数2、$H_i\ne H_j$ なら $K_i=K_j$ である。実際 $A_i y_t,A_j y_t$ はそれぞれ $H_i,H_j$ 内で $X_0$ の外にあり、どちらも $F_t$ に入る。$H_i\cap H_j=Kx_1$ だから $F_t$ はどちらの平面にも一致しない。従って $A_i G_t,A_jG_t$ はともに直線で $K_i,K_j\subset G_t$。しかも $K_i,K_j\subset X_0$、$y_t\in G_t$ は $X_0$ の外だから $K_i=K_j=G_t\cap X_0$。

### 4.3　3本とも $X_0$ の外にある場合

$ny_a,ny_b,ny_c$ が全て非零とする。3平面 $H_a,H_b,H_c$ は全て同じにはなれない。従って $H_i\ne H_j$ となる組が少なくとも二つあり、第4.2節よりその一つで $K_i=K_j$ が成立する。

ここで $u\in S_2$ に対し $r_u=f_1 U_u$、$\rho_u=n B_u$ と置く。$r_u$ は零でなく $r_u z=0$。また $x_1r_u=A_u B_1$、$G_1=X_0$ なので $K_i=K_j$ なら $r_i,r_j$ は比例する。$\rho_u z=ny_u\ne0$ である。

(6) より $N(y_0)$ は $f_1$ の非零倍である。実際 $N(y_0)$ は $z$ と $U_i z=k_2+p_i z$ を消す。従ってある固定行 $m\in H^*$ と互いに異なるスカラー $d_u$ で
$$
 \frac{nV_u}{ny_u}=m+d_u f_1\quad (u\in S_2)
$$
と書ける。これは $y_u/(ny_u)$ が互いに異なり、その差が $Ky_0$ にあるためである。$t\ne i$ なら (1) の左から $n$ を掛けて
$$
 \frac{\rho_t}{ny_t}=\frac{m U_i}{c_i}+d_t\frac{r_i}{c_i}.\tag{9}
$$
従って3点 $\rho_t/(ny_t)$ を結ぶ3本の差はそれぞれ、残る番号の $r_i$ の非零倍。一組の $r_i,r_j$ が比例するので、3本とも同一直線 $Kr$ に入る。さらに全ての $R_i$ は $r_i$ と、他の番号の $\rho_t$ を含む。この2行は $z$ への値から独立で、$\rho_t/(ny_t)$ は $Kr$ を法としてどれも等しい。従って全ての $R_i$ が同じ平面となる。これは3本の行空間が $Z^*$ を張ることに反する。

### 4.4　1本が $X_0$ に入る場合

$y_a=y_0$ と取る。(8) より $p_b=p_c\ne p_a$。$N(y_a)$ は先ほどと同じく $f_1$ の非零倍であるから、$F_a$ は $X_0$ に含まれず、$F_a\cap X_0=Ky_a$。$A_b y_a,A_c y_a$ はこの直線と $Kx_1$ の両方に入るので零。すなわち $K_b=K_c=Ky_a$。一方 (7),(8) から
$$
 A_a y_a=(\alpha/\gamma)x_1\ne0,\qquad K_a\ne Ky_a.
$$
さらに $H_b\ne H_c$。実際 $(A_b-A_c)y_b=-x_2$ で、どちらの像も $x_2$ を含まない。

従って $H_a$ は $H_b,H_c$ の少なくとも一方と違う。番号を入れ替えて $H_a\ne H_c$ とすれば第4.2節の比較則より $B_b$ は階数1。$B_c$ は階数2だから同じ比較則で $H_a=H_b$。$K_a\ne K_b$ なので $G_c$ が両者を含むことはない（$G_c$ は $y_c$ を含み、$X_0$ と異なる）。よって $A_a G_c,A_b G_c$ の少なくとも一方は平面で
$$
 F_c=H_a=H_b.\tag{10}
$$

$0\ne w'\in L_b\subset P$ を取る。$w'$ は $z$ と独立であり、$f_1(w')=f_2(w')\ne0$。$M_b w'=0$。一方 $n V_a$ は $f_1$ の非零倍だから $M_a w'$ は $X_0$ の外、$M_a w'+M_c w'=x_2 f_2(w')$。従って
$$
 M_1 w',\quad M_a w',\quad M_c w'\quad\text{は独立}.\tag{11}
$$
$s=1,a,c$ で $V_b U_s w'=0$ より $U_s w'=h_s w'$。残る2番号 $t\in\{1,a,c\}\setminus\{s\}$ では
$$
 A_s M_t w'=h_s M_t w'.
$$
(11) と $\dim K_s=1$ から $h_s\ne0$。特に $A_a x_1\ne0$ で、$M_a w',M_c w'$ は $H_1$ に入る。

$B_a$ は階数2である。もし階数1なら $M_a w'$ が $Ky_a$ に入ってしまう。$H_1\cap X_0=Kx_2$ に対し $F_a\cap X_0=Ky_a$, $F_c\cap X_0=Kx_1$。従って $K_1$ は $G_a,G_c$ の両方に入る。$K_1$ は $H_1$ に含まれない。なぜなら $A_1$ は $H_1$ を張る2本の独立な固有ベクトル上で非零固有値を持つからである。ここで $G_a=G_c$ なら $M_a w',M_c w'$ はともに共通平面と $H_1$ の交線上にあり (11) に反する。

$G_a=K_1+Ky_a$ だから、$G_c\ne G_a$ より $K_b=Ky_a$ は $G_c$ に入らない。従って $A_b B_c$ は階数2で $Z_c=R_b$。他方 $Z_b\subset R_a$ である。これは $A_a y_b\ne0$ より $A_aB_b=V_b U_a$ が階数1だからである。対角では $Z_b+R_b=Z^*$、よって $R_a\ne R_b$。こうして $A_a B_c$ は階数2になれず、$K_a\subset G_c$, $L_c\subset I_a$ を得る。

もし $M_c$ が階数1なら $L_c\subset P$ であり、$M_c w'\ne0$ から $L_c\ne L_b$。$I_a$ がこの2直線を含むと $I_a=P$ となり矛盾。従って $M_c$ は階数2で $G_c=F_c=H_a$。このとき $K_a\subset G_c\cap X_0=Kx_1$ になり、先ほどの $A_a x_1\ne0$ に反する。これで $(1,3)$ が消えた。□

## 5　台が $(2,2)$ の場合

$S_d=\{i,j\}$ なら $y_i=-y_j$。その一方を $v_d$ とし、$Y_d=Kv_d$ と置く。$Y_1,Y_2$ は相異なる直線。$Y_d\subset G_i\cap G_j$ かつ $Y_d\subset F_i\cap F_j$ である。

### 5.1　各組の $G$ は全空間を張る

まず、$V_i,V_j$ がともに階数2で $F_i\ne F_j$ なら
$$
 L_i=L_j\subset\ker f_d,\qquad G_i=F_i,\quad G_j=F_j.\tag{12}
$$
実際 $\ker f_d$ 上で $V_i=-V_j$。制限の階数が2なら両者の像が一致するので、階数は1で両者の核が一致する。この核は $P$ に入らない。$P\cap\ker f_d=Kz$ で、$V_i z\ne0$ だからである。従って $M_i,M_j$ は階数2となり (12) を得る。

$G_i+G_j\ne X$ と仮定する。このとき和は $G'_d$ である。両方が直線ならともに $Y_d$ となるから、一方、例えば $G_j$ は平面である。$A_i$ は $G'_d$ 上で単射だから $A_iG_j=H_i=F_j$。従って $x_d\notin F_j$。$x_d\in F_i+F_j$ より $F_i\ne F_j$。$V_i$ も階数2である。実際 $B_i$ が階数1なら対角式で、階数2なら $A_j G_i$ の次元で分かる。よって (12) より $F_j=G_j=G'_d$ となり $x_d\notin F_j$ に反する。従って
$$
 G_i+G_j=X,\qquad G_i\cap G_j=Y_d,\qquad
 \operatorname{rank} B_i=\operatorname{rank} B_j=2.\tag{13}
$$
最後の二つは両者が共通の直線を含むことから従う。特に、ここから先の $A_sB_t$ は必ず階数1または2で、階数1であることと $K_s\subset G_t$ が同値である。

### 5.2　各組の三つの場合分け

同じ組の $V_i,V_j$ がともに階数1なら両者の像は $Y_d$、従って $Y_d=Kx_d$ となる。$nV_i\ne0$ と矛盾する。そこで次の三つに分かれる。

|場合|条件|反対の組の各 $s$ に生じる制約|
|---|---|---|
|A|$F_i=F_j$|$H_s=F_i=F_j$|
|B|両方とも階数2で $F_i\ne F_j$|$K_s=Y_d$。$A_s$ は射影の非零倍|
|C|片方 $V_i$ だけが階数1|$H_s=F_j$。反対の組の2本の核 $K_s$ は一致|

**場合A。** $A_s(G_i+G_j)\subset F_i$ と (13) で従う。共通平面は $x_d$ を含む。

**場合B。** (12) より反対の組の $s$ で $V_i U_s,V_j U_s$ の階数は同じ。両方が階数2なら $F_i=F_j$ なので、両方が階数1。よって $K_s=Y_d$。さらに (12) より $A_s$ は $G_i,G_j$ をそれぞれ保つ。$x_d$ はこのどちらにも入らない。実際、例えば $x_d\in F_i$ なら $V_j=x_d f_d-V_i$ より $F_j\subset F_i$ となる。また $x_d\in G'_d$ だから $A_s x_d\in Kx_d$。

従って商空間 $X/Y_d$ 上の $A_s$ は、$G_i,G_j,Kx_d$ から得られる3本の相異なる直線を保つ。2次元でこのような写像はスカラーであり、その値は非零である。零なら $A_s$ の像が $Y_d$ に入ってしまう。$A_s Y_d=0$ なので $A_s^2=h_s A_s$、$h_s\ne0$。特に $H_s$ 上では $A_s$ は非零スカラーである。

**場合C。** $F_i=Y_d$ で $V_j=x_d f_d-V_i$ が階数2だから $F_j=Kx_d+Y_d$。$A_s G_i=Y_d$ は非零であり、$H_s$ は $x_d$ も含むから $H_s=F_j$。$M_i$ の像は $Y_d$、$M_j$ の像は $Kx_d+Y_d$（$z,w$ で評価すればよい）。従って $G_j=F_j$。$G_i\ne G'_d$ である。もし一致すれば $Y_d$ と $x_d$ を両方含み $G_j$ とも一致して (13) に反する。こうして $K_s=G_i\cap G'_d$ が反対の組の2番号で一致する。

**AまたはCでは、同じ組の2本の核は異なる。** まず
$$
 K_i\subset G_j,\quad K_j\subset G_i .\tag{14}
$$
実際、相手の $V$ が階数1なら対応する積が階数1、階数2ならその像は $x_d$ を含むので $H_i$ または $H_j$ と一致できない。仮に $K_i=K_j$ とすれば両者は $Y_d$。(1) の対角式で $A_iB_i,A_jB_j$ が階数1となるので $V_i,V_j$ は両方とも階数2で、場合Cは消える。非対角で $V_i U_j z=A_j y_i=0$、$V_j U_i z=A_i y_j=0$。$U_j z,U_i z$ は $P$ の外にあるから $L_i,L_j$ も $P$ に含まれず、$M_i,M_j$ は階数2となる。従って場合Aなら $G_i=F_i=F_j=G_j$ で (13) に反する。

この結論と表から、片方の組がBまたはCなら他方はBである。さらにBがあれば逆側もBだから、可能性は **両方B、または両方A** だけである。

### 5.3　両方Bは不可能

$S_d=\{i,j\}$ で $K_i=K_j=Y_{\bar d}$。この直線は $G_i,G_j$ の両方には入らない。番号を取り直し $K_j\not\subseteq G_i$ とする。すると $A_j G_i=H_j=F_i=G_i$。反対の組のBの結論により、$A_j$ は $H_j$ 上で非零スカラー $h_j$。特に
$$
 V_i U_j z=A_j y_i=h_j y_i=h_j V_i z .
$$
よって $U_j z-h_j z\in L_i\subset\ker f_d$。これは $f_d U_j z\ne0$ に反する。

### 5.4　両方Aは不可能

$S_d$ に共通な $F_i=F_j$ を $W_d$ とする。$W_d$ は $x_d$ を含み、$H_i=H_j=W_{\bar d}$ である。$W_d\cap X_0=Kx_d$。

**各組で $Y_d\ne Kx_d$。** 仮に等しいとすれば $G_i,G_j$ は両方 $x_d$ を含む。両方の $M_i,M_j$ が階数2なら $G_i=G_j=W_d$ となる。しかも $M_i+M_j=x_d f_d|_P$、$M_i z=-M_j z$ が $x_d$ の非零倍なので、二つの制限の階数は同じ。従って両方が階数1である。

このとき $O\not\subseteq G_i,G_j$ である。例えば $O\subset G_i$ なら $A_jO=Kx_{\bar d}$ が $A_j G_i\subset W_d$ に入ってしまう。よって $G_i\cap G'_d=G_j\cap G'_d=Kx_d$。反対の組の2本の核は異なり、ともに $G'_d$ 内の直線であるから、一方の $K_s$ は $Kx_d$ とは違う。従って $A_s B_i,A_s B_j$ はともに階数2で、$Z_i=Z_j=R_s$。$B_i,B_j$ の核が等しくなる。両制限が階数1だからその共通核は $P$ 内に入り、$B'_d$ の核 $Kz$ と一致する。しかし $B_i z\ne0$。矛盾。

**各組で一方だけが $P$ 上で階数2。** 両方が階数1なら $M_i,M_j$ の像はともに $Y_d$ となり、$x_d\in Y_d$ に反する。両方が階数2の場合は既に (13) で消えている。$S_d$ のうち制限が階数2の番号を $p_d$、階数1の番号を $q_d$ とする。従って
$$
 G_{p_d}=W_d,\qquad G_{q_d}\ne W_d,\qquad Z_{p_d}\ne Z_{q_d}.
$$
最後の不等号は $B_{p_d}$ の核が $P$ の外にあり $B_{q_d}$ の核が $P$ の中にあるためである。

**最後に核の位置を比較する。** 反対の組の任意の $s$ について、$K_s$ は $G_{p_d},G_{q_d}$ の少なくとも一方に入る。そうでなければ二つの積が階数2となり、$Z_{p_d}=R_s=Z_{q_d}$ となるからである。しかも $K_s\subset G'_d$。$O$ が $G_i,G_j$ のどちらにも入らないことは、上の $A_j O$ の議論だけで、$Y_d=Kx_d$ を仮定せずに従う。従って $G_{p_d}\cap G'_d$ と $G_{q_d}\cap G'_d$ は直線で、一方が $Kx_d$。これらは反対の組の相異なる2本の核と一致しなければならない。

(14) より $K_{q_{\bar d}}\subset G_{p_{\bar d}}=W_{\bar d}$ で、$x_d$ はこの平面に入らない。従って
$$
 K_{p_{\bar d}}=Kx_d,\qquad K_{q_{\bar d}}\subset G_{q_d}.
$$
一つ目の等式を組を交換して使うと、(14) より $x_{\bar d}\in G_{q_d}$。$G_{q_d}$ は $Y_d$ を含み、$Y_d\ne Kx_d$ かつ $Y_d\subset W_d$ なので $Y_d\not\subset W_{\bar d}$。従って
$$
 K_{q_{\bar d}}\subset G_{q_d}\cap W_{\bar d}=Kx_{\bar d}.
$$
これは $K_{q_{\bar d}}\not\subseteq G'_{\bar d}$ と $x_{\bar d}\in G'_{\bar d}$ に反する。これで $(2,2)$ が消えた。□

## 6　結論の範囲

第3〜5節で例外点の台の全ての可能性が消えた。従って (1),(2) の共通平面を持ち、16本が全て特異であるという条件は、例外点補題と両立しない。正規形II、転置II、IIIはこれで排除される。特にこの手証明は追加項の第2の非対角式を、先の4項の特異性を確保するところでだけ使っている。

正規形Iの計算機援用の排除を合わせれば、$C$ 側の階数和30で可逆4項なら、残りは全て階数1。従って非零単純項の個数は $30-4\cdot(3-1)=22$、この側の型は $(18,0,4)$ である。これは22項分解の存在を主張するものではない。

claim-107 までの $r=21,m=5,f\le3$ の排除と合わせると、$m=5$ で残るのは $f=5$、型 $(16,0,5)$、階数和31、余り4だけとなる。$m\ge6$ は別の問題であり、一般下界22を得たわけではない。

## 7　可逆3項には $(3,1,2)$ を追加できる有理境界例

(1) の番号を3個に減らす。$S$ を $e_1\mapsto e_2\mapsto e_3\mapsto e_1$ の巡回置換行列とし、
$$
 T=S\operatorname{diag}(1,2,3),\qquad W=\operatorname{diag}(0,1,2)
$$
と置く。

|番号|$A_i$|$B_i$|$V_i$|$U_i$|
|---|---|---|---|---|
|1|$SWS^t$|$I$|$I$|$W$|
|2|$S$|$T$|$T$|$S$|
|3|$T$|$S$|$S$|$T$|

$SWS^t=TWT^{-1}$ だから非対角6式が成立する。対角の行列式は順に $2,2,-2$。追加項は
$$
 A_*=I,\quad B_*=(e_2+e_3)e_3^t,\quad L=Q=J=[e_1\ e_3],\quad
 R=[e_1\ e_2]^t,\quad V=\epsilon_1 e_1^t
$$
と取る。$\epsilon_1$ は2次元の第1標準列である。$B_i=V_i$ だから $A_* B_i L=V_i Q$。他方向 $R A_i B_*=V U_i$ では両辺が順に $0,\epsilon_1 e_3^t,3\epsilon_1 e_3^t$ となる。従って
$$
 E_*=R A_* B_* J - VJ=\operatorname{diag}(-1,1).
$$
$C_i=D_i^{-1}$、$C_*=J E_*^{-1} R$ とすれば求める局所例になる。claim-103 の元の符号では欠陥の列ブロックを $-U_i C_i$ および $-J E_*^{-1}$ と取る。転置双対で $(1,3,2)$ の例も得る。

これは可逆3項と追加1項の**局所ブロック等式の境界**である。欠陥の局所行列は階数3で、全体の冪等行列への拡張や、残りの項を含む分解の存在は主張しない。$(1,1,2)$ の境界例は `8336_112.md` 第6.1節、$(3,3,2)$ の境界例は別稿 `8336_332.md` 第5節にある。

## 8　再検算と確認箇所

Python 3 と SymPy を使って `python verify_8336_312.py` を実行する。SymPy 1.14.0 で次の3検査が PASS。

- 第7節の境界例を整数で検査し、4個の対角行列式が非零であることを確認する。
- 符号変更前の長方形を含む全16ブロックを有理数で確認し、$C$ の階数と局所欠陥の階数を調べる。
- 台の4通り、(7) の2本の独立な係数行、第4.4節の特殊な直線と (11) の行列式、第4.3節、第5.2節、第5.4節の組合せを検査する。

正規形Iについては、前稿の `python verify_8336_112.py` も再実行した。生成した SMT 入力が前稿の `8336_112.smt2` とバイト単位で一致し、Z3 4.13.3.0 で848変数、20,087条件の判定は `unsat` であった。

第1〜6節の一般の部分空間に関する議論は手証明である。コードの PASS は証明全体の形式検証を意味しない。再検討では特に、(6) の単射性、第4.4節の $M_1w',M_aw',M_cw'$ の独立性、第5.4節の二つの組をまたいだ核の位置、先行稿の例外点の存在を確認するとよい。

## 付録　検算コード全文

```python
#!/usr/bin/env python3
"""Exact checks for 8336_312.md, using Python 3 and SymPy."""
from itertools import product, combinations
import sympy as sp

I = sp.eye(3)
e1,e2,e3 = I.columnspace()
def check(test, label):
    if not test:
        raise AssertionError(label)

def boundary():
    S=sp.Matrix.hstack(e2,e3,e1)
    T=S*sp.diag(1,2,3)
    W=sp.diag(0,1,2)
    A=[S*W*S.T,S,T]
    B=[I,T,S]
    V=[I,T,S]
    U=[W,S,T]
    D=[a*b-v*u for a,b,v,u in zip(A,B,V,U)]
    for s,t in product(range(3),repeat=2):
        check(A[s]*B[t]-V[t]*U[s]==(D[s] if s==t else sp.zeros(3)), 'anchor')
    dets=[d.det() for d in D]
    check(all(d!=0 for d in dets),'singular D')
    J=sp.Matrix.hstack(e1,e3)
    R=I[:2,:]
    Vs=e1[:2,:]*e1.T
    As=I
    Bs=(e2+e3)*e3.T
    for i in range(3):
        check(As*B[i]*J==V[i]*J, 'extra A')
        check(R*A[i]*Bs==Vs*U[i], 'extra B')
    E=R*As*Bs*J-Vs*J
    check(E==sp.diag(-1,1),'extra diagonal')
    print('PASS: (3,1,2) boundary, det D =',dets,'det E =',E.det())

    # Return to the original + sign, including the rectangular blocks.
    L=[d.inv() for d in D]+[J*E.inv()]
    Q=[-U[i]*L[i] for i in range(3)]+[-J*E.inv()]
    Rlist=[I,I,I,R]
    A.append(As)
    B.append(Bs)
    V.append(Vs)
    c=[3,3,3,2]
    for s,t in product(range(4),repeat=2):
        rhs=sp.eye(c[s]) if s==t else sp.zeros(c[t],c[s])
        check(Rlist[t]*A[s]*B[t]*L[s]+V[t]*Q[s]==rhs,'claim-103')
    check([(L[i]*Rlist[i]).rank() for i in range(4)]==c,'C ranks')
    check((As.rank(),Bs.rank(),(L[3]*R).rank())==(3,1,2),'extra ranks')
    check((sp.Matrix.vstack(*V)*sp.Matrix.hstack(*Q)).rank()==3,'local rank')
    print('PASS: all 16 original blocks, C ranks, local defect rank 3')

def finite_checks():
    # Independent coefficient sums on disjoint supports.
    sizes=set()
    for tags in product(range(3),repeat=4):
        if 1 not in tags or 2 not in tags: continue
        sizes.add(tuple(sorted([tags.count(1),tags.count(2)])))
    check(sizes=={(1,1),(1,2),(1,3),(2,2)},'support sizes')
    # For y_a+y_b+y_c=0, solve l_ij(y_t) = delta_it-delta_jt.
    Y=sp.Matrix([[1,0,-1],[0,1,-1]])
    rows=[]
    for i,j in [(0,1),(0,2),(1,2)]:
        target=I[i,:]-I[j,:]
        ell=target[:,:2]
        check(ell*Y==target,'ell_ij')
        rows.append(ell)
    check(sp.Matrix.vstack(*rows[:2]).det()==1,'independence')
    # Section 4.3. Rank-one B occurs at most once. If H are not all
    # equal, some unequal pair has a remaining index with rank two.
    for labels in product(range(3),repeat=3):
        if len(set(labels))==1: continue
        for low in [None,0,1,2]:
            check(any(labels[i]!=labels[j] and (3-i-j)!=low
                      for i,j in combinations(range(3),2)),'comparison pair')
    # Section 5.2. Case B or C forces B across the partition.
    pairs=[(i,j) for i,j in product('ABC',repeat=2)
           if (i=='A' or j=='B') and (j=='A' or i=='B')]
    check(pairs==[('A','A'),('B','B')],'remaining pairs')
    # 4.4: in coordinates (x1,x2), y_a=(alpha,gamma).
    # p_a-p_b=1/gamma, so (A_a-A_b)y_a=(alpha/gamma,0).
    alpha,gamma=sp.symbols('alpha gamma',nonzero=True)
    check(sp.Matrix([alpha,gamma])/gamma-sp.Matrix([0,1])
          ==sp.Matrix([alpha/gamma,0]),'special line')
    # 4.4: M_1 w'=t*x1, M_a w'=v, M_c w'=t*x2-v.
    t,r,s,u=sp.symbols('t r s u')
    v=sp.Matrix([r,s,u])
    check(sp.Matrix.hstack(t*e1,v,t*e2-v).det()==-t**2*u,'independence at w prime')
    # 5.4: for each group, the two kernels from the other group
    # are matched bijectively to its two intersection lines.
    # 0 denotes p (full on P), 1 denotes q. The intersection for p is Kx_d.
    matches=list(product([(0,1),(1,0)], repeat=2))
    admissible=[m for m in matches if all(m[d][1]!=0 for d in range(2))]
    check(admissible==[((0,1),(0,1))],'forced kernel locations')
    print('PASS: four support sizes, coefficient rows, special line and finite alternatives')

if __name__=='__main__':
    print('SymPy',sp.__version__)
    boundary()
    finite_checks()
```
