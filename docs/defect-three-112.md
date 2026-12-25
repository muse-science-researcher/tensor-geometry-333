# 8336　余り3で追加項が (1,1,2) の場合の排除

2026年12月25日　Muse 検討用。標数0の体上の厳密な双線形分解。保持・整性・対称性の仮定なし。計算機援用の証明案であり、独立査読と形式化は未実施。新規性は主張しない。

## 結論

**定理案。** $C$ 側の階数和が30で可逆な $C$ が4個あるとき、これらと三方向の階数が $(1,1,2)$ である追加項は共存できない。選んだ5項のブロック等式だけを使う。可逆な $C$ が3個なら同じ局所式に解がある。第6.1節に具体例を示す。

前稿「8336　余り3の可逆4項に階数2の項を加える条件」の階数二択と合わせると、$r=21,m=5,f=4$、すなわち $C$ 側の型 $(16,1,4)$ では、唯一の階数2項の $A,B$ のうち **少なくとも一方が可逆** でなければならない。さらに **先の4項の $A_s,B_s$ は8個とも特異** である。後者には前稿の可逆側に関する結果と、本稿第2節の補題を併用する。

|追加項の三方向の階数|今回の判定|
|---|---|
|$(1,1,2)$|本稿で排除|
|$(3,1,2)$ と $(1,3,2)$|転置双対の一組。未排除|
|$(3,3,2)$|先の4項の $A_s,B_s,U_s,V_s$ が16個とも階数2の場合に限定。第7節参照|

$(16,1,4)$ 全体の不存在、一般の下界22は主張しない。上記の「8個とも特異」は $C$ 側の階数1の16項を含めていない。

**検算の核。** 共有している誤差のうち1方向を、元の積の中間空間に1次元足して吸収する。すると、同じブロックが4次元と2次元の二つの空間を通って表現される。この両方で部分空間の次元を数える。最後に、4次元で二組の補空間が作る四角形を手で排除する。整数変数848個、必要条件20,087本の有限問題で Z3 4.13.3.0 の `qffd` が `unsat` を返した。四角形に対応する3条件を取り去る対照実験では `sat` になる。

## 1　5項の局所式と正規化

$X,Y,Z$ を3次元空間とする。$A_s:Y\to X$, $B_s:Z\to Y$, $C_s:X\to Z$。$c_s=\operatorname{rank} C_s$ として $C_s=L_sR_s$ を幅 $c_s$ に分解する。行列積テンソル
$$
\sum_{i,j,k} E_{ij}\otimes E_{jk}\otimes E_{ki}
=\sum_s A_s\otimes B_s\otimes C_s
$$
の係数を並べ替えると、列ブロック
$G_s[(h,p,q),d]=(R_s)_{dh}(B_s)_{pq}$,
$J_s[(i,j,k),d]=(A_s)_{ij}(L_s)_{kd}$
の横連結について $GJ^t=I_{27}$ となる。よって $I_{30}-G^tJ$ は階数3の冪等行列である。幅3で $VQ$ と分解したとき
$$
R_t A_s B_t L_s+V_t Q_s=\mathbf 1_{s=t} I_{c_s}.
$$
これが claim-103 の局所式である。非対角の右辺は長方形の零行列。

可逆な4項で $L_s=C_s,R_s=I$ とし、前稿と同じく $U_s=-Q_s C_s^{-1}$ とする。欠陥空間を $H$ として $U_s:Z\to H$, $V_t:H\to X$、$\dim H=3$。以下の4項を $s,t\in\{1,2,3,4\}$ とする。
$$
 A_s B_t - V_t U_s=\mathbf 1_{s=t} D_s,\qquad D_s=C_s^{-1}\in GL_3.\tag{1}
$$
階数2の追加項では $Q=-Q_*,V=V_*,L=L_*,R=R_*$ とする。非対角と対角の条件は
$$
 A_* B_t L=V_t Q,\qquad R A_s B_*=V U_s,\qquad R A_* B_* L-VQ\in GL_2.\tag{2}
$$

### 1.1　使う評価補題

(1) のみから、任意の非零 $z\in Z$ に対し $\langle B_t z\rangle$ と $\langle U_t z\rangle$ はともに2次元以上、任意の非零 $\psi\in X^*$ に対し $\langle\psi A_s\rangle$ と $\langle\psi V_s\rangle$ も2次元以上である。前稿の補題1である。独立に検査できるよう証明を記す。

(1) は二つの積の役割と添字の交換、及び転置双対に関して対称である。各行列は非零。例えば $A_i=0$ なら $V_i,U_i$ は可逆で他の $V_j=0$、従って他の $A_j,B_j$ は全て可逆となり非対角式に反する。

仮に $B_tz=\gamma_t w$ とする。$u_s=U_s z$ の非自明な関係 $\sum l_s u_s=0$ から $\gamma_t\sum l_sA_sw=l_tD_tz$ が出る。従って全ての非自明な関係の台は同じ非空集合 $I=\{t:\gamma_t\ne0\}$ で、関係は比例まで一意。$u_s$ は $H$ を張る。$I$ 内で $B_t,V_t,D_t$ を同時に倍率変更し $\gamma_t=1$ と置く。$x_0=\sum l_s A_s w\ne0$ とすれば $i,j\in I$ で $\operatorname{im}(V_i-V_j)\subset Kx_0$、$j\notin I$ では $V_j$ は階数1。これは $u_s$ 全てに作用させれば分かる。

$|I|\ge2$ のとき $\pi:X\to X/Kx_0$ とする。異なる $i,j\in I$ で $\pi A_s(B_i-B_j)=(\mathbf1_{s=i}-\mathbf1_{s=j})\pi D_s$。従って $\pi A_i,\pi A_j$ は階数2、$B_i-B_j$ は階数2以上。第3の添字が $I$ にあれば、その $\pi A_s$ の核に $\operatorname{im}(B_i-B_j)$ が入り矛盾。$I=\{1,2\}$ では $j=3,4$ の対角式から $A_j,B_j$ は階数2以上。$s\ne j$ の $A_sB_j$ は非零で像が $\operatorname{im}V_j$ だから全 $A_s$ は階数2。$\operatorname{im}V_3,\operatorname{im}V_4$ は自分の $\operatorname{im}A_j$ だけを外す相異なる直線で、両者の和は $\operatorname{im}A_1=\operatorname{im}A_2$。この平面は $x_0$ を含み $\pi A_1$ の階数に反する。

$I=\{1\}$ では $j=2,3,4$ の $A_j,B_j$ は対角・非対角式から階数2。各 $\ker A_j$ は自分の $\operatorname{im}B_j$ だけを外すので3本は独立。3本の $\operatorname{im}V_j$ も相異なる。$A_1(\operatorname{im} B_j)\subset\operatorname{im}V_j$ より $A_1$ は3本の $\ker A_j$ を全て消し矛盾する。□

従って $A_s$ と $U_s$ の可逆性は同値である。実際 $A_s$ が可逆なら $U_sz=0$ は他の3本の $B_tz=0$ を引き起こす。逆も左核を使えば同じである。$B_t,V_t$ も同様。また任意の3個の $A_s$ の像は $X$ を張る。そうでなければそれらを消す非零行がある。他の3種類の行列についても対応する主張が成立する。

### 1.2　追加項 $(1,1,2)$

$A_*=x\alpha,B_*=y\beta$ とする。$Q$ は階数2になれない。もしそうなら $x$ を消す任意の非零行 $\psi$ について全 $\psi V_t$ が $\operatorname{im}Q$ を消し、評価補題に反する。対角式より $Q$ は非零。双対で $V$ も階数1。$Q=h q,V=v\theta$ と書くと (2) の対角は
$$
(\alpha y)(Rx)(\beta L)-(\theta h)v q .
$$
従って $\alpha y,\theta h$ は非零、列 $Rx,v$ と行 $\beta L,q$ はそれぞれ独立である。各因子を規格化して $\alpha y=\theta h=1$ とする。

前稿の正規形 I を用いる。$X$ の基底は第1列を $x$、第2列を $R$ による $v$ の持ち上げ、第3列を $\ker R$ の生成元とする。$Z$ では $\beta L,q$ の双対基底の $L$ による像を先頭2列に取り、$\ker\beta$ のベクトルで補う。$Y,H$ では $y,h$ を先頭に、残りを $\ker\alpha,\ker\theta$ に取る。$x,y,h$ は各空間の第1標準列、$\alpha,\beta,\theta$ はそれぞれ第1標準行になる。あるスカラー $u_s,v_t$ について
$$
\begin{aligned}
 A_s y&=(0,u_s,*)^t,& \theta U_s&=u_s\beta,\\
 \alpha B_t&=(0,v_t,*),& V_t h&=v_t x. 
\end{aligned}\tag{3}
$$
記号 $*$ は自由成分。以後、$\ell=e_2^t\in X^*$ なので $\ell x=0$、$\ell A_s y=u_s$。有限判定では全 $u_s$ または全 $v_t$ が零となる可能性も含める。前回の幅2の上限は使わない。

## 2　手証明で先の4項から可逆行列を消す

**補題。** (1) のもとで $V_t h$ が同一直線に入る非零 $h$ があれば、全 $A_s,U_s$ は特異である。

仮に $A_1$ が可逆なら $U_1$ も可逆で、空間を同一視して $A_1=U_1=I$ とできる。従って $B_j=V_j=W_j$、$j=2,3,4$。対角式より $\operatorname{rank} W_j\ge2$。

**他の3本に可逆行列がある場合。** $W_2$ を可逆とし、さらに $W_2=I$ と置く。$A_3=U_3,A_4=U_4$ であり
$$
 [A_3,W_4]=[A_4,W_3]=0,\qquad
 [A_3,W_3],\ [A_4,W_4]\in GL_3 .
$$
$W_4 h$ と $W_3 h$ はともに $W_2h=h$ の定数倍。$h$ の属する $W_4$ の固有空間は1次元である。もし2次元以上なら $W_4-\lambda I$ が階数1以下なので $[A_4,W_4]$ は階数2以下。従って $W_4$ と可換な $A_3$ は $Kh$ を保存し、$[A_3,W_3]h=0$。矛盾。

**他の3本が全て階数2の場合。** その3本の核は相異なり、像も相異なる。実際、$W_j,W_k$ の核が同じなら、その核に属する $z$ で $W_k U_j z=A_j W_k z=0$ なので $D_j z=0$。像の一致も左核を使えば矛盾する。

$W_jh=0$ となる番号があればそれは一つだけ。他の2番号を $i,k$ とすると、$U_i$ は $\ker W_j=Kh$ を保存する。$U_i h=\lambda h$ とすれば $A_i W_k h=\lambda W_k h$。$W_i h,W_k h$ は同一直線上の非零ベクトルだから $D_i h=0$。全て非零なら、$i$ 以外の2本の像の交線が $Kx$ である。$A_i$ はこの2平面を保存するので $A_i x=\lambda x$。従って $U_i h-\lambda h$ は2本の核の共通部分に入り零。再び $D_i h=0$。□

(3) の両側と転置双対から **16個の行列 $A_s,B_s,U_s,V_s$ は全て階数1または2**。この結果は前稿の「可逆は各側高々1個」を強める。追加項の $A_*$ だけが階数1なら、同じ証明で $A_s,U_s$ の特異性が従う。$B_*$ 側も同じである。

## 3　有限化のために使う部分空間

以下の記号を固定する。$Z$ の欄は双対空間である。

|空間|前半4個|後半4個|8番|9番|10番|
|---|---|---|---|---|---|
|$Y$|$K_s=\ker A_s$|$G_t=\operatorname{im} B_t$|$Ky$|$\ker\alpha$|後で追加|
|$H$|$L_t=\ker V_t$|$I_s=\operatorname{im} U_s$|$Kh$|$\ker\theta$|後で追加|
|$X$|$H_s=\operatorname{im} A_s$|$F_t=\operatorname{im} V_t$|$Kx$|$\langle e_2,e_3\rangle$|$Ke_3$|
|$Z^*$|$Z_t=\operatorname{row} B_t$|$R_s=\operatorname{row} U_s$|$K\beta$|$\langle e_2^t,e_3^t\rangle$|$Ke_3^t$|

表の番号はコードの0始まりに合わせた。第1節の階数分解で用いた $L_s,R_s,G_s$ とはこの節以降で記号を改めた。コード内の $a,b,p,q$ はそれぞれ $A,B,V,U$ の階数。$u,v$ は (3) のスカラーの**非零指示変数**であり、値を0と1に制限するのはこの指示変数だけである。

$N(J)$ を番号集合 $J$ に対応する部分空間の和の次元とする。例えば
$$
 \dim A_s(G_t+G_j)=\dim(K_s+G_t+G_j)-\dim K_s.\tag{4}
$$
$\operatorname{rank} A_sB_t$ を $r_{st}$、$\operatorname{rank} V_t U_s$ を $s_{st}$ と書く。コードの `R,S` がこれらに対応する。$r_{st}=s_{st}$ は非対角でのみ課し、対角では $r_{ss}+s_{ss}\ge3$ を使う。

### 3.1　次元条件の根拠

この節は付録コードの対応表も兼ねる。どの段階でも部分空間の実現可能性を仮定して逆向きに推論する必要はない。行列解があれば以下の条件を全て満たす整数解が得られる、という一方向を使う。

1. **和と共通部分**（`book, flats, dual`）。和の次元は単調で3以下。$d(E)=\dim E$ として
   $d(E+F)+d(E+G)\ge d(E)+d(E+F+G)$。
   2空間がともに $P$ と $Q$ に含まれるならその和は $P\cap Q$ に含まれる。双対では $d(E^\perp+F^\perp)=3-d(E\cap F)$ を使う。3空間の和の次元を導入したときも同じ単調性と次元不等式を課す。全ての和を変数にする必要はない。
2. **対角と共通核**。$H_i+F_i=X$, $Z_i+R_i=Z^*$。$\ker B_i\cap\ker B_j$ 上では $D_i=-V_i U_i$ が単射で、$U_i$ の像は $L_j$ に入る。従って
   $3-d(Z_i+Z_j)\le d(L_i+L_j)-d(L_i)$。
   また相異なる $i,j,k$ に対し $U_i(\ker B_j\cap\ker B_k)\subset L_j\cap L_k$ なので
   $d(Z_j+R_i)\le d(Z_j+Z_k)+d(L_j\cap L_k)$。
   2式とも二つの積を交換した条件も使う。$F_j\subset F_i$ なら $X/F_i$ において $A_iG_j$ は消え、$A_iG_i$ は商全体を張る。よって $3\le d(F_i)+d(A_i(G_i+G_j))-d(A_iG_j)$ である。
3. **非対角の像**。$i\ne j$ で $P_{ij}=A_iG_j=V_jI_i\subset H_i\cap F_j$。同じ行または列にある二つの像の和の次元は (4) で分かる。例えば
   $d(P_{ij}+P_{ik})\le d(H_i)+d(F_j+F_k)-d(H_i+F_j)$。
   これは左辺の空間が $H_i\cap(F_j+F_k)$ に入ることから出る。二つの像が非零の共通部分を持てば $F_j,F_k$ もそうである。列方向も同じである。
4. **特別な直線**（`hit, yes`）。$v_j\ne0$ のとき $x\in V_j I_i$ と $h\in L_j+I_i$ は同値。これを `hit(i,j)` で表す。$A_i y\ne0$ かつ $y\in K_i+G_j$ を `yes` とする。このとき $A_i y\in P_{ij}$ で、(3) より $A_i y$ は $x$ と独立。$u_i=0$ なら $A_i y$ は $Ke_3$、$u_i\ne0$ なら $Ke_3$ の外にある。これらを像の包含と次元に変換する。一例として、$P_{ij}\subset H_i\cap F_j$ の右辺に $x$ が入り左辺には入らなければ包含は真である。逆に $P_{ij}$ が右辺全体なら $x$ も入る。対角で $V_i I_i$ が直線なら $H_i$ には含まれない。
5. **四つの像**。$i,k,j,l$ が全て異なるとき、$E=P_{ij}\cap P_{kj}$ と $F=P_{il}\cap P_{kl}$ は両方 $H_i\cap H_k$ に入る。よって
   $d(E)+d(F)-d(H_i\cap H_k)\le d(E\cap F)\le d(P_{ij}\cap P_{il})$。
   また $E\cap F\subset F_j\cap F_l$。右辺だけが $x$ を含めばこの包含も真である。
6. **超平面への制限**（`NR,MR,XR`）。$B_j\ker\beta$, $U_i\ker\beta$, $V_j\ker\theta$ を追加し、前二者は番号 $10+j,10+i$、最後は $11+j$ に置く。例えば $d(B_j\ker\beta)=d(Z_j+K\beta)-1$。$U_i\ker\beta\subset\ker\theta$ なので、非対角で
   $P'_{ij}=A_i B_j\ker\beta=V_j U_i\ker\beta\subset H_i\cap V_j\ker\theta$。
   $d(P_{ij})-d(P'_{ij})$ は0か1で、1なら $\beta\in Z_j\cap R_i$。この制限像にも上の和・包含・交差の条件を使う。$P'_{ij}=V_j\ker\theta$ は次元が同じなら成立する。対角で $D_i$ の制限は階数2なので $d(H_i+V_i\ker\theta)\ge2$ かつ $d(A_i B_i\ker\beta)+d(V_i U_i\ker\beta)\ge2$。
7. **転置双対**。以上を $(A,B,V,U)\mapsto(B^t,A^t,U^t,V^t)$ と番号交換後にも課す。$X$ と $Z^*$ の表が入れ替わり、$Y,H$ では前半と後半を入れ替えて消滅空間を取る。8番と9番も入れ替えて消滅空間を取る。

### 3.2　共通の一次形式を使う禁止条件

**補題。** 異なる4番号 $i,k,j,l$ で、次の条件を全て満たす配置は存在しない。

- $L_j=L_l=L_0$ は $\ker\theta$ に含まれる直線で、$v_j\ne0$。
- $I_i,I_k$ は $L_0$ を含む相異なる平面で $u_i u_k\ne0$。
- $G_j+G_l=Y$。

**証明。** $Kh+L_0$ を消す非零行を $\tau$ とする。$\ell V_j,\ell V_l$ はこの平面を消すので、それぞれ $c_j\tau,c_l\tau$ と書ける。$y=B_j z_j+B_l z_l$ と書き、$z=c_jz_j+c_lz_l$ と置く。$s=i,k$ について (1),(3) から
$$
 u_s=\ell A_s y=\tau U_s z,\qquad \theta U_s=u_s\beta .
$$
$I_s$ 上で $\tau,\theta$ はともに $L_0$ を消し、$\theta|_{I_s}\ne0$。よって $\tau|_{I_s}=d_s\theta|_{I_s}$。上式より $1=d_s\beta z$ で $d_i=d_k$。二平面は $H$ を張るので $\tau=d_i\theta$。これは $\tau h=0,\theta h=1$ に反する。□

## 4　4次元への持ち上げ

$H_0=\ker\theta$、$\pi=1-h\theta:H\to H_0$ とする。$\widehat Y=Y\oplus K$、$e=(0,1)$ とし、$y$ を $(y,0)$ と同一視する。
$$
 \widehat A_i=[A_i\ {-u_i x}],\quad
 \widehat B_j=\binom{B_j}{v_j\beta},\qquad
 \widetilde V_j=V_j|_{H_0},\quad
 \widetilde U_i=\pi U_i .
$$
(3) により両方の積から **同じ** $u_i v_j x\beta$ が引かれる。従って
$$
 \widehat A_i\widehat B_j-\widetilde V_j\widetilde U_i
 =\mathbf1_{i=j}D_i.\tag{5}
$$
ここで初めて、左右の追加条件が同じ一つの誤差方向を通ることを使える。

$w_{ij},d_{ij}$ を (5) の第1、第2の積の階数とする。コードの `W,D` である。$D_i$ は可逆な対角ブロック、$d_{ij}$ は整数であり別の記号である。$i\ne j$ なら $w_{ij}=d_{ij}$。対角では $w_{ii}+d_{ii}\ge3$。

- $\widehat A_i$ の階数は $u_i\ne0$ かつ $x\notin H_i$ のときだけ $A_i$ の階数から1増える。$\widehat B_j$ の行についても同様である。$\widetilde V_j,\widetilde U_i$ の階数は $d(L_j+H_0)-d(L_j)$ と $d(I_i+Kh)-1$ である。
- 積の階数は両因子の階数以下で、その和から中間次元を引いた値以上。元の積との階数差は高々1で $u_i v_j=0$ なら零である。
- $h\in I_i$ なら $\pi I_i=I_i\cap H_0=U_i\ker\beta$ なので $d_{ij}=d(V_j U_i\ker\beta)$。$L_j\subset H_0$ なら同じ式の転置版が使える。両方が成立し $u_i v_j\ne0$ なら $d_{ij}=s_{ij}-1$。実際 $I_i=Kh\oplus(I_i\cap H_0)$ で $V_j h\notin V_jH_0$。
- 非零な階数1の摂動 $M-cx\beta$ で、$x$ が $M$ の像の外、かつ $\beta$ が行空間の外なら階数は1増える。一方だけ外なら階数は同じ。これは $M$ を $\operatorname{diag}(I_r,0)$ に行・列変換すれば分かる。$M=V_j U_i$ のとき、$v_j\ne0$ なら $x$ が像に入る条件は第3節の `hit`。$u_i\ne0$ なら行に関してその双対を使う。$M=A_i B_i$ に関しては、$x\notin H_i$ かつ $\beta\notin Z_i$ なら両方外である。

### 4.1　四つの積に対する不等式

$P_i Q_j$ が共通の $m$ 次元空間を通るとし、階数を $r_{ij}$ とする。$i\ne k,j\ne t$ で
$$
 r_{it}+\operatorname{rank}P_k+\operatorname{rank}Q_j
 \le m+r_{ij}+r_{kt}+r_{kj}.\tag{6}
$$
実際、$\operatorname{im}Q_t$ を $\ker P_k$ に入る部分とその補空間に分けると、$r_{it}\le r_{kt}+d(P_i\ker P_k)$。さらに $d(P_i\ker P_k)$ は $r_{ij}+d(\ker P_k)-d(\ker P_k\cap\operatorname{im}Q_j)$ 以下である。これを整理すると (6) になる。$m=4$ と $m=2$ にそれぞれ適用する。

## 5　四角形の補題

**補題。** 以下の3条件を同時に満たす配置は存在しない。

1. $A_i,B_i,V_i,U_i,\widehat A_i,\widehat B_i$ は全て階数2で、$\widetilde V_i,\widetilde U_i$ は全て階数1。
2. $u_i,v_i$ は全て非零。
3. 番号を付け直して $d_{12}=d_{21}=d_{34}=d_{43}=0$。

**証明。** $E_i=\operatorname{im}\widehat B_i$, $N_i=\ker\widehat A_i$ は $\widehat Y$ 内の平面。対角式から $w_{ii}=2$ なので $E_i\oplus N_i=\widehat Y$。3番目の条件から
$$
 N_1=E_2,\quad N_2=E_1,\quad N_3=E_4,\quad N_4=E_3 .
$$
従って $E_1\oplus E_2=E_3\oplus E_4=\widehat Y$。

$i\in\{1,2\},j\in\{3,4\}$ とする。$\widehat A_i E_j$ は階数1以下の $\widetilde V_j$ の像に入る。$\widehat A_i$ は階数2で $E_3+E_4=\widehat Y$ だから両方の像が直線で、しかも独立である。2組の役割を交換しても同じ。よって各 $E_i\cap E_j$ は直線であり、その4本の直和が $\widehat Y$ になる。実際、各 $E_i$ 内の2本は他方の組が補空間どうしなので独立である。

$T_j=\operatorname{im}\widetilde V_j$ と置く。$\widehat A_1,\widehat A_2$ は共通の像 $T_3\oplus T_4$ を持つ。$x\notin T_j$ が全 $j$ で成立する。これは $V_j h=v_j x\ne0$、$V_j$ は階数2、$V_j H_0=T_j$ は階数1であるため。

$P_i=\widehat A_i/u_i$ とする。$P_i e=-x$、$P_i y=(0,1,*)^t$。同じ組の $P_i$ は像が同じで、その平面は $x=e_1$ と第2成分が非零なベクトルを含む。従ってこの平面上では先頭2成分がベクトルを一意に決める。特に
$$
 P_1 e=P_2 e,\quad P_1 y=P_2 y,\qquad
 P_3 e=P_4 e,\quad P_3 y=P_4 y.\tag{7}
$$

各直線 $E_i\cap E_j$ の基底を選び、$e,y$ の対応成分を $e_{ij},y_{ij}$ とする。$P_1$ は $E_2$ を消し、$E_1\cap E_j$ を $T_j$ に同型に送る。$P_2$ の場合は1と2が逆になる。$-x$ は $T_3,T_4$ の両方の成分が非零なので、4個の $e_{ij}$ は全て非零。(7) の最初の2式を $T_j$ 成分ごとに比較すると
$$
 \frac{y_{1j}}{e_{1j}}=\frac{y_{2j}}{e_{2j}}\quad(j=3,4).
$$
残りの2式によって $y_{i3}/e_{i3}=y_{i4}/e_{i4}$ も成立する。これで全ての比が一致し、$y$ は $e$ の定数倍となる。$0\ne y\in Y\oplus0$ と $e=(0,1)$ は独立なので矛盾。□

コード末尾では $\{12,34\},\{13,24\},\{14,23\}$ の3通りを禁止する。これが末尾の3条件である。

## 6　有限判定と再検算

以上の各条件は行列解が存在すれば必ず満たされる。第1、2節により各因子の階数は1か2であり、第3、4節で使う部分空間の和の次元も整数の有限範囲に収まる。第3.2節と第5節で禁止した配置には入らない。そこで必要条件の連言を有限領域のソルバーで検査する。**この連言に整数解がない** ことから、元の行列解も存在しない。ここで定理案の証明が完了する。

### ファイルと実行方法

- `verify_8336_112.py` は条件を構成して実行する。Python 3.9以降と `z3-solver` またはシステムの共有ライブラリ `libz3` を使用する。Python の最適化オプションは付けない。
- `8336_112.smt2` は生成した全条件。Z3 のコマンドライン版なら単独で実行できる。末尾の `check-sat-using qffd` は Z3 用。
- この Markdown の付録にも同一の Python コードを収録する。過去のリポジトリや探索時のデータは不要。

```bash
python verify_8336_112.py
python verify_8336_112.py --test without-square
python verify_8336_112.py --test rank2
python verify_8336_112.py --export rerun.smt2 --write-only
z3 8336_112.smt2
```

|検査|変数|条件|結果|
|---|---:|---:|---|
|全条件|848|20,087|unsat|
|四角形の3条件だけを削除|848|20,084|sat|
|16行列が全て階数2という条件を追加|848|20,103|unsat|

全条件の SMT ファイルの SHA-256 は `1c2db191832b4a1c6c7fec064df3eaf54e00a251539d13f480ad6651cce6cab4`。実行環境は Z3 4.13.3.0。本文の計算は浮動小数点や有限体上の標本に依存しない。

**対照実験の意味。** `sat` になったのは緩めた次元条件である。行列の存在を示す境界例ではない。四角形の補題がこの証明でどこに効いているかを検査するための実験である。全条件については同じ Z3 を用いた再実行であり、第三者の独立証明や別の証明検査器による確認は未実施である。

### 6.1　境界例。可逆3項には $(1,1,2)$ を追加できる

(1) を3番号に限ると、(2) を含めて解がある。前稿第7節の可逆4項の例から第4項を外し、次の追加項を選ぶ。$e_i$ は3次元の標準列、$\epsilon_i$ は2次元の標準列である。
$$
\begin{aligned}
 A_*&=e_1e_2^t,& B_*&=e_2(e_1+e_3)^t,\\
 L&=[e_1\ e_3],& R&=[e_1\ e_2]^t,\\
 Q&=-e_3\epsilon_1^t,& V&=-\epsilon_2 e_3^t.
\end{aligned}
$$
先の3項を、任意の列 $(r,s,t)^t$ に対する値で記す。

|番号|$A_i$|$B_i$|$V_i$|$U_i$|
|---|---|---|---|---|
|1|$(-r,r,-t)^t$|$(r,0,-s)^t$|$(-r,-s,0)^t$|$(t,t,0)^t$|
|2|$(-r,r,s)^t$|$(t,-s,0)^t$|$(-r,s,0)^t$|$(r,-r,0)^t$|
|3|$(0,t-s,0)^t$|$(0,-r,-t)^t$|$(t,0,s)^t$|$(0,s,r+t)^t$|

このとき (1) の非対角6ブロックは零で $\det D_i=2$。追加項との両向きの非対角式は、番号1、2で両辺とも零、番号3でそれぞれ $-e_1\epsilon_1^t$ と $-\epsilon_2(e_1+e_3)^t$ になる。対角は
$$
 E=R A_*B_*L-VQ=\begin{pmatrix}1&1\\-1&0\end{pmatrix},\qquad \det E=1.
$$
従って $C_i=D_i^{-1}$、$C_*=LE^{-1}R$ とすれば階数は $3,3,3,2$ になる。元の符号に戻した欠陥因子の列ブロックは $-U_i C_i$ と $-Q E^{-1}$。行ブロックは $V_i,V$。欠陥の局所行列は階数3である。実際、$V_i$ の縦連結は列階数3、$U_i$ の横連結は行階数3である。

これで、(1),(2) だけから $(1,1,2)$ の追加を排除するには、可逆な $C$ が4個必要だと分かる。ここでいう境界はこの局所式に限る。残りの全項の存在や、局所部分行列そのものの冪等性は主張しない。付録の `check_boundary` は整数だけでこの例を検査する。

## 7　次に残る二つの正規形

前稿と同じく $J=[e_1\ e_2]$ と置き、同じ符号規約で、(1) と次の式が残る。両方で $A_s,B_s,U_s,V_s$ の階数は全て1か2である。これは、追加項の可逆側には前稿第5節を、階数1側には本稿第2節を適用した結果である。

- **$(3,1,2)$** では $B_t J=V_t J$、$A_s[1,1]=0$、$e_2^t U_s=A_s[2,1]e_1^t$。転置すれば $(1,3,2)$ も含む。
- **$(3,3,2)$** では $B_t J=V_t J$、ある可逆 $T$ と階数2の $R,V$ によって $R A_s T=V U_s$、$\det((RT-V)J)\ne0$。

本稿の持ち上げでは $\theta h\ne0$ を使っている。片側が可逆になると同じ分離は直ちには得られず、上の二つには今回の UNSAT 判定を適用していない。

### 7.1　例外点での数え上げ

ここからは前稿第4、5節の例外点の存在と補題3を使う。第6節までの計算機援用の排除はこれらに依存しない。

**命題。** $(3,1,2)$ と $(3,3,2)$ では、先の4本の $U_s$ のうち階数1のものは高々1本。さらに $(3,3,2)$ では、$A_s,B_s,U_s,V_s$ は16本とも階数2であり、左右いずれの例外点でも二組の台の大きさは $(2,2)$ に限られる。

**準備。** $A_*$ が可逆な側で $B_tJ=V_tJ=M_t$ とする。代数閉包上で $0\ne z\in\operatorname{im}J$ を選び、$[B_1z\ \cdots\ B_4z]$ の階数を2とする。これを例外点と呼ぶ。前稿よりこの行列の核は、台が交わらない2本の係数列 $\lambda^1,\lambda^2$ を基底に持つ。台を $S_1,S_2$ とし、
$$
 B'_d=\sum_t\lambda^d_t B_t,\qquad V'_d=\sum_t\lambda^d_t V_t,
 \qquad G'_d=\operatorname{im}B'_d,\quad F'_d=\operatorname{im}V'_d
$$
と置く。$G'_1,G'_2$ は相異なる平面で、$F'_1,F'_2$ は相異なる直線である。$B'_1z=B'_2z=0$。$O=G'_1\cap G'_2$ とする。(1) の線形結合は
$$
 A_s B'_d-V'_d U_s=\lambda^d_s D_s.\tag{8}
$$
$s\in S_1$ なら $A_s$ は $G'_1$ 上で単射で、$A_sG'_2=F'_2$、従って $A_sO=F'_2$。さらに $V'_1 U_s z\ne0$ かつ $V'_2 U_s z=0$ であり $V'_2 U_s\ne0$ だから $U_s$ も階数2である。$s\in S_2$ では逆の関係が成り立つ。台の外では $A_s O\subset F'_1\cap F'_2=0$。

**数え上げ。** 次の集合を置く。
$$
 P_A=\{s:a_s=1\ \text{または}\ q_s=1\},\qquad
 P_B=\{t:b_t=1\ \text{または}\ p_t=1\}.
$$
ここで $a,b,p,q$ は第3節の通り $A,B,V,U$ の階数。$d=4-|S_1|-|S_2|$、$k$ を1要素の台の個数とする。すると
$$
 |P_A|\le d\le k\le \#\{t:p_t=1\}\le |P_B|.\tag{9}
$$
実際 $P_A$ は台の外にあり、台の要素数の合計は少なくとも $k+2(2-k)$。1要素の台 $S_j=\{t\}$ では $V'_j$ が $V_t$ の非零倍なので $p_t=1$。

台の外に $q_i=q_j=1$ となる相異なる2番号があると仮定する。対角式により $A_i B_i,A_j B_j$ は階数2だから $\ker A_i=\ker A_j=O$。すると $A_i B_j$ も階数2である。一方、非対角式では $A_iB_j=V_j U_i$ だから階数は高々1。これで $\#\{s:q_s=1\}\le1$ が従う。

### 7.2　両側が可逆なら階数1は残らない

$(3,3,2)$ では転置双対でも (9) が成立するため
$$
 |P_B|\le\#\{s:q_s=1\}\le |P_A|.
$$
よって全て等号で、共通値は0か1。$P_A$ はちょうど $q_s=1$ の番号、$P_B$ はちょうど $p_t=1$ の番号である。対角式から $a_s=b_s=2$ が全番号で成立する。

**共通値1の排除。** 番号を取り直し $q_1=1,p_2=1$ とできる。実際、$P_A$ は台の外の唯一の番号、$P_B$ は1要素の台の唯一の番号だから両者は異なる。元の側の台は $\{2\},\{3,4\}$、双対の台は $\{1\},\{3,4\}$ となる。

元の側で $B'_1=B_2,V'_1=V_2$ と規格化する。$\ker A_1=O$。$U_1$ は階数1で $V_2 U_1=A_1 B_2\ne0$、かつ $B_2z=0$ なので $U_1 z=0$。従って $B_3 z\in\ker A_1=O$。一方 $A_3O=A_4 O=F'_1$ だから
$$
 A_3B_3 z\in F'_1,\qquad V_3 U_4 z=A_4 B_3 z\in F'_1.\tag{10}
$$

双対の台 $\{3,4\}$ では、ある $\mu_3\mu_4\ne0$ に対し
$$
 A'=\mu_3 A_3+\mu_4 A_4,\qquad U'=\mu_3 U_3+\mu_4 U_4
$$
の階数がそれぞれ2と1になる。$A' B_2=V_2 U'$ は二つの階数2の行列の積なので非零。$B_2 z=0$ から $U'z=0$。従って $U_3 z$ と $U_4 z$ は互いに非零倍である。両者が零でないことは (8) の $d=2$ からも分かる。

(10) から $D_3 z\in F'_1$。しかし (8) の $s=3,d=2$ により $0\ne D_3 z\in F'_2$。異なる2直線に同じ非零ベクトルが入ることはない。これで共通値1は排除された。共通値0では $d=k=0$ なので、左右とも台は $(2,2)$ である。□

**残る組の制約。** 例えば $S_1=\{i,j\}$ なら $V_i,V_j$ は階数2で、非零係数の線形結合が階数1である。従って $\ker V_i=\ker V_j$ または $\operatorname{im}V_i=\operatorname{im}V_j$。実際、定数倍を取り直せば2写像は差の核となる平面で一致する。その上の階数が1なら核が一致し、2なら像が一致する。双対の各組の $U_s$ にも同じ二択が成立する。番号の付け替えを許すと、左右の2組への分け方は $12|34$ と $12|34$、または $12|34$ と $13|24$ の二通りである。ここに残る連続パラメータは未消去である。

## 付録　検算コード全文

```python
#!/usr/bin/env python3
"""Finite dimension certificate for the (1,1,2) extension in 8336.
Python >= 3.9. Requires z3-solver or a system libz3. No input data.
See the accompanying proof for the meaning of each necessary condition.
Run without -O. --export PATH writes a stand-alone SMT-LIB instance.
"""
import argparse
import ctypes
import ctypes.util
from itertools import combinations, permutations, product
from functools import lru_cache
from pathlib import Path
import hashlib
import time

I = range(4)
ij = list(product(I, repeat=2))
off = list(permutations(I, 2))
trip = list(permutations(I, 3))
quad = list(permutations(I, 4))

# The formulas below use only integers 0..3, Booleans and linear arithmetic.
lines = []
def op(w,*args): return '(' + w + ' ' + ' '.join(map(str,args)) + ')'
def add(*args): return op('+',*args)
def sub(a,b): return op('-',a,b)
def co(a): return sub(3,a)
def eq(a,b): return op('=',a,b)
def le(a,b): return op('<=',a,b)
def lt(a,b): return op('<',a,b)
def neg(a): return op('not',a)
def both(*args): return op('and',*args)
def choose(a,x,y): return op('ite',a,x,y)
def given(*args): lines.append(op('assert',op('=>',both(*args[:-1]),args[-1])))
def require(*args): lines.extend(op('assert',a) for a in args)
def forbid(*args): require(neg(both(*args)))
def integer(name,lo=0,hi=3):
    lines.append('(declare-const '+name+' Int)')
    require(le(lo,name),le(name,hi))
    return name
def family(name): return [integer(name+str(i),1,2) for i in I]
def section(title): lines.append('; '+title)

# n(*J) is the dimension of the sum of the subspaces with indices in J.
# If base is given, the first offset elements already occur in that book.
def book(name,sizes,base=None,offset=0):
    def n(*J): return dim(tuple(sorted(set(J))))
    @lru_cache(None)
    def dim(J):
        if base and J[-1]<offset: return base(*J)
        if len(J)==1: return sizes[J[0]-offset]
        d=integer(name+'_'+'_'.join(map(str,J)))
        if len(J)==2:
            i,j=J
            require(le(n(i),d),le(n(j),d),le(d,add(n(i),n(j))))
        else:
            assert len(J)==3
            for k in J:
                i,j=[u for u in J if u!=k]
                require(le(n(i,j),d),le(add(d,n(k)),add(n(i,k),n(j,k))))
        return d
    for k in range(offset,offset+len(sizes)):
        for i in range(k):
            n(i,k)
            for j in range(i):
                for x,y,z in ((i,j,k),(i,k,j),(j,k,i)):
                    require(le(add(n(x,y),n(z)),add(n(x,z),n(y,z))))
    return n

def inc(n,i,j): return eq(n(i,j),n(j))  # ith space inside jth
def same(n,i,j): return both(inc(n,i,j),inc(n,j,i))
def meet(n,i,j): return sub(add(n(i),n(j)),n(i,j))
def flats(n,count):
    # Two subspaces contained in both k and l span at most their intersection.
    for i,j in combinations(range(count),2):
        for k,l in combinations([v for v in range(count) if v not in (i,j)],2):
            given(inc(n,i,k),inc(n,i,l),inc(n,j,k),inc(n,j,l),
                  le(n(i,j),meet(n,k,l)))

def dual(n,name):
    # In the dual problem ker A, im B become ker B^t, im A^t.
    def ix(t): return (t+4)%8 if t<8 else 17-t
    def m(*s): return dim(tuple(sorted(set(s))))
    @lru_cache(None)
    def dim(s):
        if len(s)==1: return co(n(ix(s[0])))
        if len(s)==2: return co(meet(n,ix(s[0]),ix(s[1])))
        d=integer(name+'_'+'_'.join(map(str,s)))
        for k in s:
            i,j=[x for x in s if x!=k]
            require(le(m(i,j),d),le(add(d,m(k)),add(m(i,k),m(j,k))))
        return d
    return m

def swap(n):
    return lambda *s:n(*[(t+4)%8 if t<8 else t for t in s])

section('Basic spaces. The preliminary lemma rules out invertible A,B,U,V.')
a,b,p,q=map(family,('a','b','p','q'))
X=book('X',a+p+[1,2,1])
Z=book('Z',b+q+[1,2,1])  # row spaces, in Z*
Y=book('Y',list(map(co,a))+b+[1,2])
H=book('H',list(map(co,p))+q+[1,2])
Yd,Hd=dual(Y,'Yd'),dual(H,'Hd')
# Indices 8,9 are complementary. In X and Z*, 10 is a line inside 9.
for n in [X,Z,Y,H]:
    require(eq(n(8,9),3))
    flats(n,11 if n in [X,Z] else 10)
for n in [X,Z]:
    require(inc(n,10,9))
    for i in I: require(eq(n(i,i+4),3))
    for i,j,k in combinations(I,3):
        require(eq(n(i,j,k),3),eq(n(i+4,j+4,k+4),3))
for i in I: require(le(3,add(a[i],q[i])),le(3,add(b[i],p[i])))
# u_i, v_i are the non-vanishing flags of the two scalars in the normal form.
u=[integer('u'+str(i),0,1) for i in I]
v=[integer('v'+str(i),0,1) for i in I]
for i in I:
    require(eq(u[i],sub(H(4+i,9),2)),eq(v[i],sub(H(i,8),H(i))))

def img(n,i,*s):
    # image of the sum of the argument spaces, through a map with kernel i
    return sub(n(i,*s),n(i))
R={(i,j):integer('r%d%d'%(i,j)) for i,j in ij}
S={(i,j):integer('s%d%d'%(i,j)) for i,j in ij}
for i,j in ij:
    require(eq(R[i,j],img(Y,i,j+4)),eq(S[i,j],img(H,j,i+4)))
    require(le(R[i,j],a[i]),le(R[i,j],b[j]),le(S[i,j],p[j]),le(S[i,j],q[i]))
    if i==j: require(le(3,add(R[i,i],S[i,i])))
    else: require(eq(R[i,j],S[i,j]))

def orient(N,M,X0,Z0,ev,ew,name):
    # N=Y, M=H or their dual books, X0 is the output book.
    section('Normal form and incidence '+name)
    def A(i,*js): return img(N,i,*[4+j for j in js])
    def V(j,*is_): return img(M,j,*[4+i for i in is_])
    def hit(i,j):
        # V_j h is nonzero and belongs to V_j im U_i.
        return both(eq(ew[j],1),inc3(M,8,j,4+i))
    for i in I:
        r=img(N,i,8)
        require(le(ev[i],r))
        given(eq(ew[i],1),inc(X0,8,4+i))
        given(eq(r,1),le(X0(i,9),add(X0(i),1)))
        given(eq(r,1),eq(ev[i],0),inc(X0,10,i))
        given(eq(ev[i],1),le(2,X0(i,10)))
        # V_i U_i cannot be a line contained in im A_i.
        forbid(hit(i,i),eq(V(i,i),1),inc(X0,8,i))
    for i,j in off:
        require(le(A(i,j),meet(X0,i,j+4)))
        given(hit(i,j),inc(X0,8,i))
        given(eq(A(i,j),X0(i)),inc(X0,8,i),eq(ew[j],1),hit(i,j))
        given(inc(X0,8,i),eq(ew[j],1),lt(0,A(i,j)),
              eq(meet(X0,i,4+j),1),hit(i,j))
        # Does the line A_i y occur in A_i im B_j?
        yes=both(eq(img(N,i,8),1),inc3(N,8,i,j+4))
        given(yes,le(X0(4+j,9),add(1,X0(4+j))))
        given(yes,eq(ev[i],0),inc(X0,10,4+j))
        given(yes,eq(ev[i],1),le(2,X0(4+j,10)))
        forbid(yes,hit(i,j),eq(A(i,j),1))
        given(eq(img(N,i,8),1),eq(ev[i],0),inc(X0,10,4+j),
              neg(yes),lt(A(i,j),meet(X0,i,4+j)))
        # A common kernel of B_i,B_j must map into ker V_j under U_i,
        # and the map V_i U_i is injective on this common kernel.
        require(le(co(Z0(i,j)),sub(M(i,j),M(i))))
        require(le(co(Z0(i+4,j+4)),sub(N(i,j),N(i))))
    for W,P in [(N,X0),(M,swap(X0))]:
        for i,j in off:
            # Project the diagonal identity modulo the opposite image at i.
            given(inc(P,j+4,i+4),
                  le(3,add(P(i+4),sub(W(i,4+i,4+j),W(i,4+j)))))
        for i,j,k in trip:
            d=img(W,i,j+4,k+4)
            require(le(d,P(4+j,4+k)),
                    le(add(d,P(i,4+j)),add(P(i),P(4+j,4+k))))
            given(lt(d,add(img(W,i,4+j),img(W,i,4+k))),
                  lt(P(4+j,4+k),add(P(4+j),P(4+k))))
            # B_j z=B_k z=0 implies U_i z lies in both kernels.
            T=Z0 if W==N else swap(Z0)
            T0=M if W==N else N
            require(le(T(j,i+4),add(T(j,k),meet(T0,j,k))))
    for i,j,k in trip:
        given(hit(i,j),hit(i,k),lt(A(i,j,k),add(A(i,j),A(i,k))))
        given(hit(i,j),eq(ew[k],1),eq(A(i,j,k),A(i,k)),hit(i,k))
        overlap=sub(add(A(i,j),A(i,k)),A(i,j,k))
        given(eq(ew[j],1),eq(ew[k],1),neg(hit(i,j)),
              lt(overlap,meet(X0,4+j,4+k)))
        cross=sub(add(V(j,i),V(j,k)),V(j,i,k))
        given(inc(X0,8,i),inc(X0,8,k),eq(ew[j],1),neg(hit(i,j)),
              lt(cross,meet(X0,i,k)))
    for i,k,j,l in quad:
        # Bound the intersection of all four off-diagonal images.
        left=sub(add(V(j,i),V(j,k)),V(j,i,k))
        right=sub(add(V(l,i),V(l,k)),V(l,i,k))
        low=sub(add(left,right),meet(X0,i,k))
        require(le(low,sub(add(A(i,j),A(i,l)),A(i,j,l))))
        given(eq(ew[j],1),eq(ew[l],1),neg(hit(i,j)),
              lt(low,meet(X0,4+j,4+l)))
        # Common-functional lemma (two indices i,k and complementary j,l).
        forbid(eq(M(j),1),same(M,j,l),eq(ew[j],1),inc(M,j,9),
               inc(M,j,i+4),inc(M,j,k+4),eq(M(i+4),2),eq(M(k+4),2),
               eq(ev[i],1),eq(ev[k],1),eq(M(i+4,k+4),3),eq(N(j+4,l+4),3))

    section('Images restricted to the distinguished hyperplanes '+name)
    # Index 10+j in NR is B_j ker beta, 10+i in MR is U_i ker beta,
    # 11+j in XR is V_j ker theta.
    NR=book(name+'N',[sub(Z0(j,8),1) for j in I],N,10)
    MR=book(name+'M',[sub(Z0(i+4,8),1) for i in I],M,10)
    XR=book(name+'X',[img(M,j,9) for j in I],X0,11)
    for i in I:
        require(inc(NR,i+10,i+4),inc(MR,i+10,i+4),inc(MR,i+10,9),
                inc(XR,i+11,i+4),le(2,XR(i,11+i)))
        given(eq(ew[i],1),eq(XR(i+11,8),X0(4+i)))
        given(eq(ew[i],0),eq(XR(i+11),X0(4+i)))
        given(eq(ev[i],1),eq(add(1,MR(i+10)),M(i+4)))
        require(le(2,add(img(NR,i,10+i),img(MR,i,10+i))))
    for i,j in off:
        r=img(NR,i,10+j)
        require(eq(r,img(MR,j,10+i)),le(r,meet(XR,i,11+j)),
                le(A(i,j),add(r,1)))
        given(lt(r,A(i,j)),both(inc(Z0,8,j),inc(Z0,8,4+i)))
        given(inc3(NR,8,i,10+j),eq(img(N,i,8),1),eq(ev[i],0),inc(XR,10,11+j))
        for k in [t for t in I if t!=i and t!=j]:
            d=img(NR,i,j+10,k+10)
            e=img(MR,j,i+10,k+10)
            require(le(add(d,XR(i,j+11)),add(XR(i),XR(j+11,k+11))),
                    le(add(e,XR(i,j+11)),add(XR(j+11),XR(i,k))),
                    le(add(img(NR,i,j+10,k+4),XR(i,j+11)),add(XR(i),XR(j+11,k+4))))
            given(lt(d,add(r,img(NR,i,k+10))),
                  lt(XR(11+j,11+k),add(XR(11+j),XR(11+k))))
            given(eq(r,XR(11+j)),eq(img(NR,i,k+10),XR(11+k)),eq(d,XR(11+j,11+k)))
            given(eq(r,XR(11+j)),eq(img(MR,j,k+10),r),eq(e,r))
            given(lt(e,add(r,img(MR,j,k+10))),lt(XR(i,k),add(XR(i),XR(k))))
    return MR

def inc3(n,i,j,k): return eq(n(i,j,k),n(j,k))
MR=orient(Y,H,X,Z,u,v,'P')
MD=orient(Yd,Hd,Z,X,v,u,'T')

section('Four-dimensional lift and complementary two-dimensional channel')
def raised(n,x,t):
    return add(n(t),choose(eq(x[t],1),img(n,t,8),0))
aa=[raised(X,u,i) for i in I]
bb=[raised(Z,v,j) for j in I]
pp=[img(H,j,9) for j in I]
qq=[sub(H(i+4,8),1) for i in I]
D={(i,j):integer('d%d%d'%(i,j),0,2) for i,j in ij}
W={(i,j):(D[i,j] if i!=j else integer('w%d'%i)) for i,j in ij}
for i,j in ij:
    d,w=D[i,j],W[i,j]
    active=both(eq(u[i],1),eq(v[j],1))
    for r,t,l,g,m in [(d,S[i,j],qq[i],pp[j],2),(w,R[i,j],aa[i],bb[j],4)]:
        require(le(r,l),le(r,g),le(add(l,g),add(m,r)),
                le(r,add(t,1)),le(t,add(r,1)))
        given(neg(active),eq(r,t))
    given(inc(H,8,4+i),eq(d,img(MR,j,10+i)))
    given(inc(H,j,9),eq(d,img(MD,i,10+j)))
    given(active,inc(H,8,4+i),inc(H,j,9),eq(add(d,1),S[i,j]))
    if i==j:
        require(le(3,add(d,w)))
        given(active,neg(inc(X,8,i)),neg(inc(Z,8,j)),eq(w,add(1,R[i,j])))
    else:
        # Membership in the image and row space of V_j U_i.
        x_in=inc3(H,8,j,4+i)
        beta_in=inc3(Hd,8,i,4+j)
        given(active,neg(x_in),neg(beta_in),eq(d,add(S[i,j],1)))
        given(active,neg(eq(x_in,beta_in)),eq(d,S[i,j]))
        given(active,beta_in,eq(add(1,img(MR,j,10+i)),R[i,j]))
        given(active,x_in,eq(add(1,img(MD,i,10+j)),R[i,j]))

# Subspace bound for products through a common space of dimension m.
for m,r,l,g in [(4,W,aa,bb),(2,D,qq,pp)]:
    for i,k in off:
        for j,t in off:
            require(le(add(r[i,t],l[k],g[j]),add(m,r[i,j],r[k,t],r[k,j])))
section('Exclude the three reciprocal matchings by the square lemma')
for j,k,l in permutations([1,2,3]):
    if k<l:
        forbid(*[eq(r,2) for r in a+b+p+q+aa+bb],
               *[eq(r,1) for r in pp+qq+u+v],
               *[eq(D[i,t],0) for i,t in [(0,j),(j,0),(k,l),(l,k)]])

def run_z3(code):
    # A Z3 executable can also be used on the --export output.
    try:
        import z3
    except ImportError:
        lib=ctypes.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
        def fn(name,result,*types):
            f=getattr(lib,'Z3_'+name)
            f.restype=result
            f.argtypes=types
            return f
        c,s=ctypes.c_void_p,ctypes.c_char_p
        print('Z3',fn('get_full_version',s)().decode(),flush=True)
        config=fn('mk_config',c)()
        ctx=fn('mk_context',c,c)(config)
        try:
            return fn('eval_smtlib2_string',s,c,s)(ctx,code.encode()).decode().strip()
        finally:
            fn('del_context',None,c)(ctx)
            fn('del_config',None,c)(config)
    print('Z3',z3.get_version_string(),flush=True)
    return z3.z3core.Z3_eval_smtlib2_string(z3.main_ctx().ref(),code).strip()

def check_boundary():
    # An actual local example with three invertible C's and one (1,1,2).
    # The first three blocks are taken from the earlier four-block example.
    def mat(*a):
        return [list(a[i:i+3]) for i in range(0,9,3)]
    A=[mat(-1,0,0, 1,0,0, 0,0,-1),mat(-1,0,0, 1,0,0, 0,1,0),
       mat(0,0,0, 0,-1,1, 0,0,0)]
    B=[mat(1,0,0, 0,0,0, 0,-1,0),mat(0,0,1, 0,-1,0, 0,0,0),
       mat(0,0,0, -1,0,0, 0,0,-1)]
    V=[mat(-1,0,0, 0,-1,0, 0,0,0),mat(-1,0,0, 0,1,0, 0,0,0),
       mat(0,0,1, 0,0,0, 0,1,0)]
    U=[mat(0,0,1, 0,0,1, 0,0,0),mat(1,0,0, -1,0,0, 0,0,0),
       mat(0,0,0, 0,1,0, 1,0,1)]
    As=mat(0,1,0, 0,0,0, 0,0,0)
    Bs=mat(0,0,0, 1,0,1, 0,0,0)
    L=[[1,0],[0,0],[0,1]]
    R=[[1,0,0],[0,1,0]]
    Q=[[0,0],[0,0],[-1,0]]
    Vs=[[0,0,0],[0,0,-1]]
    def mul(a,b):
        assert len(a[0])==len(b)
        return [[sum(i*j for i,j in zip(r,c)) for c in zip(*b)] for r in a]
    def diff(a,b):
        return [[i-j for i,j in zip(r,s)] for r,s in zip(a,b)]
    def det(a):
        (x,y,z),(u,v,w),(r,s,t)=a
        return x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)
    for i,j in product(range(3),repeat=2):
        d=diff(mul(A[i],B[j]),mul(V[j],U[i]))
        if i==j: assert det(d)==2
        else: assert d==[[0]*3 for _ in range(3)]
    for i in range(3):
        assert mul(As,mul(B[i],L))==mul(V[i],Q)
        assert mul(R,mul(A[i],Bs))==mul(Vs,U[i])
    delta=diff(mul(mul(R,As),mul(Bs,L)),mul(Vs,Q))
    assert delta==[[1,1],[-1,0]]
    # The stacked V has column rank three. The concatenated U has row rank three.
    assert det([V[0][0],V[0][1],V[2][0]])!=0
    assert det([[U[0][i][2],U[1][i][0],U[2][i][0]] for i in range(3)])!=0
    print('PASS: exact boundary example, 3 invertible blocks plus (1,1,2)')

def main():
    if not __debug__: raise SystemExit('Run without -O')
    check_boundary()
    parser=argparse.ArgumentParser()
    parser.add_argument('--export',type=Path)
    parser.add_argument('--write-only',action='store_true')
    parser.add_argument('--test',choices=['rank2','A1','U1','without-square','all'],default='all')
    cfg=parser.parse_args()
    if cfg.test=='rank2':require(*[eq(w,2) for w in a+b+p+q])
    if cfg.test=='A1':require(eq(a[0],1))
    if cfg.test=='U1':require(eq(q[0],1))
    if cfg.test=='without-square':del lines[-3:]
    code='\n'.join(lines)+'\n(check-sat-using qffd)\n'
    print(cfg.test,code.count('(declare-const'), 'variables,', code.count('(assert'), 'constraints')
    print('sha256',hashlib.sha256(code.encode()).hexdigest(),flush=True)
    if cfg.export:cfg.export.write_text(code,encoding='utf-8')
    if cfg.write_only:return
    start=time.monotonic()
    result=run_z3(code)
    print(result,'seconds',round(time.monotonic()-start,2),flush=True)
    expected='sat' if cfg.test=='without-square' else 'unsat'
    if result!=expected:raise SystemExit('Unexpected solver result')
    if expected=='sat':print('PASS: control relaxation only, not an example of matrices')
    else:print('PASS: inconsistent necessary dimension conditions')

if __name__=='__main__': main()
```
