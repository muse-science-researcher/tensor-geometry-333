# 8336　階数和29で可逆3項と階数2の2項は共存できない

2026年12月25日　Muse 検討用。claim-103、104、106 の続き。標数0の体 $K$ 上の厳密な双線形分解。Laderman の項の保持、係数の整性、対称性は仮定しない。手証明であり、独立査読と Lean 形式化は未実施。新規性は主張しない。

## 結論

**主定理。** 一方向で行列階数の和が29、可逆な行列が3個なら、階数2の行列は高々1個である。可逆3項と階数2の2項の間のブロック等式のみで示せる。特に $r=21,m=5,f=3$ の型 $(16,2,3)$ は存在しない。

- $n_d$ を階数 $d$ の個数、$m=n_2+n_3$、$f=n_3$ とする。$29=r+n_2+2f$ なので、$f=3$ のとき $r\ge22$。
- 可逆3項と階数2の **1項** なら局所式を満たせる。第6節で全16ブロックを検算する例を与える。全体の22項分解を与えるものではない。
- 階数和28の22項分解では、型 $(17,4,1)$ の階数2の4項のうち少なくとも2項で他の両側も階数2以上。型 $(19,0,3)$ では他の両側の可逆行列は各5個以上。第7節と付録に示す。これらの型自体の不存在は主張しない。

|$r=21,m=5$ の型|階数和|余り|判定|
|---|---:|---:|---|
|$(16,5,0)$|26|−1|階数和下界で排除|
|$(16,4,1)$|27|0|claim-104 で排除|
|$(16,3,2)$|28|1|claim-106 で排除|
|$(16,2,3)$|29|2|本稿で排除|
|$(16,1,4)$|30|3|未排除|
|$(16,0,5)$|31|4|未排除|

**証明の見取り図。** claim-106 の交線を、3本のベクトル $B_1 z,B_2 z,B_3 z$ の張る空間と組み合わせる。どの非零 $z$ でもこの次元は2以上、どの平面を入れても全体で3次元になる。追加する階数2項の誤差が直線ならその直線が一意に決まり、誤差が平面ならその項の行列が比例まで決まる。どちらでも2項目を置けない。

## 1　局所式と記号

$X,Y,Z$ は3次元、$A_s:Y\to X, B_s:Z\to Y, C_s:X\to Z$。$c_s=\operatorname{rank}C_s$ として $C_s=L_s R_s$ と幅 $c_s$ で分解する。$L_s$ は単射、$R_s$ は全射。$R_s$ は claim-106 と同じく転置を含めた記号である。

$$
\sum_{i,j,k=1}^3 E_{ij}\otimes E_{jk}\otimes E_{ki}
=\sum_{s=1}^r A_s\otimes B_s\otimes C_s .
$$

claim-103 の恒等式を再掲する。行列 $G,H$ を幅 $c_s$ のブロック
$$
G_s[(h,p,q),d]=(R_s)_{dh}(B_s)_{pq},\qquad
H_s[(i,j,k),d]=(A_s)_{ij}(L_s)_{kd}
$$
の横連結で作れば $GH^t=I_{27}$。従って $D=I-G^tH$ は階数 $\delta=\sum c_s-27$ の冪等行列。$D=VQ$ と幅 $\delta$ で分解して行ブロックを $V_t$、列ブロックを $Q_s$ とすれば
$$
R_t A_s B_t L_s+V_t Q_s=\mathbf1_{s=t} I_{c_s}.\tag{1}
$$
非対角の右辺は長方形の零行列。全体では $QV=I_\delta$ も成立するが、主定理の証明には使わない。

以下、第6節まで $\delta=2$、誤差の空間を $D_0=K^2$ とする。可逆な3項を $s=1,2,3$ とし、そこだけ $L_s=C_s,R_s=I,U_s=Q_s C_s^{-1}$ と選ぶ。可逆項どうしでは
$$
 A_sB_t+V_t U_s=\mathbf1_{s=t}C_s^{-1}.\tag{2}
$$

追加する階数2の項を $i,j$ とする。$P_i=\operatorname{im}L_i$ は $Z$ 内の平面。可逆項との式は
$$
 A_i B_s L_i=-V_s Q_i,\qquad R_i A_s B_i=-V_i U_s.\tag{3}
$$
ここで $Q_i:K^2\to D_0$。添字 $s,t$ は可逆項、$i,j$ は追加項に使う。

転置双対は (1) において $(A,B,L,R,V,Q)$ を $(B^t,A^t,R^t,L^t,Q^t,V^t)$ に取り換える操作である。(2) では $(A,B,V,U)$ が $(B^t,A^t,U^t,V^t)$ に替わる。可逆項の内部基底は取り直してよい。

## 2　可逆3項の分類

以下の記号を使う。
$$
\begin{gathered}
a_s=\operatorname{rank}A_s,\quad b_s=\operatorname{rank}B_s,\quad
p_s=\operatorname{rank}V_s,\quad q_s=\operatorname{rank}U_s,\\
H_s'=\operatorname{im}A_s,\quad G_s'=\operatorname{im}B_s,\quad
F_s=\operatorname{im}V_s,\quad K_s=\ker A_s .
\end{gathered}
$$
プライムは第1節のブロック行列と区別するためである。

### 2.1　3項だけでも $a_s=b_s=2$

(2) の対角式から $H_s'+F_s=X$、$\operatorname{row}B_s+\operatorname{row}U_s=Z^*$。特に $a_s,b_s\ge1$。

仮に $a_s=1$ なら $p_s=q_s=2$。他の2個 $t,j$ で、$U_s$ の全射性より $F_t,F_j\subset H_s'$。従って $a_t,b_t,a_j,b_j\ge2$。$A_tB_j$ は非零なので $F_j=H_s'\subset H_t'$。すると $F_t\subset H_t'$ で $a_t=3$ となるが、$\operatorname{rank}A_t B_j=b_j\ge2$ と $p_j\le1$ は矛盾する。双対で $b_s=1$ も消える。

仮に $a_s=3$ なら他の2個 $t,j$ で $p_t=p_j=q_s=b_t=b_j=2$、$\operatorname{row}B_t=\operatorname{row}B_j=\operatorname{row}U_s$。ところが $V_j$ は単射なので $\operatorname{row}U_t=\operatorname{row}(A_tB_j)\subset\operatorname{row}B_t$ となり対角式に反する。双対で $b_s=3$ も消える。

従って $H_s',G_s'$ は平面、$K_s$ と $\ker B_s=Kz_s$ は直線で、非対角の $A_s B_t$ は全て非零。$p_s,q_s\in\{1,2\}$ である。

### 2.2　三場合で尽きる

$s\ne t$ とする。次の事実を繰り返し使う。

1. $p_t=q_s=2$ なら $A_s B_t$ は階数2で $F_t=H_s'$、$\operatorname{row}U_s=\operatorname{row}B_t$。それ以外の非対角積は階数1で $K_s\subset G_t'$。
2. $p_t=1$ または $q_s=2$ なら $F_t\subset H_s'$。常に $F_t\not\subset H_t'$。
3. $p_s=1$ または $q_s=1$ なら $A_s B_s$ は階数2で $K_s\not\subset G_s'$。$q_s=1$ のとき $U_s=k_s f_s$ と非零列・行の積で書くと、$f_s z_s\ne0$ かつ $f_s z_t=0$。前者は対角式を $z_s$ に適用し、後者は $A_s B_t=-V_t k_s f_s\ne0$ を $z_t$ に適用すれば分かる。

$\mathcal P=\{t:p_t=2\},\ \mathcal Q=\{s:q_s=2\}$ とする。$t\in\mathcal P$ のとき $\mathcal Q\setminus\{t\}$ に2個 $s,j$ は入れない。もし入れば $H_s'=H_j'=F_t$ かつ $F_s\subset H_j'$ となり、$F_s\not\subset H_s'$ に反する。双対の制約もある。

従って次の三場合で尽きる。番号変更と双対を許す。

|場合|条件|検算コードでの型|
|---|---|---|
|I|全 $q_s=1$|000, 001, 011, 111|
|II|$\mathcal P=\mathcal Q=\{3\}$|003|
|III|$q_1=p_2=2$、$p_3=q_3=1$|012, 013, 033|

片方が空なら I。両方非空で異なる $s\in\mathcal Q,t\in\mathcal P$ を取れないとき II。取れるときは上の制約で残りの番号は両集合の外にあり III となる。コードの数字は $\mathbf1_{p=2}+2\mathbf1_{q=2}$ を並べ替えたもの。これらの実現可能性を仮定しない。

## 3　交線を使った三つの補題

示したいのは次の三式である。

$$
\sum_s F_s=X.\tag{4}
$$

$$
\dim\langle B_1z,B_2z,B_3z\rangle\ge2\qquad(0\ne z\in Z).\tag{5}
$$

$$
\sum_s B_s P=Y\qquad(P\subset Z,\ \dim P=2).\tag{6}
$$

### I　反対角配置

全ての $q_s=1$ なので、$s\ne t$ で $f_s z_t=0$、また $f_s z_s\ne0$。従って $z_1,z_2,z_3$ は基底。また $K_s$ は自分の $G_s'$ に含まれず、他の二つの平面に含まれる。生成元 $w_s$ を取ればこれも基底で $G_s'=\langle w_t:t\ne s\rangle$。

$s,t,k$ が全て異なるとき $A_k B_s z_t=-V_s k_k f_k z_t=0$ なので
$$
B_s z_s=0,\qquad B_s z_t\in K^\times w_k.\tag{7}
$$
従って $z$ の第 $j$ 成分が非零なら、$s\ne j$ の2本は $w_j$ を消した商で独立になる。これで (5)。また $P$ が $z_s$ を含まなければ $B_sP=G_s'$。こうした $s$ が2個あれば (6) は明らか。1個だけなら他の2本が $P$ の基底で、(7) から $w_s$ も得られる。

(4) は、固定した $s$ に対して $t\ne s$ の二つの $G_t'$ が $Y$ を張り、ゆえに $A_s B_t$ の像の和が $H_s'$ になることから従う。各像は $F_t$ に含まれ、$F_s$ が $H_s'$ を外れる。

### II　同じ番号で $p_3=q_3=2$

$z_1,z_2,z_3$ は $f_1,f_2$ の評価から基底になる。全ての非対角積は階数1。$K_1,K_2$ は自分の平面だけを外れるので $G_1'\ne G_2'$、$K_3=G_1'\cap G_2'$。さらに $K_1$ と $K_2$ が $G_3'$ を張り、3本の $K_s$ は独立である。$F_1,F_2$ は相異なる直線で $H_3'$ を張り、$F_3$ がそこを外れるので (4)。

$w_s$ を $K_s$ の生成元とする。$q_1=q_2=1$ より $B_1 z_3,B_3 z_1$ は $K_2$ の非零元、$B_2 z_3,B_3 z_2$ は $K_1$ の非零元。$B_1 z_2,B_2 z_1$ は各々 $w_3$ 成分が非零である。例えば $B_1 z_2$ は $B_1 z_3$ と独立な $G_1'$ の元だからである。

$z$ が基底の1本に比例するとき (5) は上の表示から従う。そうでないとき3本の像は全て非零で、3平面の共通部分が零なので同一直線上にはない。(6) は I と同様、$P$ が基底2本の張る平面のときのみ確認すればよい。$P=\langle z_1,z_2\rangle$ なら $G_3'$ と $B_1 z_2$、$P=\langle z_1,z_3\rangle$ なら $G_2'$ と $B_1 z_3$、$P=\langle z_2,z_3\rangle$ なら $G_1'$ と $B_2 z_3$ が $Y$ を張る。

### III　異なる番号で $q_1=p_2=2$

$F_2=H_1'$、$\operatorname{row}U_1=\operatorname{row}B_2$。$F_1$ は $H_1'$ を外れるので (4)。$U_1 z_1\ne0$、$U_1 z_2=0$ から $z_1,z_2$ は独立。$f_3$ が両方を消し $z_3$ を消さないので3本は基底である。

**交線の確定。** $K_3\subset G_1',G_2'$ かつ $K_3\not\subset G_3'$。$G_1'=G_2'$ を仮定し、$q_2$ の値で分ける。

- $q_2=1$ なら $A_2 B_2$ は階数2、$A_2 B_1$ は階数1。これは $A_2 G_1'=A_2 G_2'$ に反する。
- $q_2=2$ なら $F_1\subset H_2'$。また $F_3$ は $H_1',H_2'$ の両方に入り、$F_2=H_1'\not\subset H_2'$ より $H_1'\cap H_2'=F_3$。仮定から $A_3 B_1,A_3 B_2$ は同じ非零の像を持ち、それは $F_1\cap F_2\subset F_3$ に入る。しかし $F_3$ は $H_3'$ を外れる直線である。

よって $G_1'\cap G_2'=K_3$。この直線が claim-106 の交線に対応する。

$B_1 z_2,B_2 z_1$ は $f_3$ の消滅により $K_3$ の非零元である。$B_1 z_3,B_2 z_3$ は各々 $K_3$ の外にある。これは $B_1$ が $z_2,z_3$ を独立な2本に送り、$B_2$ も $z_1,z_3$ を独立な2本に送るためである。従って基底の各点で (5) が成立する。他の点では3本とも非零で、3平面の共通部分が零なので (5) が従う。(6) は II と同じ三つの組で従う。特に $B_1 z_2$ は $G_3'$ の外、$B_1 z_3$ は $G_2'$ の外、$B_2 z_3$ は $G_1'$ の外である。□

## 4　階数2の項は2個目で衝突する

$Q_i$ は零ではない。もし零なら (3),(6) から $A_i=0$ となり対角式に反する。従って階数は1か2。

### 4.1　$Q_i$ の階数が1のとき

$0\ne x\in\ker Q_i$ に対し (3) より $A_i B_s L_i x=0$。式 (5) から $\operatorname{rank}A_i\le1$、対角式から等号である。$\operatorname{im}Q_i=Kh$ とすると (3),(6) より
$$
\operatorname{im} A_i=\langle V_1 h,V_2 h,V_3 h\rangle=:E_h,\qquad \dim E_h=1.
$$
このような $Kh$ は高々一本。独立な $h,h'$ に対して成立すれば $\sum F_s\subset E_h+E_{h'}$ となり (4) に反する。

二つの追加項 $i,j$ がともにこの場合なら、$Kh$ も $E_h$ も共通である。$j$ の対角式 $R_j A_j B_j L_j+V_j Q_j=I_2$ より、$R_j E_h$ と $V_j(Kh)$ は異なる2直線。ところが
$$
R_j A_i B_j L_i=-V_j Q_i
$$
の左辺は前者に入り、右辺は後者を張る。矛盾する。

### 4.2　$Q_i$ が可逆なとき

$T_i=L_i Q_i^{-1}:D_0\to Z$ と置く。(3) は
$$
 A_i B_s T_i=-V_s.\tag{8}
$$
(4) より $A_i$ は可逆。従って全ての $h\ne0$ に対し $\dim E_h\ge2$ である。これは (5) を $T_i h$ に使えばよい。従って 4.1 の項との混在も不可能。

あとは $Q_i,Q_j$ がともに可逆な場合である。$M=A_j^{-1}A_i$ とすれば
$$
 M B_s T_i=B_s T_j\qquad(s=1,2,3).\tag{9}
$$

**まず $P_i=P_j$ を示す。**

- II では $p_1=p_2=1$。式 (8) より $B_1,B_2$ は $P_i$ 上で階数1だから、$P_i=\langle z_1,z_2\rangle$。$P_j$ も同じ。
- III では $F_3\subset F_2$、$p_2=2$。式 (8) より $B_3 P_i\subset B_2 P_i=G_2'$。$G_2'$ と $G_3'$ は異なる平面なので $B_3^{-1}(G_2')$ は2次元で、$P_i$ はこの平面に一致する。$P_j$ も同じ。
- I では (7) を使う。各 $k$ について $P_i$ と $\langle z_s:s\ne k\rangle$ の交わりに非零ベクトル $z=T_i h$ を取る。$s\ne k$ の2本の $B_s z$ は $K w_k$ に入り、少なくとも一方は非零。(9) より対応する $B_s T_j h$ の2本は従属である。$T_j h$ の第 $k$ 成分が非零ならこの2本は独立になるから、同成分は零。従って $M$ は $K w_k$ を保つ。全ての $k$ でこれが成立し、$M=\operatorname{diag}(d_1,d_2,d_3)$。任意の $z=T_i h,z'=T_j h$ で、相異なる $s,t,k$ に対し (7),(9) の第 $k$ 成分から $z'_t=d_k z_t$。固定した $t$ で $z_t$ が恒等的に零でなければ、残り2個の $d_k$ は等しい。そのような $t$ が少なくとも2個あるので $M$ はスカラー。よって $T_j$ は $T_i$ の同じスカラー倍である。ここでは $\bigcap\ker B_s=0$ を用いた。

**共通平面での一意性。** $P_i=P_j=P$ として $S=T_j T_i^{-1}:P\to P$ を考える。必要なら代数閉体に係数拡大し、固有ベクトル $z\ne0$、固有値 $\lambda$ を取る。式 (9) より $(M-\lambda I)B_s z=0$。従って (5) から $\operatorname{rank}(M-\lambda I)\le1$。一方、任意の $x\in P$ について
$$
 B_s(S-\lambda I)x=(M-\lambda I)B_s x.
$$
もし $(S-\lambda I)x\ne0$ なら、左辺3本の張る次元は (5) より2以上。右辺は1次元以下で矛盾。従って $S=\lambda I$、(6) より $M=\lambda I$。この議論はジョルダン型も含む。式 (4)〜(6) は上の証明を拡大体でそのまま適用できる。

すると $A_i=\lambda A_j, T_j=\lambda T_i$。非対角と対角の式 (1) に右からそれぞれ $Q_i^{-1},Q_j^{-1}$ を掛けると
$$
0=R_j A_i B_j T_i+V_j=R_j A_j B_j T_j+V_j=Q_j^{-1}.
$$
矛盾。以上で主定理が従う。□

## 5　他の方向にも残る条件

可逆3項の $A_s,B_s$ はいずれも階数2。追加する階数2の項が1個だけなら、上で選んだ向きでは $A_i$ は階数1または3に限られる。場合 I は双対を取って向きを選んだ可能性があり、元の記号では $A_i,B_i$ の少なくとも一方の階数が1または3になる。これらは必要条件であり、全体の分解の存在は示さない。

## 6　境界例　可逆3項と階数2の1項

標準基底を $e_s$ とし、次の3本の列 $k_s$ と行 $\ell_s$ を使う。
$$
(k_1,k_2,k_3)=\begin{pmatrix}1&1&1\\1&2&1\end{pmatrix},
\qquad
\begin{pmatrix}\ell_1\\\ell_2\\\ell_3\end{pmatrix}
=\begin{pmatrix}0&1\\1&0\\1&0\end{pmatrix}.
$$
可逆項では $U_s=k_s e_s^t, V_s=e_s\ell_s$。$A_s e_s=B_s e_s=0$ とし、相異なる $s,t,k$ に対し
$$
 B_s e_t=e_k,\qquad A_s e_k=-(\ell_t k_s)e_t.
$$
$C_s=(A_s B_s+V_s U_s)^{-1}$ は可逆な対角行列。$L_s=C_s,R_s=I,Q_s=U_s C_s$ とする。

第4項を
$$
\begin{aligned}
 A_4&=e_1(e_2+e_3)^t,& B_4&=(e_1+e_3)e_2^t,\\
 L_0&=(e_2,e_3),&R_4&=\begin{pmatrix}e_1^t\\ e_3^t\end{pmatrix},\\
 V_4&=\begin{pmatrix}2\\1\end{pmatrix}(-1,1),&
 Q_0&=\begin{pmatrix}0\\1\end{pmatrix}(-1,-1)
\end{aligned}
$$
で準備する。$T=R_4 A_4 B_4 L_0+V_4 Q_0=\begin{pmatrix}-1&-2\\-1&-1\end{pmatrix}$ と置き、$L_4=L_0 T^{-1},Q_4=Q_0 T^{-1},C_4=L_4 R_4$ とする。これで対角は $I_2$、非対角は全て零になる。

同梱コードは順序付き全16ブロック、$C$ 側の階数 $(3,3,3,2)$、局所 $VQ$ の階数2を厳密に検査する。4項だけを取り出した $QV$ は $\begin{pmatrix}2&1\\2&2\end{pmatrix}$。全体の $QV=I_2$ をこの部分集合に課していない。この例の意味は、主定理の「高々1個」が局所ブロック式だけを用いる限り鋭いということである。

## 7　階数和28の22項分解への副産物

ここから $\delta=1$。$V_i=v_i$ は列、$Q_i=u_i$ は行である。可逆項では $V_s=e_s,U_s=f_s$ とも書く。

### 7.1　型 $(17,4,1)$

可逆項を $s$ とすると **$e_s\ne0$ かつ $f_s\ne0$**。また $c_i=2$ の4項のうち、$A_i$ が階数1のものは高々1個、$B_i$ が階数1のものも高々1個である。従って少なくとも2項は両側とも階数2以上になる。

まず $a_i=1$ なら、(1) の対角式から $u_i,v_i$ はともに非零で、$R_i\operatorname{im}A_i$ と $K v_i$ は異なる直線。異なる階数2項 $i,j$ で $a_i=a_j=1$ なら、$R_j A_i B_j L_i=-v_j u_i$ から $R_j\operatorname{im} A_i=K v_j$。

$e_s=0$ なら (2) から $B_s$ が可逆で、$A_i B_s L_i=0$ より4項全てで $a_i=1$。上の条件は各 $j$ について、平面 $R_j^{-1}(K v_j)$ が自分以外の3直線 $\operatorname{im} A_i$ を含み、自分の直線だけを外すことを意味する。4本の生成元が独立になり不可能。よって $e_s\ne0$。このとき $a_i=1$ なら (3) と $u_i\ne0$ より $\operatorname{im} A_i=K e_s$ である。同じ直線が2回出ることは上の条件に反する。双対で $f_s$ と $B_i$ 側も従う。□

さらに $B_s$ が可逆なら全4項で $a_i\le2$。$A_i B_s L_i$ の階数が高々1だからである。従ってこのとき少なくとも3個の $A_i$ は階数2。$A_s$ が可逆なら $B_i$ 側にも同様の結論がある。

### 7.2　型 $(19,0,3)$

**補助定理。** $C$ 側が $(19,0,3)$ なら、他の両側は各々
$$
(n_1,n_2,n_3)=(19-h,3,h),\qquad h\ge5,\qquad \sum\operatorname{rank}=25+2h\ge35.
$$
両側の $h$ が等しいとは仮定しない。claim-103 の $h\ge2$ を強める。証明には19個の階数1項を含む全体の恒等式を使う。詳細は付録。

## 付録　$(19,0,3)$ で他側の可逆4個以下を排除する手証明

### A　可逆3項と19項の記法

可逆3項では誤差が1次元なので (2) は $A_sB_t+e_t f_s=\mathbf1_{s=t}C_s^{-1}$。対角式と非対角式から $a_s=b_s=2$。$e_s$ は自分の $\operatorname{im} A_s$ だけを外れ、$f_s$ は自分の $\operatorname{row}B_s$ だけを外れる。両方とも基底になる。$z_s=C_s e_s$ とすれば $f_s z_t=\mathbf1_{s=t}$、$\ker B_s=K z_s$。実際 $A_s B_s C_s=I-e_s f_s C_s$ は階数2なので $f_s C_s e_s=1$、また $A_s$ は $\operatorname{im} B_s$ 上で単射である。

第3節 I と同じく $X,Y,Z$ の基底を $e_s, w_s\in\ker A_s\setminus\{0\},z_s$ と取れる。相異なる $s,j,k$ について、ある非零数 $b_{js}$ で
$$
 B_s z_k=b_{js}w_j,\qquad A_k w_j=-e_s/b_{js}.
$$
各行列のそれ以外の成分は零。$N=(b_{js})$ は対角を零で補った3次行列とする。

残り19項の添字は $i$ とし $L_i=x_i$、$R_i=y_i^t$、$u_i,v_i$ はスカラーとする。以下、ベクトルは上の基底による座標。$x,y$ に対し
$$
 B(x)=[B_1x,B_2x,B_3x],\qquad
 A(y)=\begin{pmatrix}y^t A_1\\y^t A_2\\y^t A_3\end{pmatrix}.
$$
式 (3) は $A_i B(x_i)=-u_i I$、$A(y_i) B_i=-v_i I$。非零の $x,y$ で両行列は階数2以上である。例えば $x_k\ne0$ なら $k$ 番以外の2列を第 $k$ 座標を捨てて見ると独立。従って $A_i$ の階数は $u_i=0$ のとき1、それ以外は3。$B_i$ でも $v_i$ に対して同様である。

$QV=1$ のうち可逆3項が各1を寄与するので $\sum_i u_i v_i=-2$。従って両者が非零の項が存在する。$D_x=\operatorname{diag}(x_1,x_2,x_3)$、$\pi(x)=x_1x_2x_3$ と書くと
$$
 B(x)=\pi(x)D_x^{-1}ND_x^{-1},\qquad \det B(x)=\pi(x)\det N.
$$
第1式は全座標が非零のときに使い、第2式は多項式として常に成立する。よって $\det N\ne0$。$u_i\ne0$ なら $x_i$ の全成分は非零で
$$
 A_i=-\frac{u_i}{\pi(x_i)}D_{x_i} N^{-1}D_{x_i}.\tag{8A}
$$
対角の3成分は全て非零。逆に $u_i=0$ なら $x_i$ の成分の少なくとも一つが零であり、$A_i$ は少なくとも一つの対角成分が零。実際、$x_k=0$ なら $B(x)$ の列空間は第 $k$ 座標軸を含み、$A_i$ はこの軸を消す。

### B　4個なら4本の符号ベクトルが強制される

$J=\{i:v_i\ne0\}$ とし、まず $h_B=|J|$ を下から抑える。第1節の横連結行列 $H$ に対して $HD=0$ より $HV=0$。すなわち
$$
 \sum_{s=1}^3 A_s\otimes z_s+\sum_{i\in J} v_i A_i\otimes x_i=0.\tag{9A}
$$
$z_s$ は基底なので $\mathcal W=\langle A_1,A_2,A_3\rangle$ は $\langle A_i:i\in J\rangle$ に含まれる。$\mathcal W$ は対角が零の3次元空間で、非零元は全て階数2以上。各非零係数に対応する主2次小行列式が非零だからである。$J$ の中に (8A) の項があるので $h_B\ge4$。

以下 $h_B=4$ と仮定する。$\langle A_i:i\in J\rangle$ はちょうど4次元で、対角を取る写像の像は全成分非零のベクトルが張る直線、核は $\mathcal W$。従って $J$ で $u_i=0$ は不可能である。対角成分の一つが零なら全対角が零になり、階数1の行列が $\mathcal W$ に入ってしまう。

(8A) から $x_i$ の3成分の平方の比は $J$ 上で共通。従って各 $x_i$ は、固定した全成分非零のベクトルに符号を掛けたものに比例する。射影的に4通りで、同じ点なら $A_i$ も比例するので4通り全てが現れる。

**基底の規格化。** (8A) の行列は固定した $N^{-1}$ の左右に同じ対角行列を掛けた形である。従って任意の $j\ne k$ について、成分 $(j,k),(k,j)$ の比は $i\in J$ の全 $A_i$ で共通であり、その線形条件は $\mathcal W$ でも成立する。添字 $s$ を残りの番号とすると $A_s$ の該当成分は $-1/b_{kj},-1/b_{jk}$。これと $N^{-1}$ の余因子を比較すると
$$
 b_{12}b_{23}b_{31}=b_{13}b_{32}b_{21}.\tag{10A}
$$
すなわち非対角の $b_{js}$ を $r_j/\gamma_s$ と書ける。実際、二部グラフの非対角6辺は一つの6閉路で、5辺に沿って比を決めたとき最後の辺の整合条件が (10A) である。

$J$ の1点の座標を $(t_1,t_2,t_3)$ と取る。基底 $z_s,e_s,w_j$ をそれぞれ $t_s z_s,\gamma_s t_s e_s,(t_1t_2t_3)r_j w_j$ に替え、可逆項の $B_s,A_s,C_s$ をそれぞれ $\gamma_s t_s,1/t_s,1/\gamma_s$ 倍する。3因子の倍率の積は1で、(2),(3) の形を保ち、$b_{js}$ は全て1になる。実際、相異なる $s,j,k$ で新係数は $(\gamma_s t_s)t_k b_{js}/((t_1t_2t_3)r_j)=1$ となる。

従って $B_s$ は第 $s$ 軸を消して残り2座標を交換し、$A_s=-B_s$。$N^{-1}=H_0=\mathbf1\mathbf1^t/2-I$。$J$ の $x_i$ は射影的に
$$
 \mathcal S=\{(1,\pm1,\pm1)^t\}
$$
の4点である。任意の3本が独立である。

### C　残り15項に対する6方向の制約

添字 $i\notin J$ は以下すべて可逆3項を除いた19項の中から取る。$v_i=0$ なので $B_i=r_i d_i^t$ と階数1に書く。$A(y_i)r_i=0$ から、$y_i$ は1座標または2座標に支持を持つ。1座標のとき $r_i$ は同じ軸で、2座標のとき $r_i$ は一方の符号を反転したものに比例する。これは異なる2座標の全てで $y_j r_k+y_k r_j=0$ となるため。

$j\in J$ との非対角式は
$$
 (y_i^t A_j r_i)(d_i^t x_j)=0.
$$
$A_j$ は符号ベクトルによる (8A) の形。1座標支持なら第1因子は常に非零。2座標支持なら第1因子は、零でない倍率を除き、その2成分の平方の差である。いずれも消えなければ $d_i$ が4本の $x_j$ を全て消す。従って、標準座標ベクトルを $\epsilon_a$ として、$y_i,r_i$ はそれぞれ
$$
 y=\epsilon_a+\sigma\epsilon_b,\qquad
 r=\epsilon_a-\sigma\epsilon_b\qquad(a<b,\ \sigma=\pm1)\tag{11A}
$$
に比例する。倍率は $d_i$ などに吸収する。

6枚の $M_l=yr^t$ は、対角のトレース零部分と交代行列の和 $W_0$ を張る。実際、同じ組の符号2個を足すと対角差、引くと交代成分になる。$\dim W_0=5$ で、唯一の一次関係の係数は全て非零である。

ここで第1節の $G_i$ は $M_l\otimes d_i$ と同一視でき、$H_j$ は $A_j\otimes x_j$ となる。行列のペアリングは成分ごとの積の和。$i\notin J$ なら $v_i=0$ なので
$$
 \langle M_{l(i)},A_j\rangle d_i^t x_j=\mathbf1_{i=j}
 \quad(i,j\notin J).\tag{12A}
$$
よって15本の $G_i$ は $W_0\otimes K^3$ の基底になり、対応する $H_j$ の制限はその双対基底になる。

**六つのうちちょうど二つ。** 各 $l$ について、そこに属する $d_i$ の張る空間を $D_l$ とし、消滅空間を $Z_l=D_l^\perp$ とする。各組の $d_i$ は独立なので $\sum_l\dim Z_l=18-15=3$。さらに $\bigcap D_l=0$。共通の非零元があれば、6枚の $M_l$ の関係式にそれを掛けて基底の従属を得るからである。従って $\sum Z_l=K^3$ であり、これは直和である。

$j\notin J$ を固定する。$\langle M_{l(j)},A_j\rangle\ne0$。6枚の一次関係から、他の少なくとも1個の $l$ でも非零になる。そのような $l$ では (12A) により $x_j\in Z_l$。直和性よりそのような他の $l$ は高々1個。従って **6個の値のうち非零はちょうど2個** である。

### D　4個の仮定との矛盾

$j\notin J$ で $u_j\ne0$ なら (8A) により $A_j$ は対称行列である。すると $\langle M_l,A_j\rangle$ は対角成分の差で、各組の両符号で一致する。3個の対角値の差がちょうど1組だけ非零になることはない。これは非零がちょうど2個という結果に反する。従って $u_j=0$ が残り15項の全てで成立する。これで $h_A=4$ でもあり、両側で同じ4項が可逆である。

$GD^t=0$ より $GQ^t=0$。可逆3項では $u_s^t=C_s^t f_s^t$ が第 $s$ 座標ベクトルなので、(9A) と同様に、$J$ の4個の $B_i$ の張る空間が可逆3項の $B_s$ を含む。既に $A(y)=-B(y)$ なので
$$
 B_i=\frac{v_i}{\pi(y_i)}D_{y_i} H_0 D_{y_i}\qquad(i\in J).
$$
B節と同じ対角の議論から、$y_i$ は射影的にある全成分非零の $d=(d_1,d_2,d_3)^t$ に成分ごとに4通りの符号を掛けたものである。従って任意の3本が独立。

$j\notin J$ では $A_j=a_j\ell_j^t$。C節の双対を $\ell_j^t B(x_j)=0$ と $y_i^t A_j B_i x_j=0$（$i\in J$）に使う。1座標支持は不可能で、$x_j$ は2座標 $a,b$ に支持を持ち、$\ell_j$ は一方の符号を反転したものに比例する。さらに
$$
 d_a^2(x_j)_a^2=d_b^2(x_j)_b^2.\tag{13A}
$$
実際、これが違うと全 $i\in J$ で $\ell_j^t B_i x_j\ne0$ となり、$a_j$ が4本の $y_i$ に消される。

一方 $\langle M_l,A_j\rangle=(y^t a_j)(\ell_j^t r)$ はちょうど4個で零である。(11A) の6本の $y$ はどの4本も3次元を張る。4本のうち同じ組の両符号が必ずあり、他の組が残りの座標を補う。従って $y^t a_j$ が消せるのは高々3個。少なくとも1本で $\ell_j^t r=0$ となり、支持が2座標であることから $(x_j)_a^2=(x_j)_b^2$。式 (13A) より $d_a^2=d_b^2$。

15本の $x_j$ は $K^3$ を張る。そうでなければ (12A) の双対基底が $W_0^*\otimes K^3$ を張れない。従って少なくとも2種類の座標対が使われ、$d_1^2=d_2^2=d_3^2$ となる。

最後に $i,j\in J$、$i\ne j$ とし $t$ を $x_j,y_i$ の成分ごとの積とする。非対角式 $y_i^t A_j B_i x_j=-v_i u_j$ に両逆行列の表示を代入すると
$$
 t^t H_0 D_t H_0 t=\pi(t)
 \quad\Longleftrightarrow\quad
 \prod_{a=1}^3(t_1+t_2+t_3-2t_a)=0.
$$
同値性は左辺の差の $-4$ 倍が右の積であることによる。しかし $t$ は全成分が同じ非零数の符号違い。符号付きの3数の和は標数0では零にならない。これが矛盾である。

ゆえに $h_B\ge5$。転置双対により $h_A\ge5$ も成立する。□

## 検算の範囲と再現

同梱の verify_defect_two.py を Python 3 と SymPy で実行する。

~~~sh
python verify_defect_two.py
~~~

- $p_s,q_s$ の64通りから第2節の必要条件を課し、置換・双対を除いた8型を検査する。
- 第6節の局所例の16ブロック、階数、個数表を厳密に検査する。
- 付録の行列式、逆行列の余因子比、最後の3次式、符号4点と6方向の独立性を記号計算または整数で検査する。

コードは証明中の恒等式と具体例の検算用。一般の分解の全探索や形式証明は行わない。主定理は第1〜4節だけで成立し、付録の結論には依存しない。

## 検算コード全文

下の内容を verify_defect_two.py として保存し、最適化オプションを付けずに実行する。

~~~python
"""Checks for 8336_defect_two.md. Run python verify_defect_two.py with SymPy.
All computations are exact. The universal exclusions are proved in the note.
"""
from itertools import product, permutations, combinations
import sympy as sp

M = sp.Matrix
I = sp.eye(3)
e = [I[:, i] for i in range(3)]
idx = range(3)


def patterns():
    # An entry 0,1,2,3 records (p==2)+2*(q==2).
    def canonical(w):
        opposite = tuple((d % 2)*2 + d//2 for d in w)
        return min(tuple(sorted(w)), tuple(sorted(opposite)))
    keep = set()
    for w in product(range(4), repeat=3):
        P = {i for i, b in enumerate(w) if b & 1}
        Q = {i for i, b in enumerate(w) if b & 2}
        if any(len(Q-{t}) > 1 for t in P):
            continue
        if any(len(P-{s}) > 1 for s in Q):
            continue
        if not P or not Q:
            kind = 'I'
        elif len(P) == 1 and P == Q:
            kind = 'II'
        else:
            kind = 'III'
            assert any(s in Q and t in P and k not in (P | Q)
                       for s, t, k in permutations(idx))
        keep.add((canonical(w), kind))
    assert len(keep) == 8
    print('Necessary patterns up to duality/permutation:', sorted(keep))


def check_blocks(items, delta):
    # Each tuple holds A,B,L,R,V,Q. Check the actual blocks, before any
    # cancellation of L on the right. Rows indexed by t, columns by s.
    assert all(L.rank() == R.rank() == L.cols == R.rows
               and A.rank() and B.rank() for A,B,L,R,V,Q in items)
    for s,t in product(range(len(items)), repeat=2):
        A, _, L, _, _, Q = items[s]
        _, B, _, R, V, _ = items[t]
        rhs = sp.eye(L.cols) if s == t else sp.zeros(R.rows, L.cols)
        assert R*A*B*L + V*Q == rhs, (s, t)
    V = M.vstack(*(i[4] for i in items))
    Q = M.hstack(*(i[5] for i in items))
    assert (V*Q).rank() == delta
    return Q*V


def boundary():
    k = [M([1,1]), M([1,2]), M([1,1])]
    ell = [M([[0,1]]), M([[1,0]]), M([[1,0]])]
    items = []
    for s in idx:
        A, B = sp.zeros(3), sp.zeros(3)
        for t,r in permutations([i for i in idx if i != s]):
            A[t,r] = -(ell[t]*k[s])[0]
            B[r,t] = 1
        U = k[s]*e[s].T
        V = e[s]*ell[s]
        C = (A*B + V*U).inv()
        items.append((A,B,C,I,V,U*C))
    A = e[0]*(e[1]+e[2]).T
    B = (e[0]+e[2])*e[1].T
    L0 = I[:,1:3]
    R = M.vstack(e[0].T, e[2].T)
    V = M([2,1])*M([[-1,1]])
    Q0 = M([0,1])*M([[-1,-1]])
    T = R*A*B*L0 + V*Q0
    assert T == M([[-1,-2],[-1,-1]])
    items.append((A,B,L0*T.inv(),R,V,Q0*T.inv()))
    assert [(x[2]*x[3]).rank() for x in items] == [3,3,3,2]
    result = check_blocks(items, 2)
    print('Boundary: 16/16 ordered blocks, local rank 2, local QV =',result)
    # This is a proper principal block, not the entire defect.
    assert result != sp.eye(2)


def check_profile():
    rows = [(16,5-f,f,21+5+f,21+5+f-27) for f in range(6)]
    assert rows[3] == (16,2,3,29,2)
    print('r=21 m=5 (n1,n2,n3,sum,delta):',rows)
    # rank sum 29, exactly three full matrices and at most one rank-2.
    assert [(29-n2-6,n2) for n2 in range(2)] == [(23,0),(22,1)]


def zero(m):
    return all(sp.cancel(x) == 0 for x in m)


def symbolic():
    x,y,z = sp.symbols('x y z', nonzero=True)
    a,b,c,d,g,h = sp.symbols('a b c d g h', nonzero=True)
    N = M([[0,a,b],[c,0,d],[g,h,0]])
    D = sp.diag(x,y,z)
    pencil = M([[0,a*z,b*y],[c*z,0,d*x],[g*y,h*x,0]])
    assert zero(pencil - x*y*z*D.inv()*N*D.inv())
    assert sp.expand(pencil.det() - (a*d*g+b*c*h)*x*y*z) == 0
    # Ratio of the two opposite entries for each anchor position.
    for j,k in permutations(idx,2):
        assert sp.expand(N.adjugate()[j,k]*N[k,j] -
                         N.adjugate()[k,j]*N[j,k]) in (a*d*g-b*c*h, b*c*h-a*d*g)
    H = sp.ones(3)/2 - I
    assert H*(sp.ones(3)-I) == I
    v = M([x,y,z])
    assert sp.expand(4*((v.T*H*D*H*v)[0]-x*y*z) +
                     (y+z-x)*(x+z-y)*(x+y-z)) == 0
    print('Pencil, inverse cofactor ratios, signed-sum cubic: PASS')


def sign_geometry():
    signs = [M([1,a,b]) for a,b in product([1,-1],repeat=2)]
    assert all(M.hstack(*p).rank() == 3 for p in combinations(signs,3))
    rays, cols = [], []
    H = sp.ones(3)/2-I
    for i,j in combinations(idx,2):
        for t in [1,-1]:
            w, r = e[i]+t*e[j], e[i]-t*e[j]
            rays.append(w)
            cols.append((w*r.T).reshape(9,1))
            for s in signs:
                D = sp.diag(*s)
                assert (w.T*D*H*D*r)[0] == 0
    G = M.hstack(*cols)
    assert G.rank() == 5
    assert all(G[:,list(h)].rank() == 5 for h in combinations(range(6),5))
    assert all(M.hstack(*p).rank() == 3 for p in combinations(rays,4))
    print('Four signs, six projective lines, dimension 5, single relation: PASS')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    patterns()
    boundary()
    check_profile()
    symbolic()
    sign_geometry()
    print('PASS')
~~~

