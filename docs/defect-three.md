# 8336　余り3の可逆4項に階数2の項を加える条件

2026年12月25日　Muse 検討用。claim-103、104、106、107 の続き。標数0の体上の厳密な双線形分解。保持・整性・対称性は仮定しない。以下は手証明案で、独立査読と形式化は未実施。新規性は主張しない。

## 結論と未解決点

**定理。** 一方向の階数和が30、すなわち $\delta=3$ とする。

1. その側の可逆項は高々4個である。
2. 可逆項が4個なら、同じ側で階数2の任意の項を $*$ とする。$(\operatorname{rank} A_*,\operatorname{rank} Q_*)$ と $(\operatorname{rank} B_*,\operatorname{rank} V_*)$ は、それぞれ $(1,1)$ または $(3,2)$ に限られる。**追加項の他の二側に階数2は現れない。**
3. $A_*$ が階数1なら、4個の $A_s$ のうち可逆なのは高々1個。$A_*$ が可逆なら、4個の $A_s$ は全て特異である。後者ではさらに、第5節の例外点が1個または2個必要で、各点で (15) の二組の係数が存在する。$B_*$ が可逆な場合も転置双対が成立する。

特に、**選んだ5項の中で $A$ 側にも $B$ 側にも可逆行列は各高々1個**。この個数は $C$ 側で階数1の残り16項を含めていない。

**$(n_1,n_2,n_3)=(16,1,4)$ の全排除は未了。** 追加項の三方向の階数は $(1,1,2),(3,1,2),(1,3,2),(3,3,2)$ が残る。転置でまとめた3場合について、第6節に元の5項の局所式と同値な正規形を記す。追加項を含む局所解の存在も未確認である。

|対象|今回の到達点|
|---|---|
|$r=21,m=5,f=4$|追加項で他側の階数2を排除。可逆なら対応する側の先の4行列は全て特異|
|$r=20,m=5,f=5$|階数和30で可逆5個なので排除。claim-107 までと合わせると $r\le20$ なら各側で $m\ge6$|
|$r=21,m=5,f=5$|階数和31、余り4のため本定理の範囲外|
|$r=22$, 型 $(18,0,4)$|可逆4項だけの局所式では排除できない。第7節に有理数上の例|

**読み方。** 第2節の直線に関する補題だけで、追加項の階数は二択になる。可逆の場合、ある平面上で4本の像が常に3次元を張ると、最大サイズの小行列式は二変数三次式の基底になる。第4節ではその基底が存在できないことを示す。第5節では像が2次元に落ちる点で起こることを調べる。可逆5個の排除だけなら、第4節の後半を使わない短い証明も第5節にある。

## 1　局所式

$X,Y,Z$ は3次元、$A_s:Y\to X$, $B_s:Z\to Y$, $C_s:X\to Z$ とする。非零単純項による分解を
$$
\sum_{i,j,k=1}^3 E_{ij}\otimes E_{jk}\otimes E_{ki}
=\sum_s A_s\otimes B_s\otimes C_s
$$
と書く。$c_s=\operatorname{rank}C_s$, $C_s=L_sR_s$ は幅 $c_s$ の階数分解。claim-103 の式は
$$
R_t A_s B_t L_s+V_t Q_s=\mathbf{1}_{t=s}I_{c_s}.\tag{1}
$$
非対角の右辺は長方形の零行列。実際、列ブロック
$G_s[(h,p,q),d]=(R_s)_{dh}(B_s)_{pq}$,
$H_s[(i,j,k),d]=(A_s)_{ij}(L_s)_{kd}$
を連結すると $GH^t=I_{27}$。従って $I-G^tH=VQ$ と幅 $\sum c_s-27=3$ で分解できる。全体の式 $QV=I_3$ は以後使わない。

可逆な $C_1,\ldots,C_4$ に対して $R_s=I,L_s=C_s$ とする。計算を簡潔にするため、ここからは **符号を一か所替え**、$U_s=-Q_s C_s^{-1}$, $D_s=C_s^{-1}$ とする。共通の欠陥空間を $H$ と書く。
$$
\boxed{A_sB_t-V_t U_s=\mathbf{1}_{t=s} D_s,\qquad D_s\in GL_3.}\tag{2}
$$
$V_t:H\to X$, $U_s:Z\to H$。さらに $c_*=2$ の項があれば $L=L_*,R=R_*,Q=-Q_*,V=V_*$ として
$$
A_* B_t L=V_t Q,\qquad R A_s B_*=V U_s,
\qquad R A_* B_* L-VQ=I_2.\tag{3}
$$
最後の式は可逆性のみでもよい。右から逆行列を $L,Q$ に掛けて正規化できる。第1式と対角の可逆性を先に使う。転置双対 $(A,B,V_t,U_s)\mapsto(B^t,A^t,U_s^t,V_t^t)$ と添字交換により第2式も扱える。

## 2　4本の像が直線に潰れない

**補題1。** (2) だけから
$$
\dim\langle B_t z:t=1,\dots,4\rangle\ge2\quad(z\ne0),\qquad
\dim\langle \phi V_t:t=1,\dots,4\rangle\ge2\quad(\phi\ne0)\tag{4}
$$
が従う。$B_t$ を $U_t$ に、$V_t$ を $A_t$ に替えた式も成立する。

**証明。** (2) は添字の交換と $(A,B,V,U)\mapsto(V,U,A,B)$ で右辺の符号が変わるだけである。転置双対も使えるから最初の式で十分。どの行列も非零である。例えば $A_i=0$ なら $V_i,U_i$ が可逆で他の $V_j$ が零になる。すると他の $A_j,B_j$ は全て可逆となり、異なる二つの非対角式に反する。他も対称性による。

$B_t z=\gamma_t y$ と仮定する。$d_s=D_s z\ne0$, $u_s=U_s z$ と置く。$\sum_s l_s u_s=0$ となる非自明な関係を取れば
$$
\gamma_t\sum_s l_s A_s y=l_t d_t.
$$
従って $I=\{t:\gamma_t\ne0\}$ は空でなく、$l$ の台も $I$ で、関係空間は1次元である。実際、$I$ 内の1成分が零なら関係は零になる。よって $u_s$ は $H$ を張る。$t\in I$ で $B_t,V_t$ を同時に定数倍して $\gamma_t=1$ とする。この取り直しで $D_t$ も同じ倍率で変わる。$x=\sum_s l_s A_s y\ne0$ とすれば、$i,j\in I$ で
$$
\operatorname{im}(V_i-V_j)\subset Kx.
$$
これは $u_s$ 全てへの作用を比較すればよい。$j\notin I$ では $V_j u_s=-\mathbf{1}_{j=s}d_j$ なので $V_j$ は階数1。

$|I|\ge2$ とし、$\pi:X\to X/Kx$ を取る。異なる $i,j\in I$ で
$$
\pi A_s(B_i-B_j)=(\mathbf{1}_{s=i}-\mathbf{1}_{s=j})\pi D_s.
$$
ゆえに $\pi A_i$ と $\pi A_j$ は階数2、$B_i-B_j$ も階数2以上。第3の $s\in I$ がいると $\pi A_s$ は階数2で、その核に $\operatorname{im}(B_i-B_j)$ が入って矛盾する。

$|I|=2$ なら $I=\{1,2\}$ とする。$j=3,4$ では対角式より $A_j,B_j$ が階数2以上。$A_1,A_2$ も階数2以上なので、$s\ne j, j=3,4$ では $A_sB_j$ は非零で像が $F_j=\operatorname{im}V_j$。よって $A_s$ は全て階数2である。実際、可逆なら $A_sB_j$ の階数が2以上になる。対角式より $F_j\not\subset\operatorname{im} A_j$ なので $F_3\ne F_4$。こうして
$\operatorname{im} A_1=\operatorname{im} A_2=F_3+F_4$。
この平面は $x=l_1 A_1 y+l_2 A_2 y$ を含み、$\pi A_1$ の階数2に反する。

$|I|=1$ なら $I=\{1\}$ とする。$j=2,3,4$ で $A_j,B_j$ は対角・非対角式から全て階数2。$G_j=\operatorname{im} B_j$, $K_j=\ker A_j$ と書く。$A_jB_j$ は階数2で $K_j\not\subset G_j$、異なる $i,j$ では $K_i\subset G_j$。従って3直線 $K_i$ は独立。また $F_j=\operatorname{im} V_j$ は自分の $\operatorname{im} A_j$ のみを外れるので相異なる。$A_1G_j\subset F_j$ から $A_1$ は各 $K_i$ を零に送る。これは $A_1\ne0$ に反する。□

## 3　追加項の階数の二択

$P=\operatorname{im} L$ とし、$Q$ は $L$ を通じて $P\to H$ ともみなす。$a=\operatorname{rank} A_*\ge1$, $q=\operatorname{rank} Q$。

- $q<2$ なら $P$ 内の非零な $z\in\ker Q$ で $A_*B_t z=0$。補題1より $a=1$。
- $q=0$ なら (3) の対角式が階数2にならない。
- $q=2$ で $a<3$ なら $\phi A_*=0$ となる非零行について全 $\phi V_t$ が $\operatorname{im}Q$ を消す。補題1に反する。

従って $(a,q)=(1,1)$ または $(3,2)$。後者では $A_*$ を用いて $Y=X$ と同一視し、$Q$ により $P$ とその像を同一視できる。基底を選び
$$
B_t=[M_t\ b_t],\qquad V_t=[M_t\ v_t],\qquad M_t:K^2\to K^3.\tag{5}
$$
$M(z)=[M_1z\ \cdots\ M_4z]$ と書く。$\lambda\in K^4$ に対して $M(\lambda)=\sum_t\lambda_t M_t$ とも書き、引数の次元で区別する。$B(\lambda),V(\lambda)$ も同様。$\lambda\ne0$ なら $M(\lambda)\ne0$ である。さもなくば $B(\lambda),V(\lambda)$ の階数がともに1以下となり、
$$
A_s B(\lambda)-V(\lambda)U_s=\lambda_s D_s\tag{6}
$$
の右辺が可逆となる $s$ で矛盾する。さらに $\sum M_t K^2=X$ である。実際、全てを消す非零行 $\phi$ があれば、$\phi V_t$ の張る次元が1以下になる。

以下は代数閉包上で考える。元の体上の解も拡大体上の解になる。$M(z)$ の階数は補題1より2または3。1点だけで2に落ちる可能性も含めて区別する。

## 4　例外点がない場合の排除

**補題2。** (2), (5) が成立するとき、全ての $[z]\in\mathbf{P}^1$ で $M(z)$ が階数3となることはない。

### 4.1　三次式の基底と二次曲線

反対に常に階数3とする。$M(z)$ の符号付き最大サイズの小行列式を $\mu_1,\ldots,\mu_4$ とし、$\mu$ をその列とする。$M(z)\mu(z)=0$。これらの三次式は独立である。もし定数係数の関係があれば、列の基底変換後に最初の3列の行列式が恒等的に零となる。その3列は各点で階数2であり、残り1列を加えると常に階数3。最初の3列の左核を張る、共通因子を除いた斉次多項式行を $p(z)$ とする。例えば独立な2列の外積を使える。二変数なので共通因子を除けば共通零点がない。第4列との積は正次数の斉次式であり、射影直線上のどこかで消える。矛盾。

$z=(z_0,z_1)^t$ とし $w(z)=(-z_1,z_0)$ と置く。$M(\mu(z))z=0$ なので
$$
M(\mu(z))=y(z) w(z)
$$
で、$y$ は二次式の列。その3成分は独立である。実際 $\phi y=0$ なら $\mu_s$ の独立性より $\phi M_t=0$ が全 $t$ で成立する。基底を選んで
$$
y=(z_0^2,z_0 z_1,z_1^2)^t,\qquad
\Pi(z)=\begin{pmatrix}-z_1&z_0&0\\0&-z_1&z_0\end{pmatrix}
$$
とできる。$\ker\Pi(z)=K y(z)$。以後の座標変換ではこの表示を取り直してよい。

$F_s=D_s|_P$ は階数2、$U_s|_P=\binom{H_s}{k_s}$ で $k_s$ は1行とする。$v(z)=\sum_t\mu_t(z)v_t$, $b(z)=\sum_t\mu_t(z)b_t$。(6) に $\lambda=\mu(z)$ を入れ、右から $(z,0)^t$ を作用させると
$$
\mu_s(z)F_s z=-y(z) w(z) H_s z-v(z)k_s z.
$$
従って次の二成分の式を得る。
$$
\mu_s(z)\Pi(z) F_s z=-W(z)k_s z,\qquad W(z)=\Pi(z)v(z).\tag{7}
$$
$\Pi(z)F_s z$ は恒等的に零にはならない。$F_s$ の像は平面で、二次曲線全体を含めない。従って $W\not\equiv0$ で全 $k_s\ne0$。

### 4.2　共通因子の長さ

$g$ を $W$ の二成分の最大公約数、$d_s=\gcd(g,\mu_s)$ とする。次数は重複度込みで数える。(7) より $\mu_s\mid g(k_s z)$、従って $\deg d_s\ge2$。

まず $\operatorname{rank} A_s\ge2$。もし階数1以下なら対角式より $\operatorname{rank} U_s\ge2$。$\operatorname{im} U_s$ と欠陥側の先頭2座標の交わりから非零ベクトル $(z,0)^t$ を取る。$t\ne s$ で $M_t z\in\operatorname{im} A_s$ となるため、残りの1列を足しても階数3にならない。

$d_s$ の各根の近傍で重複度の分まで考える。具体的には局所座標 $u$ で重複度 $m$ なら $K[u]/(u^m)$ での等式を使う。$\Pi v=0\pmod{d_s}$ より $v$ は $y$ の倍数である。よって (6) から
$$
 A_s[\,y\ b\,]\quad\text{の各列は }y\text{ の倍数}\pmod{d_s}.\tag{8}
$$
各根で $[y\ b]$ の階数は2。もし1以下なら $B(\mu),V(\mu)$ がともに階数1以下となり、$\mu$ に共通零点がないことと (6) に反する。従って $A_s$ は階数2であり、(8) の少なくとも一方の係数がその根で非零である。$\xi_s$ を $\operatorname{im}A_s$ を消す非零行とすると、その係数は局所環の単元なので $d_s\mid\xi_s y$。これは非零二次式だから
$$
\deg d_s=2,\qquad d_s\sim\xi_s y,\qquad
\mu_s\sim d_s (k_s z).\tag{9}
$$
$\sim$ は非零定数倍を表す。

### 4.3　同じ二次因子は二度使えない

$z_s$ を $k_s z=0$ の射影点の代表とする。$d_s$ とこの一次因子が重なることも許す。$\mu_s(z_s)=0$ なので (7) の直前の式より $H_s z_s=h_s z_s$。従って
$$
(A_s-h_s I)M_t z_s=\mathbf{1}_{s=t} F_s z_s .
$$
$M(z_s)$ は階数3だから $A_s-h_s I$ は階数1で、像は $Kc_s'$、$c_s'=F_s z_s\ne0$。$A_s$ は階数2なので $h_s\ne0$ であり、$A_s$ の核は $Kc_s'$ になる。さらに $\xi_s c_s'\ne0$。実際 $\xi_s(A_s-h_s I)=-h_s\xi_s$ である。

(8) より、$d_s$ の根で重複度の分まで
$$
 c_s'\in\langle y,b\rangle\pmod{d_s}.\tag{10}
$$
ここでの包含は局所環上での列の線形結合を意味する。実際、二列の像は同一直線上にあり少なくとも一方の係数が単元なので、二列の組合せで $A_s$ の核に入り、根で非零なものを作れる。これは $c_s'$ の単元倍である。

$d_s=d_t$ と仮定する。互いに独立な $c_s',c_t'$ があれば、(10) よりその張る定平面は $d_s$ 上で $y$ を含む。この平面の方程式 $\xi$ は $d_s\mid\xi y$ を満たすので $\xi\sim\xi_s$。$\xi_s c_s'\ne0$ に矛盾する。よって $c_s'\sim c_t'$。

一方 (7),(9) より $\Pi(z)F_s z\sim W(z)/d_s$。写像 $F\mapsto\Pi(z)Fz$ は単射である。像が零なら全ての $Fz$ が $y(z)$ に比例し、$F\ne0$ なら二次曲線が $\operatorname{im} F$ に入ってしまう。従って $F_s\sim F_t$ となり、単射性から $z_s\sim z_t$。すると $\mu_s\sim\mu_t$ で矛盾する。従って4個の $d_s$ は相異なる。

### 4.4　次数4の場合の閉じ方

次数3以下の $g$ は相異なる二次約数を高々3個しか持たない。従って $\deg g=4$、$W=g w_0$ で $w_0$ は非零定数列。$g$ の根の型は、4点相異なるか、重複度 $(2,1,1)$ のどちらかである。後者の二次約数は $aa,ab,ac,bc$ の4個である。記号 $ij$ はその2根を持つ二次式を指す。

$w_0$ の方向を無限遠に取る。詳しくは $y(z)$ を対称行列 $zz^t$ と同一視すると $\Pi(z)$ はその行列に $(-z_1,z_0)^t$ を掛ける操作である。従って $z$ の基底変換に伴い $w_0$ も同じ変換を定数倍まで受ける。アフィン表示 $z=(t,1)^t$ で $w_0=(1,0)^t$ としてよい。$e_s=g/d_s$ とすると、$\Pi F_s z\sim (e_s,0)^t$ より $F_s z$ の後二成分は定数倍の $(t,1)^t$。この定数は階数2より非零。従って $e_s$ の最高次係数は非零で、全 $e_s$ は無限遠で消えない。もし $g$ がそこで消えれば全 $d_s$ がそこで消え、$\mu_s$ の独立性に反する。全ての因子をモニックに取り直すと
$$
 F_s(t,1)^t\sim e_s(t)e_1-y(t),\qquad e_1=(1,0,0)^t .\tag{11}
$$

各根 $i$ で $G_i=\langle y(i),b(i)\rangle$ の方程式を $p_i$ と書く。$ij$ が選ばれた二次約数で $i\ne j$ なら
$$
p_i y(j)\ne0,\qquad p_j y(i)\ne0.\tag{12}
$$
実際 $G_i$ が $y(j)$ も含むと、$G_i=\ker\xi_s$ となり、(10) と $\xi_s c_s'\ne0$ に反する。

**一つの根に3個の二次約数が集まる場合。** それを $i$ とする。各 $s$ で $d_s=(t-i)(t-j)$ と書く。$j=i$ も許す。$p_i F_s$ は非零である。もし零なら (11) より $p_i y\sim e_s$ であり、$e_s(i)=0$。相異なる4根の場合または $d_s=aa$ の場合、これは起こらない。二重根 $i=a$ で $d_s=ab$ または $ac$ の場合は $e_s$ のもう一つの根まで $G_i$ に入るが、その根と $i$ を結ぶ二次約数も選ばれており (12) に反する。

(10) より $p_i F_s z_s=0$。非零な一次式どうしなので $p_i F_s z\sim k_s z$。従って (9),(11) より
$$
 \mu_s(t)\sim (p_i e_1)g(t)-(t-i)(t-j)p_i y(t).
$$
右辺は $j$ に関して一次である。これら3本は高々2次元しか張れず矛盾。重根の場合もこれで終わる。

**どの根にも高々2個の場合。** 4頂点4辺の単純グラフで全次数が2だから、辺は $12,23,34,41$ としてよい。$y(i)$ を個別に定数倍して $\sum_i y(i)=0$ とする。二次曲線上の相異なる3点は独立なので可能である。行 $r_i=(p_i y(j))_{j=1}^4$ は第 $i$ 成分が零で、成分和も零である。

辺 $ij$ に対し $c_s'$ は残る2点の張る平面に属する。(11) を $e_s$ の2根で評価すれば分かる。同時に $G_i,G_j$ にも属するので、$r_i,r_j$ の残る2成分は比例する。どちらの組も成分和が非零であることは (12) から従う。従って行の倍率を取り直せば $r_j$ は $r_i$ の第 $i,j$ 成分を交換したものになる。順に
$$
(0,a,b,c),\quad (a,0,b,c),\quad (a,b,0,c),\quad(a,b,c,0)
$$
となる。最後の辺 $41$ から $(0,b,c,a)$ が $(0,a,b,c)$ に比例する。比例定数が1以外の三乗根となる可能性があり、これだけでは矛盾しない。

ここで (6) の第3列を使う。まず $U_s|_P$ は単射。もし非零な $z$ が核にあれば $M_t z$ のうち3本が $\ker A_s$ に入り、階数3に反する。また $U_s$ は可逆でない。可逆なら $t\ne s$ で $\xi_s V_t=0$ となり (4) に反する。従って $U_s$ の核に $n_s=(u_s,1)^t$ を取れる。$\rho_s$ を $\operatorname{im} F_s$ の非零な法線とすると、$\rho_s c_s'=0$ なので $\rho_s A_s=h_s\rho_s$。よって (6) から
$$
h_s\rho_s\big(y(t)w(t)u_s+b(t)\big)
=\mu_s(t)\rho_s D_s n_s,\qquad \rho_s D_s n_s\ne0.\tag{13}
$$

根の値を $t_i$、$q_i=g'(t_i)$、$Y_i=y(t_i)/q_i$, $b_i'=b(t_i)/q_i$ とする。三次以下の補間公式で最高次係数を比較すれば $\sum_i Y_i=0$。従って上の $r_{ij}=p_iY_j$ にこの規格化を使える。各 $i$ について
$$
\det(Y_i,b_i',\cdot)=\nu_i p_i,\qquad \nu_i\ne0.
$$
辺 $ij$ の補集合を $k,l$ とする。$\rho_s=\det(Y_k,Y_l,\cdot)$ と選べる。(13) を $t_k,t_l$ で評価し、$\mu_s\sim d_s(k_s z)$ と $q_k=d_s(t_k)(t_k-t_l)$ を使うと
$$
\frac{\nu_k r_{kl}}{\nu_l r_{lk}}
=\frac{k_s(t_k,1)^t}{k_s(t_l,1)^t}
=\frac{q_k r_{ik}}{q_l r_{il}}.\tag{14}
$$
最初の等号の符号は $\rho_s b_k'=-\nu_k r_{kl}$, $\rho_s b_l'=\nu_l r_{lk}$ から出る。最後の等号には $k_s\sim p_i F_s$ と (11) を使った。$p_i F_s$ が非零である理由は、$G_i$ が相異なる3点 $Y_i,Y_k,Y_l$ を含めないことによる。$a,c$ は (12) より非零、$b$ も巡回比例より非零である。

$(k,l)=(1,2),(2,3),(3,4),(4,1)$ の順に、補辺側の $i$ を $3,4,1,2$ と取る。(14) の積では $\nu,q$ が消える。左辺は $a/c$、右辺は $(a/b)(b/c)(b/c)(c/a)=b/c$。従って $a=b$ となり、巡回比例から $a=b=c$。$a+b+c=0$ と標数0に反する。これで補題2が従う。□

## 5　例外点での二組の係数と可逆5個の排除

**補題3。** (2),(5) が成立すれば、代数閉包上に $\operatorname{rank} M(z)=2$ となる点がある。その各点で $\Lambda=\ker M(z)\subset K^4$ は、台が交わらない2本 $\lambda^1,\lambda^2$ を基底に持つ。さらに
$$
\operatorname{rank} V(\lambda^i)=1,\qquad
\operatorname{rank} B(\lambda^i)=2.\tag{15}
$$
2本の $V(\lambda^i)$ の像は相異なり、行空間も相異なる。

**証明。** 存在は補題1,2。$z$ を第1基底ベクトルに選ぶ。$\lambda\in\Lambda$ では
$$
B(\lambda)=[0\ y(\lambda)\ b(\lambda)],\qquad
V(\lambda)=[0\ y(\lambda)\ v(\lambda)].
$$
$y:\Lambda\to X$ は単射。実際、$y(\lambda)=0$ なら $M(\lambda)=0$ であった。(6) の第1列は、$\Lambda$ 上の線形写像として
$$
 (\lambda\mapsto\lambda_s D_s z)\in\langle y,v\rangle.
$$
座標制限 $\lambda\mapsto\lambda_s$ のうち独立な2本を取ると、対応する写像は独立な階数1の写像であり、$\langle y,v\rangle$ の基底となる。像の2直線は異なる。さもなくば $y$ が階数2にならない。従ってこの空間の階数1の元はその2本の定数倍に限られる。全ての非零な座標制限は2方向に分かれ、それらの双対基底 $\lambda^1,\lambda^2$ の台は交わらない。各 $\lambda^i$ で $y,v$ の値は同一直線にあり、$V(\lambda^i)$ は階数1となる。(6) から $B(\lambda^i)$ は階数2。$V(\lambda^i)$ の行空間が等しければ $v$ は $y$ の定数倍となってしまう。□

**例外点の個数。** $M(z)$ が全点で階数2となることはない。仮にそうなら、一般点での二組の台を固定できる。例えば一般点を $z=(t,1)^t$ として、有理関数体 $K(t)$ 上で補題3を適用すればよい。1要素の台なら対応する $M_s$ は恒等的に零となる。従って2要素ずつで、各組の $M_i z,M_j z$ は恒等的に従属である。独立な2写像が全ての $z$ で従属な値を取るには、両者の像が同じ直線に入る必要がある。実際、一方が単射なら基底2本とその和への作用から定数倍と分かり、両方階数1の場合は一般点での像を見ればよい。従って全 $M_s$ の像が高々2次元に入り第3節に反する。

ゆえに最大サイズの小行列式は全て零ではない。その共通因子を除いた次数が0なら、一定の非零な $\lambda$ に対して $M(\lambda)=0$ になる。従って例外点は共通因子の重複度込みで **1または2個**。各点で、番号を忘れた二組の台の大きさは $(1,1),(1,2),(1,3),(2,2)$ のいずれか。どちらにも属さない番号は許す。これは連続パラメータの消去までは意味しない。

**系。$\delta=3$ で $f\le4$。** もし可逆な第5項があれば、任意の単射 $L:K^2\to Z$ と $R D_5 L=I_2$ を満たす $R$ に対して (3) が $A_*=A_5,B_*=B_5,Q=U_5L,V=RV_5$ で成立する。$A_5$ が階数1なら第3節の二択より任意の平面への $U_5$ の制限が階数1である。すると $U_5$ 自体も階数1以下となり対角式が可逆にならない。従って $A_5$ は可逆で、全平面上で $U_5$ は単射なので $U_5$ も可逆。ところが $A_5 B(\lambda)=V(\lambda) U_5$ より両者の階数が全 $\lambda$ で一致し、補題3に反する。□

**短い証明。** 可逆5個の場合に限れば、上のように $A_5,U_5$ を可逆とした後、基底を取り直して $B_t=V_t$ とできる。任意の平面を固定すると補題3の証明のうち「例外点があれば (15)」の部分から、例外点は存在できない。従って第4.1節と (7) が使える。$g$ の次数は2以上だから、根を一つ取る。その点で $v\in Ky$、ゆえに $V(\mu)=B(\mu)$ の階数は1以下。これは (6) に反する。以上では二次因子の分類も四角形の議論も要らない。

**系。$A_*$ 可逆なら先の $A_s,U_s$ は全て特異。** (2),(4) から $A_s$ と $U_s$ は同時に可逆か同時に特異である。実際、$A_s$ が可逆で $U_s z=0$ なら $B_t z=0$ が $t\ne s$ で成立し、$z\ne0$ なら補題1に反する。逆に $U_s$ が可逆で $\phi A_s=0$ なら $\phi V_t=0$ が $t\ne s$ で成立する。両方が可逆なら、その $s$ の属さないほうの台を選んで $A_s B(\lambda^i)=V(\lambda^i)U_s$ とすれば (15) に反する。

さらに、二組の台に属する全ての $s$ で $A_s,U_s$ はともに階数2。例えば $s\in\operatorname{supp}\lambda^1$ なら (6) の右辺の階数3から $A_s B(\lambda^1)$ は階数2。$G_i=\operatorname{im}B(\lambda^i)$、$V(\lambda^i)=y_i f_i$ とすると $A_s$ は $G_1$ 上で単射、$G_2$ を $K y_2$ に送る。後者の像は非零で $f_2 U_s\ne0$。一方、共通核の第1ベクトル $z$ で $f_2 U_s z=0$, $f_1 U_s z\ne0$。従って $U_s$ も階数2。$G_1\ne G_2$ で、交線 $O=G_1\cap G_2$ は $A_s O=K y_2$ を満たす。第2組では添字が逆になる。いずれの組にも属さない $s$ なら $A_s O=0$。これがこの場合の claim-106 の交線に対応する。

**項数への換算。** $m=5,r\le20$ では $N=r+5+f\le30$。$N<27$ は階数和下界に反する。$N=27$ なら $f\ge2$ で余り0の制約に反する。$N=28$ なら $f\ge3$、余り1では可逆は高々3個で、3個の場合は階数2を追加できない。$N=29$ なら $f\ge4$ で claim-104 に反する。$N=30$ は今回の系で消える。$m\le4$ は既存の下界22を使う。

### 5.1　追加項の $A_*$ が階数1の場合

この場合は補題2を使わずに可逆行列の個数を制限できる。$A_*=x\alpha$, $Q=h q$ と書くと、(3) より $V_t h=b_t x$ となる。$b_t$ はスカラーで、ここでは (5) の列 $b_t$ と区別する。

**命題。** (2) のもとで、ある $0\ne h\in H$ に対して $V_t h$ がすべて同一直線に入るなら、可逆な $A_s$ は高々1個である。

**証明。** $A_1,A_2$ が可逆と仮定する。補題1から $U_1,U_2$ も可逆。$z_i=U_i^{-1}h$, $y_i=A_i^{-1}x$ とすれば
$$
 B_t z_i=b_t y_i\qquad(i=1,2,\ t=3,4).
$$
$z_1,z_2$ が独立なら $\lambda_3 b_3+\lambda_4 b_4=0$ となる非自明な組を取り、$\lambda=(0,0,\lambda_3,\lambda_4)$ とする。$B(\lambda)$ は2本とも消し階数1以下。(6) の $s=1$ より $V(\lambda)$ も同じ階数で、$\lambda_s\ne0$ の式に反する。

従って $z_2=d z_1$。$b_3,b_4$ のどちらかが非零なら $y_2=d y_1$。すると $B_1 z_2=b_1 y_2$ より $B_1 z_1=b_1 y_1$ となり $D_1 z_1=0$。ゆえに $b_3=b_4=0$。$t=3,4$ で $B_t z_1=V_t h=0$、かつ $s=1$ との非対角式で $B_t,V_t$ は同じ階数。対角式よりともに階数2なので $\ker V_3=\ker V_4=Kh$。ところが $A_3B_4 z_1=V_4 U_3 z_1=0$ から $U_3 z_1\in Kh$ となり、今度は $D_3 z_1=0$。矛盾。□

**1個だけ可逆な場合の追加条件。** $A_1,U_1$ が可逆とし、基底を取り直して $A_1=U_1=I$ とする。すると $t=2,3,4$ で $B_t=V_t$ である。$P=\operatorname{im}L$ と同一視した座標で **$h\in P$** が必要である。

実際、$\lambda_1=0$, $\sum_{t>1} b_t\lambda_t=0$ を満たす少なくとも2次元の空間を考える。どの非零な組についても $B(\lambda)=V(\lambda)$ は $h$ を消し、(6) から階数2である。さらに $\alpha B(\lambda)P=0$。$h\notin P$ なら $\alpha B(\lambda)=0$ となり、任意の非零な組が $Z/Kh\to\ker\alpha$ の同型を与える。代数閉包上では独立な2組の行列式が二変数二次式として射影零点を持つので不可能である。元の基底では $U_1^{-1}h\in P$ という条件である。

## 6　残った5項の局所式の正規形

ここで使うのは (2),(3) のみ。第3式は可逆であれば十分とし、$L,Q$ の同時右変換と $R,V$ の同時左変換を独立に許す。$J=[e_1\ e_2]$、$e_i$ は3次元の標準列、$\epsilon_i$ は2次元の標準列。全てのケースで (2) の非対角12式と対角4個の可逆性を課す。以下の条件はそれに追加するもの。座標変換は元の体上でできる。

### I　$(1,1,2)$

全 $s$ について、あるスカラー $a_s,b_s$ で
$$
 B_s[1,1]=0,\quad B_s[1,2]=b_s,\quad V_s e_1=b_s e_1,\qquad
 A_s[1,1]=0,\quad A_s[2,1]=a_s,\quad e_1^t U_s=a_s e_1^t.\tag{16}
$$
これは全て線形条件である。追加項を
$$
 A_*=B_*=e_1 e_1^t,\quad L=J,\quad R=J^t,\quad
 Q=e_1\epsilon_2^t,\quad V=\epsilon_2 e_1^t
$$
とすれば (3) の対角は $\operatorname{diag}(1,-1)$ で、非対角は (16) に一致する。

逆に $A_*=x\alpha,B_*=y\beta,Q=h q,V=v\theta$ と書くと、対角は $(\alpha y)(Rx)(\beta L)-(\theta h)v q$。従って $\alpha y,\theta h$ は非零、$Rx,v$ と $\beta L,q$ はそれぞれ独立である。各階数1分解のスカラーを振り分け $\alpha y=\theta h=1$ とできる。$Y,H$ では $y,h$ を先頭とし残りを $\ker\alpha,\ker\theta$ に取る。$X$ で $x$ を先頭、$v$ の持ち上げを第2列、$\ker R$ を第3列に取る。$Z$ で $\beta L,q$ の双対基底を $L$ で送ったものを先頭2列、$\ker\beta$ から補う列を第3列とする。これで上記の形になる。

### II　$(3,1,2)$ とその転置双対

(5) に加え、全 $s$ で
$$
 A_s[1,1]=0,\quad A_s[2,1]=a_s,\quad e_2^t U_s=a_s e_1^t .\tag{17}
$$
このとき $A_*=I$, $B_*=e_1 e_1^t$, $L=Q=J$, $R=J^t$, $V=\epsilon_2 e_2^t$ とすればよい。対角はやはり $\operatorname{diag}(1,-1)$。

逆に $A_*$ で $Y=X$ を同一視する。$B_*=y\beta,V=v\theta$ とすると $Ry,v$ と $\beta L,\theta Q$ がそれぞれ独立。前の場合と同様に $X$ の先頭を $y$ とし、$Z,H$ では $\beta L,\theta Q$ の双対基底を $L,Q$ で送ったものを先頭2列に、残りをそれぞれ $\ker\beta,\ker\theta$ から選べる。

### III　$(3,3,2)$

(5) に加え、ある可逆な $T$ と階数2の $2\times3$ 行列 $R,V$ で
$$
 R A_s T=V U_s\quad(1\le s\le4),\qquad
 \det((RT-V)J)\ne0.\tag{18}
$$
実際 $A_*=I$, $B_*=T$, $L=Q=J$ とした (3) である。$T$ を固定すると $R,V$ の各行は同じ線形方程式の解になる。両向きに第5節の条件が必要で、特に4項の $A_s,B_s,U_s,V_s$ は全て特異である。

**次の判定。** I では (16)、II では (5),(17) を先に代入できる。III では (18) の行の解空間から $(r,v)\mapsto(rT-v)J$ の像が2次元であることが必要。いずれも局所解が見つかっても、残り16項を含む全体の分解が得られたことにはならない。

## 7　可逆4項の境界例と、この例への追加不能

付録の整数行列 $A,B,V,U$ を使う。各リストの一つの9要素列は行優先で $3\times3$ 行列を表す。$D_s=A_sB_s-V_sU_s$ とすると全て $\det D_s=2$ で、異なる番号の12ブロックは零である。従って $C_s=D_s^{-1}$ とし、(1) に戻せば $L_s=C_s,R_s=I,Q_s=-U_s C_s$。$C_s$ は有理行列である。4項分の $[V_t Q_s]$ の階数も3である。部分行列に冪等性は要求していない。

**この4項そのものは階数2の項を追加できない。** 一般の4項に対する判定には次の二段階を転用できる。

1. 階数1の $A_*$ が存在するには、ある $h\ne0$ で $[V_t h]_t$ が階数1以下でなければならない。
2. 可逆な $A_*$ が存在し、さらに各 $V_t$ が階数2以上なら、例外点での二組はともに大きさ2である。従ってある非零 $z\in Z$ で $[B_t z]_t$ の4列は全て非零で、2本ずつ比例する二組に分けられる。実際、零列があれば核が標準基底ベクトルを含み、台の大きさがともに2で互いに交わらない基底を持ち得ない。

この例では $h=(r,s,t)^t$ に対して
$$
[V_j h]_j=\begin{pmatrix}
-r&-r&t&0\\-s&s&0&-t\\0&0&s&r
\end{pmatrix}.
$$
$r,s$ がともに非零なら先頭2列が独立。一方だけ非零なら第3行が非零の列を使える。ともに零なら末尾2列が独立。従って1は不可能である。

全 $V_j$ は階数2で、$z=(r,s,t)^t$ に対して
$$
[B_j z]_j=\begin{pmatrix}
r&t&0&0\\0&-s&-r&r\\-s&0&-t&-t
\end{pmatrix}.
$$
$r,t$ の一方だけが非零なら先頭行が非零の列は1本だけ。ともに零なら零列がある。ともに非零なら先頭2列を組にする必要があるが、末尾2列は独立。従って2も不可能である。□

この例が示す鋭さは、**可逆項だけの局所式での上限4** に関するもの。可逆4項を含む全体の分解を示す例でも、5項の局所式を満たす例でもない。

## 8　検算の範囲と再実行

Python 3 と SymPy を使い、下記を `verify_defect_three.py` として保存し、`python verify_defect_three.py` を実行する。SymPy 1.14.0 で全検査の PASS を確認した。浮動小数点の許容誤差は使わない。

- 整数例について、符号を変えた式と元の式の両方で16ブロック、対角行列式、欠陥の階数を検算する。
- 標準的な三次式を与える小行列式の例、射影の式、二次因子の組合せ、四角形の比の積を検算する。
- 補題3の二次元の関係空間の計算を台の4型で例示し、正規形 I, II の代入を記号的に検算する。
- 第7節の特定の4項について、直線条件と3通りの組分けを各座標チャートで検算する。

一般の手証明を形式的に検証したコードではない。特に、全ての5項の正規形を消去した判定結果は含まない。


```python
"""Exact checks for 8336_defect_three.md. Run with Python 3 and SymPy."""
from itertools import combinations, product
from math import prod
import sympy as S

M, E, O = S.Matrix, S.eye, S.zeros
def mat(d):
    return M(3, 3, d)
def check(test, label):
    if not test:
        raise AssertionError(label)

# (2) uses U = -Q_s C_s^{-1}
A = list(map(mat, [
    [-1,0,0,1,0,0,0,0,-1], [-1,0,0,1,0,0,0,1,0],
    [0,0,0,0,-1,1,0,0,0], [0,-1,-1,0,0,0,0,0,0]]))
B = list(map(mat, [
    [1,0,0,0,0,0,0,-1,0], [0,0,1,0,-1,0,0,0,0],
    [0,0,0,-1,0,0,0,0,-1], [0,0,0,1,0,0,0,0,-1]]))
V = list(map(mat, [
    [-1,0,0,0,-1,0,0,0,0], [-1,0,0,0,1,0,0,0,0],
    [0,0,1,0,0,0,0,1,0], [0,0,0,0,0,-1,1,0,0]]))
U = list(map(mat, [
    [0,0,1,0,0,1,0,0,0], [1,0,0,-1,0,0,0,0,0],
    [0,0,0,0,1,0,1,0,1], [0,-1,0,0,0,0,1,0,1]]))
ids = range(4)
D = [A[s]*B[s]-V[s]*U[s] for s in ids]
check([d.det() for d in D] == [2]*4, 'det D')
C = [d.inv() for d in D]
Q = [-U[s]*C[s] for s in ids]
for s,t in product(ids, repeat=2):
    check(A[s]*B[t]-V[t]*U[s] == (D[s] if s==t else O(3)), 'eq 2')
    check(A[s]*B[t]*C[s]+V[t]*Q[s] == int(s==t)*E(3), 'eq 1')
defect = M.vstack(*V)*M.hstack(*Q)
check(defect.rank()==3, 'local defect rank')
print('PASS: 16 blocks in both conventions, det D = 2, local defect rank 3')

# 4.1: cubic minors of a 3 x 4 linear matrix and its associated conic.
x,y = S.symbols('x y')
P = -M([[y,-x,0,0],[0,y,-x,0],[0,0,y,-x]])
mu = M([(-1)**i * P[:,[j for j in ids if j!=i]].det() for i in ids])
check(mu==M([x**3,x**2*y,x*y**2,y**3]) and P*mu==O(3,1), 'minors')
col = M([x*x,x*y,y*y])
Pi = M([[-y,x,0],[0,-y,x]])
check(Pi*col==O(2,1), 'projection')
check((P*mu).jacobian([x,y]) == O(3,2), 'syzygy')
# Here M(mu) is the Jacobian of P*mu treating mu as constant.
check(M.hstack(P.diff(x)*mu,P.diff(y)*mu)==-col*M([[-y,x]]), 'conic')
t,a,b,c,i,j = S.symbols('t a b c i j')
aff = M([t**2,t,1])
project = Pi.subs({x:t,y:1})
F = M([[a,b],[1,0],[0,1]])
check((project*F*M([t,1])).expand() == M([t*t-a*t-b,0]), 'eq 11')
print('PASS: signed minors, conic, projection and affine formula')

# 4.4: classify the possible supports of the quadratic divisors.
def graph_type(roots):
    edges = set(combinations(roots,2))
    return list(combinations(sorted(edges),4))
shapes = [(1,1,1,1),(1,1,1,2),(1,1,2,2),(1,1,2,3),(1,2,3,4)]
check([len(graph_type(r)) for r in shapes]==[0,0,0,1,15], 'divisor count')
stars = squares = 0
for roots in shapes:
    for edges in graph_type(roots):
        deg = [sum(v in pair for pair in edges) for v in set(roots)]
        if max(deg)>=3:
            stars += 1
        else:
            check(deg==[2]*4, 'cycle shape')
            squares += 1
check((stars,squares)==(13,3), 'shape totals')
# At a common root, the coefficient vector is affine in j.
p0,p1,p2 = S.symbols('p0 p1 p2')
poly = prod(t-r for r in S.symbols('r0:4'))
expr = p0*poly-(t-i)*(t-j)*(p0*t**2+p1*t+p2)
check(S.diff(expr,j,2)==0, 'star relation')
r = M([[0,a,b,c],[a,0,b,c],[a,b,0,c],[a,b,c,0]])
pairs = [(0,1,2),(1,2,3),(2,3,0),(3,0,1)]
lhs = prod(r[k,l]/r[l,k] for k,l,i in pairs)
rhs = prod(r[i,k]/r[i,l] for k,l,i in pairs)
check(S.cancel(lhs)==a/c and S.cancel(rhs)==b/c, 'eq 14 products')
# Nonzero normalization a=1, b=a. Rotation by a scalar forces c=1.
zeta = S.Symbol('zeta')
gb = S.groebner([1+1+c,1-zeta,c-zeta,1-zeta*c],zeta,c)
check(gb.reduce(S.Integer(1))[1]==0, 'cycle contradiction')
print('PASS: 13 stars and 3 cycles, products a/c and b/c, no cycle')

# 5: test only the two-dimensional relation space in Lemma 3.
# This is not a solution of the five-block problem.
e1,e2,e3 = E(3).columnspace()
for m,n in [(1,1),(1,2),(1,3),(2,2)]:
    lam = M([[int(k<m),int(m<=k<m+n)] for k in ids])
    check(lam.rank()==2, 'two disjoint supports')
    Y = M.hstack(e1,e2)
    W = M.hstack(2*e1,3*e2)
    for idx in [0,1]:
        h = 2+idx
        vec = Y[:,idx]
        Fv = M.hstack(O(3,1),vec,W[:,idx])
        Fb = M.hstack(O(3,1),vec,e3)
        check((Fv.rank(),Fb.rank())==(1,2), 'eq 15')
        check(Fv[:,2]==h*Fv[:,1], 'two rows')
    for k in ids:
        piece = Y*S.diag(*list(lam[k,:]))
        check(M.hstack(M(Y).reshape(6,1),M(W).reshape(6,1),
                       piece.reshape(6,1)).rank()==2, 'coordinate split')
print('PASS: rank pattern (1,2) on all four support shapes')

# 6: check linear substitutions as polynomial identities in free variables.
def generic(name):
    return mat(S.symbols(name+'0:9'))
J = E(3)[:,:2]
u,v = E(2).columnspace()
for mixed in [False,True]:
    As,Bs,Vs,Us = [generic(s) for s in ('A','B','V','U')]
    As[0,0] = 0
    Bs0 = e1*e1.T
    if mixed:
        As0,Qs0,Vs0 = E(3),J,v*e2.T
        Vs[:,:2] = Bs[:,:2]
        Us[1,:] = As[1,0]*e1.T
    else:
        As0,Qs0,Vs0 = e1*e1.T,e1*v.T,v*e1.T
        Bs[0,0] = 0
        Vs[:,0] = Bs[0,1]*e1
        Us[0,:] = As[1,0]*e1.T
    check(As0*Bs*J == Vs*Qs0, 'left extension')
    check(J.T*As*Bs0 == Vs0*Us, 'right extension')
    check(J.T*As0*Bs0*J-Vs0*Qs0 == S.diag(1,-1), 'diagonal')
print('PASS: normal forms I and II, both off-diagonal directions')

# 7: exact obstruction to extending this particular core.
r,s,t = S.symbols('r s t')
def eval4(mats):
    return M.hstack(*[m*M([r,s,t]) for m in mats])
W = eval4(V)
check(W == M([[-r,-r,t,0],[-s,s,0,-t],[0,0,s,r]]), 'V evaluation')
cross = [W[:,i].cross(W[:,j]) for i,j in combinations(ids,2)]
for k in (r,s,t):
    gb = S.groebner([f for v in cross for f in v]+[k-1],r,s,t)
    check(gb.reduce(S.Integer(1))[1]==0, 'no common line')
Z = eval4(B)
check(Z == M([[r,t,0,0],[0,-s,-r,r],[-s,0,-t,-t]]), 'B evaluation')
check(all(w.rank()==2 for w in V), 'no singleton')
for i in (1,2,3):
    j,k = sorted(set(ids)-{0,i})
    tests = list(Z[:,0].cross(Z[:,i]))+list(Z[:,j].cross(Z[:,k]))
    for mon in (r,s,t):
        gb = S.groebner(tests+[mon-1],r,s,t)
        # A pair of vanishing columns would give a singleton in the kernel.
        if gb.reduce(S.Integer(1))[1]!=0:
            for col in range(4):
                if all(gb.reduce(f)[1]==0 for f in Z[:,col]):
                    break
            else:
                raise AssertionError('unexpected pairing')
print('PASS: this integer core cannot be extended by a rank-two block')
print('PASS: all exact checks. General statements use the written proofs.')
```
