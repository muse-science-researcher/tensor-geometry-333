# 8336　固定した行列に対する消滅空間の旗と6項目の障害

Status: PROVEN_INFORMAL (hand proof, computer-assisted checks on rational examples). Characteristic 0, exact decomposition of 3x3 matrix multiplication. No novelty claimed. Not independently refereed, not formalised. Normal forms correspond to docs/r22-1750-pairs-normal-forms.md section 4 and docs/r22-1750-bilateral-generic-nonextension.md section 1; the needed conditions are restated below.

Scope: this excludes only decompositions that contain the specific 5-term set S below (normal form II or III with the internal 25-block duality conditions). It does not show that such an S can be chosen in a general m=6 decomposition, and internal duality must not be assumed from the kernel/image configuration of 5 terms alone. It is not a general exclusion of the listed types, of m=6, or of r=21/22.

Relation to claim-186 (docs/filtration-defect-inequality.md): the flag here is the annihilator-space filtration for a fixed matrix, a non-coordinate filtration of the kind claim-186 left open. Whether it supplies the residual bound +2 that claim-186 found missing at m=6 is not yet determined; no such claim is made here.

## 結論

C 階数2の5項 S が下記の正規形 II または III で、内部の25ブロックが双対条件を満たすとする。他の項の最大 C 階数を c、全幅から27を引いた値を δ とすると
$$
\delta\ge 2(c-1).
$$
特に S 以外に高階数項がちょうど1個なら **23項以上**。配置の対称性や係数の整性は使わない。特定の5項を含むという仮定は重要である。

|総項数|C 型|δ|要求される下限|S を含む場合|
|---|---|---:|---:|---|
|22|(16,6,0)|1|2|不可|
|22|(16,5,1)|2|4|不可|
|21|(14,7,0)|1|2|不可|
|21|(14,6,1)|2|4|不可|
|21|(14,5,2)|3|4|不可|
|22|(15,6,1)|3|4|不可|
|21|(13,7,1)|3|4|不可|

表は抜粋。例えば22項 (15,7,0) では δ=2 なので本判定だけでは決まらない。一般の m=6 で S を選べるとは示していない。特に5項の核・像の配置だけから内部双対性を仮定してはいけない。

## 1　任意の部分集合に使える不等式

$A:Y\to X,B:Z\to Y,C:X\to Z$ とし
$$
\sum E_{ij}\otimes E_{jk}\otimes E_{ki}=\sum_s A_s\otimes B_s\otimes C_s.
$$
各項は非零。$C_i=L_iR_i$ を幅 $c_i$ の階数分解、$P_i=\operatorname{im}L_i,D_i=\ker R_i$ とする。$H_i w=A_i\otimes L_i w$, $J_i(T\otimes l)=R_i T B_i l$ と置く。全項の横連結 H と縦連結 J は係数比較から $HJ=I_{27}$。従って $\Delta=I-JH$ は階数 $\delta=\sum c_i-27=r+m+f-27$ の射影である。

S に対し、非零の行列 T,N をそれぞれ固定して
$$
U_S(T)=\{l:T B_j l\in D_j\ (j\in S)\},\qquad
V_S(N)=\{r':r'A_i N P_i=0\ (i\in S)\}.
$$
添字を一つずつ加えると減少する旗になる。固定した T,N のまま何次元動けるかを測る。終点は加える順序に依存しない。最大次元をそれぞれ $d_L,d_R$ とする。

**補題。** $e=\operatorname{rank}\Delta_{SS}$ とすると任意の $j\notin S$ で
$$
\delta+e\ge(c_j-d_L)_++(c_j-d_R)_+,\qquad x_+=\max(x,0).
$$
実際 $\Delta_{Sj}=-J_S H_j$ の核は $L_j$ により $U_S(A_j)$ に単射で入る。$\Delta_{jS}=-J_j H_S$ の左核も $R_j$ により $V_S(B_j)$ に単射で入る。主部分行列の左上を零にする階数コストは e 以下。左上が零のブロック行列の階数は二つの非対角ブロックの階数和以上である。左列群の像は下段に入り、上段への射影で右列群がさらに寄与するからである。以上で示された。複数の j についてこの下限を加算することはできない。

特に $d_L,d_R\le1$ かつ $e=0$ なら主張を得る。$e=0$ は $R_j A_i B_j L_i=\delta_{ij}I_2$ が S 内で成立すること。一般の S でも補題の e 付きの形は使える。

## 2　対象の5項

X,Y,Z の基底をそれぞれ $X_1,X_2,X_3$、$U,V,O$、$x,y,z$ とし $E=x+y+z$。以下の M は正規形の係数であり高階数項数 m と区別する。括弧は列を示す。
$$
\begin{aligned}
 A_1&=(MX_3+aX_2,0,X_2),& A_2&=(nX_3+bX_1,0,X_1),\\
 A_4&=(0,\ell X_3+c'X_2,X_2),& A_5&=(0,hX_3+dX_1,X_1),\\
 A_3&=(X_1+X_2,X_1+X_2,kX_1+X_2),\\
 B_1&=(0,U-O,O),&B_2&=(kU-O,0,O),\\
 B_4&=(O-V,0,V),&B_5&=(0,O-kV,kV).
\end{aligned}
$$
$k\ne0,1$、$Mn\ell habc'd\ne0$、$a\ne b$。
$D_i$ は順に $X_1,X_2,X_3,X_1,X_2$ の直線、$P_i$ は順に
$$
\langle y,z\rangle,\ \langle x,z\rangle,\ \langle x,y\rangle,\ \langle x,E\rangle,\ \langle y,E\rangle.
$$

* II では $c'=d=-t_0$, $W=V+t_0 O$, $B_3=(t_0 U-bW,\rho(t_0 U-aW),0)$, $\rho\ne0$。
* III では $(p,q,g,j_0)=(1/a,1/b,1/c',1/d)$、$p-q,g-j_0$ は非零かつ異なる。
$B_3=(-qU-gV+O,pU+j_0V-O,(g-j_0)V)$。

## 3　左の旗

$\dim U_S(T)\ge2$ なら T の非零行 $\lambda=(s,t,u)$ を一つ取る。その行位置が 1,2,3 の順に、次の対応する番号集合で $\lambda B_i$ がすべて同一直線に入る必要がある。共通の平面を消すためである。
$$
\{2,3,5\},\quad\{1,3,4\},\quad\{1,2,4,5\}.
$$
順に $i=1,2,4,5$ の行は
$$
(0,s-u,u),\ (ks-u,0,u),\ (u-t,0,t),\ (0,u-kt,kt).
$$
第三集合で $u\ne0$ なら最初の二行から $s=u=ks$ となり矛盾。$u=0$ なら最初の二行から $s=0$、残り二行から $t=0$。

第一、第二集合では $u=0$ なら $st=0$。s のみ非零の場合も t のみ非零の場合も $\lambda B_3$ の最初の二成分がともに非零で、残る非零行と比例しない。$u\ne0,t=0$ なら 3 以外の二行が独立。残る $ut\ne0$ のとき二行は第三座標方向で、第一集合なら $s=t=u/k$、第二なら $s=t=u$。II では $\lambda B_3$ の初めの二成分が零なら $a\ne b$ より $t+t_0u=s=0$ となり不可。III では二成分の和が $(p-q-g+j_0)s\ne0$。よって $d_L\le1$。

## 4　右の旗

$\dim V_S(N)\ge2$ なら全 $A_i N P_i$ が共通の直線に入る。$w=Nx$ に対し $A_2w,A_3w,A_4w$ を見る。$w=(s,t,u)$ とする。

両端が非零なら共通直線は $X_3$ 方向なので $A_3w=0$。すると $u=0,s=-t$。$A_2w$ の $X_1$ 成分 $bs$ が零なので w は零。片端が零なら $A_2w=0$ では $s=u=0$、$A_4w=0$ では $t=u=0$。いずれも w が非零なら他端には $X_3$ 成分があり、$A_3w$ は非零でその成分を持たない。よって $Nx=0$。$Ny$ では $A_1,A_3,A_5$ に全く同じ議論が使える。

最後に $Nz=NE=w$ では $A_1,A_2,A_4,A_5$ が対象。$s\ne0$ なら最初の二本から $as+u=bs+u=0$ となり不可。$s=0$ なら最初の二本から $u=0$。残り二本から $t=0$。従って $N=0$ となり $d_R\le1$。これで証明が完了する。

## 5　境界と検算

固定因子という条件が効く。例えば左で $T=X_1 V^*$ を選ぶと1番と2番だけでは $U_{\{1,2\}}(T)=Z$ だが、5番を加えると $V^*B_5=(0,-k,k)$ により平面となり、3番で直線まで落ちる。従って左の上界1は鋭い。右でも $N=U z^*$ なら $A_i N P_i$ 全体の線形包は $A_1U,A_2U$ の張る平面で、右の上界1も鋭い。個別の鋭さから分解の実在は従わない。

同梱 verify_flag6_obstruction.py は各型の有理数例で全25ブロックと、左右各3集合の射影チャート計18個を Gröbner 基底で検査する。全パラメータの根拠は上の手証明。絶対シュトゥーカの算術的構造やスケール作用は使っていない。
