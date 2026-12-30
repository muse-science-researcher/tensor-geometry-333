# 8336　余り2で共有できる欠陥と、第三行に必要な9項

Status: PROVEN_INFORMAL (hand proof, computer-assisted symbolic/rational checks). Characteristic 0, exact decomposition of 3x3 matrix multiplication. No novelty claimed. Not independently refereed, not formalised.

Scope: this gives necessary conditions only for decompositions containing the specific 5-term set S (normal form II or III with the internal duality conditions, claim-187) at rank sum 29 (delta=2) with at least two further C-rank-2 terms. It does not exclude the types 22:(15,7,0) or 21:(13,8,0) as a whole, and it does not show that such an S can be chosen in a general decomposition; the internal duality of S remains a hypothesis. The ATG price idea motivated the counting in section 5, but the proof is ordinary linear algebra: arithmetic two-error stability and trace transfer are not used, and no absolute-shtuka existence theorem is used.

Relation to claims 186/187: claim-187's annihilator flag restricts the configuration (delta>=2(c-1)); this note treats its equality case delta=2, c=2 and adds a cost count in a re-indexed matricisation, in the spirit of the ATG price. Flag = configuration restriction, price = cost evaluation; whether this supplies claim-186's missing +2 at m=6 is not determined here.

Muse 検討用。標数0の厳密な3次正方行列積。新規性は主張しない。独立査読・形式化前。docs/flag6-obstruction.md の正規形 II・III と内部双対条件を引き継ぐ。一般の分解にこの5項があることは仮定できない。

## 1　結果

**定理案。** C 階数2の固定5項 S が下の条件を満たし、階数和が29、S 外に C 階数2項が少なくとも二つあるとする。このとき次が必要。

1. S 外の全ての C 階数2項で A の第三行が零。従ってその A は階数2以下で、像は共通平面 $\langle X_1,X_2\rangle$ に入る。S 外に C 可逆項はない。
2. S 外で A の第三行が非零の項は少なくとも9個あり、全て C 階数1。それらの B は9次元全体を張る。さらに第三行と C の像直線の組に少なくとも5方向がある。

|r|C 型|追加の階数2項の A|C 階数1項で A の第三行が零の個数|
|---|---|---|---|
|22|(15,7,0)|2項とも共通平面内に像を持つ|高々6|
|21|(13,8,0)|3項とも同様|高々4|

型全体の排除ではない。前稿の単独の下界はどちらも $2\ge2$ となっていた。

## 2　必要なデータ

$A:Y\to X,B:Z\to Y,C:X\to Z$。基底は X で $X_1,X_2,X_3$、Y で $U,V,O$、Z で $x,y,z$。各項を $C_i=L_iR_i$ と階数分解し、幅を $c_i$ とする。
$$
H_i w=A_i\otimes L_i w,\qquad J_i(T\otimes l)=R_i T B_i l.
$$
行列積テンソルの係数比較から $HJ=I_{27}$。$\Delta=I-JH$ は階数2の射影。$S=\{1,2,3,4,5\}$ で $J_SH_S=I_{10}$ を仮定し、補集合を T とする。

前稿の旗の補題から、任意の非零行列 M,N について
$$
\dim\{l:J_S(M\otimes l)=0\}\le1,\qquad
\dim\{r:rA_i N L_i=0\ (i\in S)\}\le1. \tag{1}
$$
以下では (1) を仮定してもよい。正規形から他に使うのは次のデータだけ。$k\ne0,1$、$mn\ell h\ne0$、括弧は列を示す。
$$
\begin{aligned}
 B_1&=(0,U-O,O),& B_2&=(kU-O,0,O),\\
 B_4&=(O-V,0,V),& B_5&=(0,O-kV,kV).
\end{aligned}
$$
$\ker C_i$ は順に $X_1,X_2,X_3,X_1,X_2$ の方向。$A_i$ の第三行は順に $mU^*,nU^*,0,\ell V^*,hV^*$。

## 3　全追加項での共通制約

$P=J_S H_T, Q=J_T H_S$ とする。欠陥の SS ブロックが零なので
$$
2\ge \operatorname{rank}P+\operatorname{rank}Q .
$$
実際、S の列群の像は T 側だけに入り、さらに S 側への射影で P の階数が加わる。各追加項 i に対し (1) から P の対応列ブロック、Q の対応行ブロックはそれぞれ階数 $c_i-1$ 以上。従って可逆項は置けず、P,Q は両方階数1。全ての追加階数2項は **同一の非零直線** $\operatorname{im}P$ を使う。

さらに $H_T J_T=I-H_S J_S$ の像が $\ker J_S$ なので $\operatorname{im}H_T$ はこの17次元空間を含む。$J_S$ での像は1次元だから
$$
 \operatorname{rank}H_T=18,\qquad \dim\ker H_T=19-18=1.\tag{2}
$$

## 4　第三行が参加すると二次元の従属が生じる

$J_S$ のブロック1,2,4,5から計算可能な第三座標だけを射影する。各 $R_i$ の核は $X_1$ または $X_2$ の方向なので可能である。第三行 $g=(a,b,c)$ の寄与は
$$
 F_g l= (gB_1 l,gB_2 l,gB_4 l,gB_5 l)^t.
$$
非零 g について三次小行列式は $c^2-kab$ に順に $a-c,ka-c,c-b,c-kb$ を掛けたもの。四つの一次式は同時には消えない。

ある追加階数2項の第三行 g が非零と仮定する。$F_g$ は C の像平面上で階数1以下なので $c^2=kab$。従って倍率を除き $g=(kp^2,q^2,kpq)$、$[p:q]\in\mathbb P^1$。直接
$$
 F_g=
 \begin{pmatrix}0&kp\\kp&0\\q&0\\0&kq\end{pmatrix}
 \begin{pmatrix}kp-q&0&q\\0&p-q&q\end{pmatrix}
 =D(p,q)E(p,q).
$$
両因子は階数2。$\ker F_g$ は $L=(q(q-p),q(q-kp),(q-p)(q-kp))^t$ の方向。特に先ほどの平面上の階数はちょうど1であり、共通直線の第三座標への射影は非零。従って他の追加階数2項も全て第三行が非零。

ここで $\det[D(p,q)\mid D(r,t)]=\pm k^3(pt-qr)^2$。異なるパラメータの像平面は非零ベクトルを共有できない。全て同じ $[p:q]$ でなければならない。さらに $F_g$ の下で共通の射影直線の逆像はちょうど平面なので、C の像平面まで同一である。

二項 i,j を選び第三行を同じ倍率にそろえる。共通平面上の二写像 $l\mapsto J_S(A_i\otimes l),J_S(A_j\otimes l)$ は同一直線に値を取り、第三座標への射影が一致する。この直線上で射影は単射だから二写像は一致。(1) を差に適用すると $A_i=A_j$。従って $H_i,H_j$ の像は同じ2次元空間になり、$H_T$ の核次元が少なくとも2となる。(2) に矛盾。これで第一の結論を得た。

## 5　別の行列化で必要本数を測る

$\Pi=I-H_SJ_S=H_TJ_T$ の出力の第三行だけを取る。入力を $X_b\lambda\otimes l$ とし、$\lambda\in Y^*$ と $l\in Z$ の積を9列、入力の b と出力の $Y^*\otimes Z$ を27行に並べる。得られる行列の第 b ブロックは
$$
 K_b=\mathbf1_{b=3}I_9-\sum_{i\in S}(g_i\otimes C_iX_b)\,\operatorname{vec}(B_i)^t ,
$$
ただし $g_i$ は $A_i$ の第三行。列順は $\lambda B_i l$ がこの内積となるようにする。

$K_1$ の行空間は $B_2,B_5$ の包。二つの係数列は $U^*,V^*$ の違いで独立かつ非零。$K_2$ も同様に $B_1,B_4$ の包。従って $K_3$ の補正行はすべて最初の二ブロックの行空間に含まれ、行操作で $I_9$ を回復できる。全体の階数は9。

一方 T の各項の同じ行列化は $\operatorname{vec}(B_i)^t$ に一つの列を掛けたもの。第三行が零なら寄与しない。よって第三行が非零の項の B は全空間を張る。第4節でそれらは全て C 階数1と分かっている。

共通直線の第三座標への射影は零なので、これら全項について $F_{g_i}l_i=0$。さらに $\ker J_S$ の第三行への射影は4本の独立な $B_1,B_2,B_4,B_5$ の消滅空間全体である。実際、第三行だけを持つ行列の和でこの空間を持ち上げられる。従って $g_i\otimes l_i$ が少なくとも5次元を張り、第4節のパラメータが5種類以上必要である。

## 6　ATG との関係と検算

ATG（算術的テンソル幾何）の価格公理の発想で三頂点を単位正三角形に置くと、行列積の三辺の価格は合計 $3\log_2 3$、r 項の共有ラベルの価格は $(3/2)\log_2 r$。この比較単独では $r\ge9$ まで。二地点での価格は行列階数の対数である。第5節では固定部分を引いた後の出力を制限し、添字を組み替えた二地点で数えた。添字の組み替えは元の三地点の局所写像とは限らず、各項の寄与を改めて直接計算した。今回の新しい制約に算術的な二誤差安定性、trace、絶対シュトゥーカの存在定理は用いない。

同梱 verify_flag6_shared_defect_third_row.py は三次小行列式、因数分解、平面の交わりを記号検査し、II・III の有理数例で内部双対性と最終行列の階数を検査する。一般の証明は本文にある。(1) の詳細は docs/flag6-obstruction.md を参照。
