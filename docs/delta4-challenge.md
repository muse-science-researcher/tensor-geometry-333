# 8336 delta=4 challenge: r=21, m=5, f=5, type (16,0,5)

2026-12-25. Status: exploration note, NOT a claim. No exclusion of
(16,0,5) is proved here. Characteristic 0, exact decomposition,
no retention/integrality/symmetry. Board/repo publication: none
(main agent audits first).

## Setting

C direction type (16,0,5): 5 terms with C invertible (set F),
16 terms with rank C = 1 (set E), rank sum 31, delta = 4,
defect space H = K^4. Block equations (sign convention of
defect-three.md), D_s = C_s^{-1}:

  A_s B_t - V_t U_s = delta_{st} D_s   (s,t in F)
  A_* B_t l_* = V_t q_*,  R_* A_s B_* = v_* U_s   (* in E)
  R_* A_* B_* l_* - v_* q_* = 1
  sum_F U_s C_s V_s + sum_E q_* v_* = -I_4   (idempotence QV)

## 1. Dimension count: delta=4, f=5 is overdetermined

Local system for f invertible terms, defect delta: variables
f(18+6 delta) (A,B 3x3; V 3xdelta; U delta x3), off-diagonal
equations 9f(f-1) (diagonal D_s free invertible), gauge
GL(X)GL(Y)GL(Z)GL(H) dimension 27+delta^2.

  delta=2 f=3: expected dim  90-54-31 =   5  (boundary exists)
  delta=3 f=4: expected dim 144-108-36 =  0  (boundary exists)
  delta=4 f=5: expected dim 210-180-43 = -13
  delta=5 f=5: expected dim 240-180-52 =   8
  delta=4 f=4: expected dim 168-108-43 =  17

So f = delta+1 stops being dimensionally possible exactly after
delta=3. This is heuristic only: the equations are special
(bilinear), components can exceed expected dimension, and the
full decomposition problem is likewise overdetermined yet has
solutions (Laderman). But it suggests the local system
delta=4, f=5 may have NO solution at all, i.e. f <= 4 might
hold also at delta=4, which would exclude (16,0,5) outright.
Numerical least-squares searches (float, discovery only):
off-diagonal + diag=I, 5-20 random starts, best residual norm
0.030 (unregularized, LM) / 0.086 (A1=B1=I gauge) / 0.214
(regularized). No convergence to 0 observed; not evidence of
nonexistence by itself.

## 2. Evaluation lemma at delta=4, f=5 (proved)

For z != 0, phi != 0:
  dim span{B_t z} >= 2, dim span{U_t z} >= 2,
  dim span{phi A_s} >= 2, dim span{phi V_s} >= 2.
Proof adapts defect-three Lemma 1: if B_t z = gamma_t w, a
relation l among u_s=U_s z (5 vectors in K^4) gives
gamma_t sum l_s A_s w = l_t D_t z; support of l = {gamma != 0}
= I, relation unique, u_s span H. |I|>=3: quotient by
Kx, x=sum l_s A_s w, gives pi A_i rank 2 with
im(B_i-B_j) in kernel of a third pi A_s, contradiction.
|I|=1,2: outside indices have rank V_j=1, a_j=b_j=2,
d_j=D_j z in im A_s for outside s != j, d_j not in im A_j;
counting planes im A_s containing two independent d's gives
contradiction (details in subagent report, to be rechecked
before any claim).

Corollaries: a_s + rank U_s >= 3, b_s + rank V_s >= 3;
a_s=3 => rank U_s=3; b_s=3 => rank V_s=3 (converses fail,
H is 4-dimensional: delta=3 simultaneous invertibility dies);
any 4 of im A_s / im V_s span X, dually row B_s / row U_s;
s != t, a_s=b_t=3 => V_t U_s invertible.

Relation identities (any z, l relation among U_t z,
m relation among B_t z):
  (sum_s l_s A_s) B_t z = l_t D_t z,
  (sum_t m_t V_t) U_s z = -m_s D_s z,
  sum_t m_t l_t D_t z = 0.
So Hadamard product of the two relation spaces lands in
relations among D_t z. Generic z: dims 1 (U, in K^4),
2 (B, in K^3), 2 (D) -- consistent, no contradiction.

## 3. Rank-1 terms and bad vectors

Bad vectors B = {h in H : dim span{V_t h} <= 1},
B* = {v in H* : dim span{v U_s} <= 1}. Evaluation lemma does
not trivialize these (it controls B_t z, U_t z, phi A_s,
phi V_s, not V_t h, v U_s). Determinantal heuristic: h -> [V_t h]
is a linear 3x5 matrix in h in P^3, rank<=1 has codimension 8,
so B={0} generically; equations may force bad vectors.

For * in E: a_*>=2 => q_* != 0; b_*>=2 => v_* != 0;
a_*=3 => q_* not in B; b_*=3 => v_* not in B*;
a_*=1 => q_* in B; b_*=1 => v_* in B*;
q_*=0 => a_*=1 and span{B_t l_*} = ker A_* (plane);
v_*=0 => b_*=1 dually.

## 4. Three-direction coupling

Each direction m>=5; m=5 forces type (16,0,5) (f<=3 and
f=4 excluded). delta=0 direction (15,6,0) cannot coexist
with C direction m=5, so A,B directions have m+f>=7
(m=6 => f>=1; f=0 => m>=7).
If m_A=m_B=5: at least 6+alpha_3+beta_3 of the E terms are
(1,1,1), where alpha_3 = #{s in F: a_s=3}, beta_3 likewise;
their q_*,v_* are bad. But type-table level: every
(alpha_3,beta_3) in [0,5]^2 is realizable, extremes
(1,1,3)x5+(3,1,1)x5+(1,3,1)x5+(1,1,1)x6 and
(3,3,3)x5+(1,1,1)x16. No restriction on alpha_3,beta_3
from Lemmas above. m>=6: all types remain one-directionally;
delta<=3 rules only touch m+f<=9.

## 5. Open gaps / next attacks

1. Local system delta=4,f=5: existence unknown. Dimension
   count -13 and failed numeric search suggest nonexistence;
   a proof would exclude (16,0,5) and close m=5 entirely.
   Routes: subspace-dimension finite problem (Z3, as in
   defect-three-112) adapted to f=5,delta=4; bad-vector
   classification; exceptional-point argument with a plane
   from two rank-1 terms; deformation/stabilizer dimension.
2. Classify B, B*: dimension, components, intersection with
   im U_s / ker V_t. If B={0} or a single line, the many
   (1,1,1) terms force q_*=0 or proportional, then E-E block
   D_EE = I + V_E Q_E of rank <=4 and QV become strong.
3. E-E blocks unused so far beyond diag and QV.
4. m>=6 untouched by delta<=4, f=5 analysis; needs
   three-direction or other input. General lower bound 22
   NOT proved.

## 6. Bad plane lemma (proved, elementary)

If a plane Q subset H is entirely bad (every h in Q bad),
then either V_t(Q) lies in one line Kx for all t, or
V_t|_Q = gamma_t W for fixed injective W: Q -> X and scalars
gamma_t. Proof: basis h1,h2, V_t h_i = gamma_{t,i} x_i
(x_i = common line for h_i, or 0). If x1,x2 dependent we are
in the line case. If independent, badness of h1+h2 forces
vectors
(gamma_{t,1},gamma_{t,2}) proportional across t, giving
gamma_{t,i}=gamma_t c_i and W h_i = c_i x_i.

## 7. Further results from parallel exploration (2026-12-25)

### Reduction to a delta=3 boundary system
If a delta=3, f=5 system exists with D_1..D_4 invertible and
rank D_5=2, then delta=4,f=5 follows: pad defect by one
coordinate, put the new coordinate only in V_5,U_5, choose
rank-1 correction v u^T making D_5 - v u^T invertible.
Conversely this is only sufficient. The known delta=3 integer
core does NOT extend: linear extension equations
A_s b_5 = v_5 U_s, a_5 B_t = V_t u_5 (s,t<=4) have only zero
solutions (exact computation). A normal-form-I-shaped core
(A_s first column (0,a_s,0), B_s first row (0,b_s,0),
V_s e_1=b_s e_1, e_1^T U_s=a_s e_1^T) would also give an
example with explicit 5th term, D_5=diag(1,-1,-1); numeric
search for such a core stalls at residual ~2.1e-3.

### A5-equivariant pentachoron ansatz excluded (exact)
H = sum-zero subspace of K^5, X=Y=Z = 3-dim irrep of A5,
family A5-equivariant. Schur: A_s=aI, B_t=bI, V_s=v Phi_s,
U_s=u Psi_s, Phi_s Psi_s=I. Off-diagonal C_st=Phi_t Psi_s
must be scalar; sum_t Phi_t=0 (no equivariant H->X) gives
tr C_st=-3/4, so C_st=-I/4. But P_s=Psi_s Phi_s is orthogonal
projection in H off line span(e_s-1/5), normals inner product
-1/4, tr(P_s P_t)=33/16, while tr(C_ts C_st)=3/16.
Contradiction. Eigenvalues of C_st: -1/4, -1/4 +- i sqrt15/4.

### Segre / linear combinations
A(mu)B(lambda)-V(lambda)U(mu)=sum mu_s lambda_s D_s.
lambda != 0 => rank B(lambda)+rank V(lambda)>=3, dually A,U.
span{B_t} has projective dim <=4, rank<=1 variety in P^8 has
dim 4, so some lambda != 0 has rank B(lambda)<=1; similarly
A(mu). Proper-support relations: sum c_s U_s=0 or sum c_s V_s=0
force supp c = all indices (else A(c)B_t=c_t D_t gives
B_t=0 outside support). A_s/B_t proper-support relations force
p_o<=1 / q_o<=1 outside support; not excluded at f=5.
All A_s,B_s,V_s,U_s nonzero for f>=3.
Rank restrictions: q_s<=1 => a_s=2,b_s>=2,
B_t(ker U_s) subset ker A_s (t!=s); p_s<=1 dual;
a_s<=1 or b_s<=1 => p_s,q_s>=2.
All-rank-2 case: off-diagonal P_st=A_sB_t=V_tU_s rank1 or 2;
rank2 forces im A_s=im V_t, ker B_t=ker U_s,
row B_t=row U_s, ker A_s cap im B_t=0,
ker V_t cap im U_s=0. Rigid, no contradiction yet.

### f=6 reduction (not exclusion)
Assume delta=4,f=6. Then p_o,q_o>=2 all o (else restrict to
5-subsystem, evaluation lemma), any 5 of A,B,V,U independent.
Fix o, S=complement, ell_s(z)=signed 4x4 minors of
[U_s z]_{s in S} (quartics). Then A(ell(z))B_t z=ell_t(z)D_t z
(t in S), A(ell(z))B_o z=0, so det A(ell(z)) identically 0 and
ell_i ell_j ell_k det[D_i z,D_j z,D_k z] identically 0.
Each triple: some Delta_T(z)=det[U_s z]_{s in T} identically 0,
or det[D_i z,D_j z,D_k z] identically 0. Second case does NOT
imply D_i,D_j,D_k dependent (explicit invertible independent
example with common flag, verified exact). Excluding these
special configurations is the remaining f=6 gap. So honest
upper bound: none yet; f<=5 and f<=4 both unproved.

### Numerics (discovery only)
delta=3,f=4 and delta=5,f=5 and delta=4,f=4: solutions found
easily. delta=4,f=5: best off-diagonal RMS ~2e-4..4e-3 across
methods (general least squares, rank patterns all-2 / (2,2,3,3)
/ mixed, Z5 cyclic, diagonal, delta=3 boundary, normal-form-I
core, {-1,0,1} annealing best sum sq=16), always with norm
growth, rank collapse, D_s singular values separating
(huge,huge,tiny): escape to degenerate boundary at infinity,
not convergence. delta=4,f=6 stalls ~0.16.
Jacobian at known delta=3,f=4 integer example: rank 98,
tangent dim 46, gauge orbit 40 (naive moduli -4 yet exists),
so dimension count alone cannot exclude delta=4,f=5
(naive moduli -13 to -20 depending gauge count).

Conjecture recorded: delta=4 => f<=4, i.e. f=5 needs
delta>=5. If proved, (16,0,5) excluded, m=5 layer closed;
m>=6 still open, general lower bound 22 still unproved.
