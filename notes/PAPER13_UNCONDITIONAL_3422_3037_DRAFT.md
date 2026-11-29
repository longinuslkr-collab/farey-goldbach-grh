# Paper 13. An unconditional cutoff-product supremum of \(3422/3037\) for truncated Goldbach correlations

## Abstract

We prove an unconditional asymptotic for a sharp-cutoff Goldbach correlation in a new asymmetric region of cutoff exponents. The supremum of the cutoff-product exponent in the enlarged region is \(3422/3037=9/8+43/24296\). The low singleton-density range uses the complete inverse spectral estimate. The high range uses the same estimate for small integer lifting margins and signed folding for large margins. An exact identity for the ten-variable exponent ledger controls the change between these estimates. A cutoff chosen for each parent pair joins signed folding to inverse Kuznetsov at weight two. The main text gives an exact arithmetic certificate, including a uniform power saving on inward translates of the new frontier. Appendix A specifies a Lean 4.36.0 declaration blueprint for that certificate.

## 1. Statements and geometry

Write \(e(x)=e^{2\pi i x}\), \(e_c(x)=e(x/c)\), and \(\widehat f(\xi)=\int_{\mathbb R}f(x)e(-x\xi)\,dx\). Let \(f_0\in C_c^\infty((0,1))\), extended by zero. For \(Y,Z>0\) and an integer \(N\ge1\), define
\[
\Lambda_{\le Y}(n)=-\sum_{\substack{d\mid n\\d\le Y}}\mu(d)\log d,\qquad
\mathcal R_{Y,Z}(N)=\sum_{1\le n<N}f_0(n/N)\Lambda_{\le Y}(n)\Lambda_{\le Z}(N-n).
\]
The singular series and zero-free-region scale are
\[
\mathfrak S(N)=\prod_{l\mid N}(1-l^{-1})^{-1}\prod_{l\nmid N}\left(1-\frac1{(l-1)^2}\right),\qquad
\Psi(N)=(\log N)^{3/5}(\log\log N)^{-1/5}\quad(N\ge3).
\]
Products are over primes. Set \(\Psi(1)=\Psi(2)=\Psi(3)\). For a set \(\mathcal D\) in the exponent plane, write \(\mathcal D^{\rm swap}=\{(b,a):(a,b)\in\mathcal D\}\). The regions used below are
\[
\begin{aligned}
\mathcal D_{\rm spec}&=\{a+b>1,\ 5a+2b<4,\ 2a+9b<6\},\\
\mathcal D_{\rm imp}&=\{a+b>1,\ 5a+2b<4,\ 2a+7b<5,\ 4a+5b<5\},\\
\mathcal D_{9/8}&=\{1<a+b<9/8,\ b<6/11,\ 5a+2b<4\},\\
\mathcal D_{3422/3037}&=\{a+b>1,\ b<6/11,\ 5a+2b<4,\ 264a+713b<542\},\\
\mathcal D_{\rm prev}&=\mathcal D_{\rm spec}\cup\mathcal D_{\rm imp}\cup\mathcal D_{9/8},\\
\mathcal D_{\rm dir}&=\mathcal D_{\rm prev}\cup\mathcal D_{3422/3037},\qquad
\mathcal D_{\rm total}=\mathcal D_{\rm dir}\cup\mathcal D_{\rm dir}^{\rm swap}.
\end{aligned}
\]

**Theorem 1.** For every fixed \((a,b)\in\mathcal D_{\rm total}\) and \(Y=N^a,\ Z=N^b\), there is \(c_0(a,b)>0\) such that
\[
\mathcal R_{Y,Z}(N)=N\widehat f_0(0)\mathfrak S(N)
+O_{f_0,a,b}\!\left(Ne^{-c_0(a,b)\Psi(N)}\right).
\]
This holds unconditionally and uniformly in the prime factorization of \(N\). The factor at \(2\) makes \(\mathfrak S(N)=0\) for odd \(N\).

**Theorem 2.** At each fixed point of \(\mathcal D_{3422/3037}\) the nonzero outer Poisson frequencies have size \(O_{f_0,a,b,\varepsilon}(N^{1-\sigma+\varepsilon})\) for some \(\sigma=\sigma(a,b)>0\). Let \(E=(a_E,b_E)\) run over the closed segment \(P_1P_2\) in Theorem 3. For
\[
h_E=7-4a_E-\tfrac{17}{2}b_E,\qquad
(a_0,b_0)=(a_E-\eta,b_E-\eta),\qquad
0<\eta\le10^{-5},\qquad \epsilon_*=4\eta,
\]
the nonzero frequencies are \(O_{f_0,\eta,\varepsilon}(N^{1-\eta+\varepsilon})\), uniformly in \(E\). The parameter \(h_E\) is used for all subblocks of this parent. Under GRH, indeed already under the Riemann hypothesis for \(\zeta(s)\), the error in Theorem 1 has size \(O_{f_0,a,b,\varepsilon}(N^{1-\min(\sigma,\min(a,b)/2)+\varepsilon})\) wherever the stated saving \(\sigma\) is used. On the inward strip the full error is \(O_{f_0,\eta,\varepsilon}(N^{1-\eta+\varepsilon})\). Reflection gives the corresponding assertions with the cutoffs exchanged.

**Theorem 3.** The closure of \(\mathcal D_{3422/3037}\) has cyclic vertices
\[
P_0=(5/11,6/11),\quad P_1=(421/726,6/11),\quad
P_2=(1768/3037,1654/3037),\quad P_3=(2/3,1/3).
\]
Let \(R(a)=(4-5a)/2\) and \(C(a)=(542-264a)/713\). The exact directed increment \(\mathcal D_{\rm dir}\setminus\mathcal D_{\rm prev}\) is
\[
\mathcal G=\{51/88<a<7/12,\quad 9/8-a\le b<\min(6/11,C(a),R(a))\}.
\]
The increment after reflection is \(\mathcal G\cup\mathcal G^{\rm swap}\), a disjoint union. The vertices of the closure of \(\mathcal D_{\rm dir}\) are \((2/5,3/5),(5/9,5/9),(25/44,6/11),P_1,P_2,P_3\) in cyclic order. The supremum of \(a+b\) on \(\mathcal D_{\rm total}\) is
\[
\frac{3422}{3037}=\frac98+\frac{43}{24296}.
\]

**Proof of Theorem 3.** The projection of the new region onto the horizontal axis is \((5/11,2/3)\), and its vertical interval is \((1-a,\min(6/11,C(a),R(a)))\). To see the lower endpoint of this projection, use \(1-a<6/11\). To see the upper endpoint use \(1-a<R(a)\). On the resulting interval, \(C(a)-(1-a)=(449a-171)/713>0\). The successive upper edges are \(6/11,C(a),R(a)\), with transitions at \(421/726\) and \(1768/3037\). Solving the two pairs of equalities gives \(P_1,P_2\), and the lower boundary gives \(P_0,P_3\). The point \((11/20,53/100)\) is strict in every inequality. Taking segments from it to each point of the closed intersection proves that the indicated intersection is the closure. The auxiliary inequality \(2a+7b<5\) follows throughout from \(2a+7b=(2/5)(5a+2b)+(31/5)b\le274/55<5\) on the closure.

The old \(9/8\) component has vertices \(P_0,(51/88,6/11),(7/12,13/24),P_3\). Evaluating \(264a+713b\) there gives a maximum of \(5961/11=542-1/11\) at \((51/88,6/11)\). Thus the new component contains the old one. If \(a+b\ge9/8\), the conditions \(b<6/11,\ 5a+2b<4\) force \(51/88<a<7/12\). In this range, \(4a+5b\ge45/8-a>121/24>5\) and \(2a+9b\ge81/8-7a>145/24>6\). This proves the formula for \(\mathcal G\). Each such point has \(a>6/11>b\). Its reflection fails the \(9/8\) sum condition, and also fails the old spectral and improved tests since \(2b+9a>2a+9b\) and \(4b+5a>4a+5b\). This proves the symmetric increment.

For the directed union, put \(I(a)=(5-2a)/7\), \(A(a)=(5-4a)/5\), and \(O(a)=(6-2a)/9\). Comparing the two Paper 6 upper envelopes gives \(I,A,O,R\), respectively, with endpoints \(2/5,5/9,15/26,24/41,2/3\). These comparisons follow by solving \(I=A,\ A=O,\ O=R\), and using \(I>O\) for \(a<3/4\). The line \(A\) meets \(6/11\) at \(25/44\). The old \(9/8\) component adds the upper edges \(6/11,\ 9/8-a,\ R\) from this intersection onward, because \(9/8-a>O(a)\) for \(a<33/56\), which includes the entire interval \((51/88,7/12)\). Substituting the new envelope on that interval gives the asserted six vertices.

The exact linear certificate is
\[
a+b=\frac{449}{3037}(5a+2b)+\frac3{3037}(264a+713b).
\tag{1.1}
\]
The two positive coefficients make the inequality strict at every interior point, with simultaneous equality at \(P_2\). The old \(9/8\) component has supremum \(9/8\), and the Paper 6 envelope just computed has supremum \(46/41\) at \(a=24/41\). Reflection preserves the sum. Consequently \(P_2-(\eta,\eta)\) approaches the supremum of the union from within. Finally the two exterior bounds alone give
\[
a+b=\frac15(5a+2b)+\frac35b<\frac{62}{55}.
\]
Their closed extremizer is \((32/55,6/11)\), where \(264a+713b=542+28/55\). Thus \(62/55\) is the ceiling imposed by retaining these two exterior inequalities. The present progression and inverse-tail overlap imposes the additional splice constraint. \(\square\)

## 2. Outer reduction and the ten-variable ledger

### 2.1. Outer Poisson and elementary terms

Expand the two divisor sums and take \(w\le Y,\ v\le Z\) with \(d_0=(w,v)\). Compatibility is \(d_0\mid N\). Put \(w=d_0 w'\), \(v=d_0v'\), \(P_*=N/d_0\), and \(F_0(u)=f_0(1-u)\). With \(N-n=vu\), progression Poisson is
\[
\sum_{u\equiv P_*\overline{v'}\ (w')}F_0(v'u/P_*)
=\frac{P_*}{v'w'}\sum_{h_{\rm out}\in\mathbb Z}
 \widehat F_0(P_*h_{\rm out}/(v'w'))e_{w'}(P_*h_{\rm out}\overline{v'}).
\tag{2.1}
\]
A nonzero contribution has squarefree \(d_0\). The Mobius factors in \(v',w'\) then carry independent masks for coprimality with \(d_0\). No coprimality of \(d_0\) with \(P_*\) is needed.

In reduced proportional blocks write \(A=N^a,\ B=N^b,\ P_*=N^p\), with
\[
a=a_0-\lambda-\delta_0,\quad b=b_0-\mu-\delta_0,\quad p=1-\delta_0,\qquad
\lambda,\mu,\delta_0\ge0.
\tag{2.2}
\]
Schwartz decay restricts \(1\le |h_{\rm out}|\ll (AB/P_*)N^\zeta\) with error of arbitrarily high negative power after the polynomial counts. Use signed blocks \(J=N^j\), and write \(c_*=a+b-p\). After reciprocity and elementary separation the target is a saving relative to \(AB\) in
\[
\sum_{\substack{u\asymp A,\ v\asymp B\\(u,v)=(u,d_0)=(v,d_0)=1}}
 \beta_u\mu(v)\sum_{|h_{\rm out}|\asymp J}\Phi(u/A,v/B,h_{\rm out}/J)e_v(P_*h_{\rm out}\bar u).
\tag{2.3}
\]
Here \(\beta_u\) is bounded after normalizing logarithms by \(\log(2N)\). The weight includes \((xy)^{-1}\widehat F_0(-P_*Jz/(ABxy))e(-P_*Jz/(ABxy))\) and has bounded fixed-order seminorms by Schwartz decay on its signed compact support. At a sharp integer endpoint one can use a smooth step centered at the half-integer boundary with transition narrower than the integer gap. On a normalized proportional interval of scale \(B\), its Fourier transform is bounded by a constant times \(\min(1,|\xi|^{-1},B|\xi|^{-2})\), by integration by parts once and twice. Its \(L^1\) norm is \(O(\log(2N))\). This permits separation with the actual integer cutoffs intact.

Set \(r_{\rm opt}=\min(b/3,(p-2a+b)/3)\) and \(R_0=N^{r_{\rm opt}}\). Separate \(\mu=\mu_{\rm s}+\mu_{\rm l}\) at \(R_0\). The exact convolution identity \(\mu_{\rm l}*\mu_{\rm l}*1=\mu-2\mu_{\rm s}+\mu_{\rm s}*\mu_{\rm s}*1\) yields Type I and Type II as in [P6, section 2]. For Type I, completion in the long variable has zero-mode bound \(N^\varepsilon JB\) using \(\sum_{u\asymp A}(u,P_*h_{\rm out})\ll_\varepsilon AN^\varepsilon\). In the nonzero modes the Weil--Estermann bound and the harmonic completion coefficients give \(N^\varepsilon A^{3/2}R_0J\). The coprimality mask with \(d_0\) can be expanded by divisors at cost \(N^\varepsilon\). Thus the normalized exponents in \(E\), the saving exponent relative to \(AB\), are
\[
I_0=j-a,\qquad I_1=j+r_{\rm opt}+a/2-b.
\tag{2.4}
\]
In Type II the short factor has scale \(D=N^t\) with \(r_{\rm opt}\le t\le b/2\), and the long factor has scale \(M_{\rm out}=B/D\). Separate \(s=(d,P_*)\) and put \(P=P_*/s\). The two reduced short factors are \(g\alpha,g\beta\) with \((\alpha,\beta)=1\) and \(\alpha,\beta\asymp D/(sg)\). Put \(D_\alpha=\sqrt{\alpha\beta}\), \(q=g\alpha\beta\), and \(\Delta=\beta h_1-\alpha h_2\). Then \((P,q)=1\). The Cauchy--Schwarz inequality, followed by Poisson in the common outer unit class, gives
\[
\sum_{(u,qm)=1}W(u/A)e_{qm}(P\Delta\bar u)
 =\frac A{qm}\sum_{k'\in\mathbb Z}\widehat W(k'A/(qm))S(P\Delta,k';qm),\qquad
 S(m,n;c)=\sum_{d\bmod c}^{*}e_c(m\bar d+nd).
\tag{2.5}
\]
The \(q=1\) sum has one term. For \(\Delta=0\), the solutions are \((h_1,h_2)=v(\alpha,\beta)\) with \(v\ne0\), giving the normalized square at most \(N^\varepsilon J/(sD)\) after summation in \(g\). For \(k'=0,\Delta\ne0\), the Ramanujan bound and divisor expansion give \(\sum_{m\asymp M_{\rm out}}|S(P\Delta,0;qm)|/(qm)\ll N^\varepsilon(q,\Delta)/q\). Use \((q,\Delta)\le(g,\Delta)(\alpha,h_1)(\beta,h_2)\). Average the first gcd in \(g\) and the latter two in \(\alpha,\beta\); for each nonzero index \(n\) the sum of \((d,n)/d\) over \(d\asymp D'\) is bounded by \(O(\tau(n))\). The outer factors then give a normalized square \(\ll N^\varepsilon J^2/(D^2 M_{\rm out})\). The resulting \(E\)-rows are
\[
F_{\rm diag}=(j-t)/2,\qquad F_{\rm zero}=j-t/2-b/2.
\tag{2.6}
\]

### 2.2. Spectral inputs and normalization

For the terms \(\Delta k'\ne0\), retain signed dyads \(|\Delta|\asymp V,\ |k'|\asymp K'\) with \(K'\ll qM_{\rm out}N^\chi/A\). A Fourier tail estimate \(\sum_{|k'|\gg KN^\chi}(1+|k'|/K)^{-L}\ll_L(1+K)N^{-(L-1)\chi}\), where \(K=qM_{\rm out}/A\), follows by comparing to the decreasing integral. It gives an arbitrarily small error by increasing \(L\). Choose scales \(J,V,K'\ge1\); a first bounded ratio dyad can be rescaled to 1 with a fixed compact cutoff. Let \(C_{\rm tr}=qM_{\rm out}\) and \(Y_o=4\pi\sqrt{PVK'}/C_{\rm tr}\). In the smooth weight replace its third variable \(c/C_{\rm tr}\) by \(\sqrt{(|\Delta|/V)(|k'|/K')}/(y/Y_o)\), where \(y=4\pi\sqrt{P|\Delta k'|}/c\). Include \(c/C_{\rm tr}\) in that weight and Fourier-separate the first two normalized variables. The resulting inverse trace has \(S/c\), with test supported at \(y\asymp Y_o\). The auxiliary Fourier frequencies are restricted to \(N^\rho\) by the seminorm estimate of [P6, (Sp.2)--(Sp.3)]. The second coefficient has the form \(\psi_2(k'/K')e(k'\xi'/K')\) on positive indices, with \(\psi_2\) smooth of compact positive support after fixing the sign.

We use the following spectral estimates. The inverse trace is [BHM, (2.11)--(2.12)] at the cusp at infinity. With Maass Fourier coefficients in the \(W_{0,it}\) expansion, write \(R_F(n)=\sqrt{|n|}\rho_F(n)\) and use weight \(1/\cosh(\pi t_F)\). For holomorphic weight \(\kappa\) write \(R_F(n)=(\Gamma(\kappa)/(4\pi)^{\kappa-1})^{1/2}n^{-(\kappa-1)/2}\psi_F(n)\), with \(\psi_F(n)\) from the \(e(nz)\) expansion. The basis is orthonormal for unnormalized hyperbolic measure. For the width-one Eisenstein coefficients use \(R_{\mathfrak a}(n,t)=\sqrt{|n|/\cosh(\pi t)}\,\rho_{\mathfrak a}(n,t)\). Inverse regular transforms at height \(T\) cost at most
\[
C_A M_{\phi,A}\frac{1+|\log Y_o|}{1+Y_o}
 \left(\frac{1+Y_o}{1+T}\right)^A,\qquad
M_{\phi,A}=\max_{m\le A+1}Y_o^m\|\phi^{(m)}\|_\infty .
\]
The exceptional transform costs the fixed seminorm times \((1+|\log Y_o|)(1+Y_o^{-2\nu})\), with \(\nu=7/64\) from [KS]. These are [P6, (Sp.8) and its exceptional companion]. The sequence large sieve at level \(q_0\) for support length \(Z\) has cost \(N^\varepsilon(T^2+Z/q_0)\|d\|_2^2\). The fixed-index cost at an index \(n_0\) coprime to \(q_0\) is \(N^\varepsilon T^\varepsilon(T^2+\sqrt{n_0}/q_0)\). The exceptional-only forms use \(T=1\) in these bounds. They hold at \(q_0=1\) and follow from [Pa, Lemmas G and H and (3.28)] in the stated normalization.

For the discrete spectrum the oldform dilation factors at fixed primitive \(q_0\mid q\) with \(u,v\mid q/q_0\) are bounded by \(N^\varepsilon(q_0/q)\sqrt{uv}\) in the product. Hecke extraction at the unramified first index \(P\) gives \(r_M\mid P\) and \(n_0=P/r_M\), as in [P6, section 3, Primitive terms and large-sieve costs]. In the product on the second side use the Hecke identity
\(\lambda(l)\lambda(k')=\sum_{e\mid(l,k'),\ (e,q_0)=1}\lambda(lk'/e^2)\).
With \(A_{|\Delta|}\) the separated fibre coefficient, write
\[
L_e=K'/(ve),\quad X_e=V/(ur_Me),\quad U_e=L_eX_e/q_0=U_1/e^2,\quad
a_m=A_{ur_Mem},\quad d_e(n)=\sum_{mk'=n}a_m\psi_2(k'/L_e)e(k'\xi'/L_e).
\]
For each use of \(A_{|\Delta|}\) select its sign \(\Delta=\pm ur_Mem\). The second coefficient in a quadratic form is conjugated. Divisor counting gives \(\|d_e\|_2^2\ll_\varepsilon N^\varepsilon L_e\|a\|_2^2\). On nonempty supports \(L_e,X_e\gg1\) and \(n\ll L_eX_e\). Cauchy--Schwarz in \(e\), the harmonic sum of \(L_e\), and the fact that each index appears in at most \(\tau(n)\) of the squared norms give
\[
\sum_e L_e^{1/2}\|A_{ur_Me\cdot}\|_2
 \ll_\varepsilon N^\varepsilon (K'/v)^{1/2}\|A_{ur_M\cdot}\|_2.
\]
Thus the complete old inverse estimate has first and second squares bounded, after the spectral-height factors, by \(1+\sqrt{P/r_M}/q_0\) and \((1+U_1)(K'/v)\|A_{ur_M\cdot}\|_2^2\), respectively. Summing the inverse transforms over the full spectrum at fixed \(q_0,u,v,r_M\) costs \(N^{\varepsilon+O(\zeta+\chi)}\) outside the exceptional factor recorded below. For the geometric improvement one restricts the regular inverse parameters and even weights to \(Q_*=N^\rho\) and retains all exceptional parameters. The discarded terms are \(O(N^{-100})\) in the normalized estimate from the same derivative bound, since \(Y_o\ll N^{O(\zeta+\chi)}\). The orders of the derivatives are chosen after \(\rho\) and the smaller outer paddings. The continuous spectrum is bounded separately by [P6, section 3, Primitive terms and large-sieve costs]. Its two density factors are \(1+V/q\) and \(1+K'/q\) in the squared accounting below, from Hecke extraction at \(P\) and the two continuous sieves. These inputs concern the original inverse level and are applicable before a subsequent geometric or layer split.

### 2.3. Exact block coordinates

In \(4E\) use ten independent coordinates
\((j,t,S,G,Q_0,U,V_d,R_M,x,k)\), with \(s=N^S,\ g=N^G,\ q_0=N^{Q_0},\ u=N^U,\ v=N^{V_d},\ r_M=N^{R_M},\ V=N^x,\ K'=N^k\). The reused letters \(u,v\) in this ledger are oldform dilations. They are distinct from the outer summation variables. Write \(z=\log_N e\) when a Hecke parameter is fixed. The derived quantities are
\[
\begin{gathered}
Q=2t-2S-G,\qquad x_0=j+t-S-G,\qquad k_0=b+t-a-2S-G,\\
R_f=(j-t+S+G)_+,\qquad m_2=\min(2j+R_f,x+2R_f),\\
D_1=((p-S)/2-Q_0)_+,\qquad B_1'=(2(Q+b-t)-(p-S)-x-k)_+,\\
\Delta_j=c_*-j,\quad \Delta_t=b/2-t,\quad
\Delta_x=x_0-x,\quad\Delta_k=k_0-k,\qquad \delta_q=Q-Q_0.
\end{gathered}
\tag{2.7}
\]
At exact scale the coordinates are nonnegative, \(0\le j\le c_*\), \(0<r_{\rm opt}\le t\le b/2,\ j<t,\ S+G\le t,\ Q_0+U,Q_0+V_d\le Q,\ x\le x_0,\ k\le k_0\). Section 6 proves \(j<t\) for retained subblocks and accounts for the deviations at integer scales. The fibres of \(\beta h_1-\alpha h_2\) are translates of \(\mathbb Z(\alpha,\beta)\). Each has \(O(1+J/D_\alpha)\) points, so on the dyad of length \(V\) the squared coefficient norm is bounded by
\(\min(J^2(1+J/D_\alpha),V(1+J/D_\alpha)^2)\) times a constant. Its exponent is \(m_2\). In either branch of the minimum, \(m_2\le2j+R_f\). As \(S+G\le t\) and \(j<t\), we also have \(R_f\le\min(j,S+G)\).

In the Cauchy square the factor \(AM_{\rm out}\), the \(A/C_{\rm tr}\) from Poisson and the separating factor \(C_{\rm tr}\) contribute \(1/(DB)\) after normalization. The number of ordered factor pairs in the \(g\)-dyad is \(O(D^2/(s^2N^G))\). Doubling the resulting exponent gives the \(4E\) prefix \(\mathcal B=2(t-b-2S-G)\). Set
\(\mathcal F=\mathcal B+2(Q_0-Q)+U+V_d+D_1+2\nu B_1'\).
The first two entries below come from the common and density parts of the complete old second square. The last two come from the geometric square in section 4, initially at \(e=1\).
\[
\begin{array}{c|l}
R_D & \mathcal F+k-V_d+m_2\\
R_O & \mathcal F+2k+x+m_2-U-2V_d-R_M-Q_0\\
R_L & \mathcal F+4j+k+x-U-V_d-R_M-Q_0\\
R_{G,\rm hi} & \mathcal F+4j+G+2k-2V_d-Q_0\\
R_{G,\rm lo} & \mathcal F+4j+2G-U+2k-2V_d-Q_0 .
\end{array}
\tag{2.8}
\]
Indeed \(2(Q_0-Q)+U+V_d\) is the squared dilation factor, \(D_1\) dominates the first density, and \(2\nu B_1'\) is the squared exceptional weight. The norm part of the old second square has exponent \(k-V_d+m_2\). The extra density is \(\log_N U_1=x+k-U-V_d-R_M-Q_0\). The length term \(J^4U_1\) and the gcd terms \(gJ^4L_1^2/q_0\), \(g^2J^4L_1^2/(uq_0)\) give the last three entries. In particular
\[
R_O-R_D=\log_N U_1,\qquad R_O-R_L=k-V_d+m_2-4j,\qquad
B_1'=\Delta_j+\Delta_x+\Delta_k.
\tag{2.9}
\]
For the last equality, inserting \(x_0,k_0\) in the argument of the positive part gives \(c_*-j\), and all three deficits are nonnegative.

### 2.4. Common rows, gcd rows, and grouping in the Hecke parameter

For the common diagonal write \(D_1=((p-S)/2-Q+\delta_q)_+\). Since \(U\le\delta_q\), its level contribution is bounded by \(((p-S)/2-Q)_+\) via \((y+\delta_q)_+-\delta_q\le y_+\). The \(k\)-slope of the rest is at least \(1-2\nu>0\), so set \(k=k_0\). The function \(m_2+2\nu B_1'\) increases up to \(x=2j-R_f\) and decreases weakly after it. This point lies in \([0,x_0]\), since \(R_f\le j\) and \(x_0-(2j-R_f)=(t-S-G-j)_+\). Its substitution and the inequality
\(((p-S)/2-Q)_+\le(p/2-2t)_++3S/2+G\)
leave the nonpositive residual \(-7S/2-G\) after using \(R_f\le S+G\). Thus
\[
R_D\le 2j+3t-a-b+(p/2-2t)_++2\nu(c_*-j)+2\nu(t-j).
\tag{2.10}
\]
The slopes in \(j,t\) are positive, including on either side of the positive-part switch. At \(j=c_*,t=b/2\) this is
\[
D=a+\tfrac52 b-2p+(p/2-b)_++\tfrac7{32}(p-a-b/2).
\tag{2.11}
\]
For the continuous spectrum the raw row is \(\mathcal B+2j+R_f+k+(x-Q)_++(k-Q)_+\). Inserting \(x_0,k_0\), using \((x_0-Q)_+\le S\), and dropping the residual \(-4S-2G\), gives \(2j+3t-a-b+(b-a-t)_+\). The endpoints in \(j,t\) are increasing and the final positive part is zero since \(a>b/2\). The continuous corner is \(D_c=a+5b/2-2p\).

For the high gcd row use \(Q_0+U\le Q\) and \(\mathcal B-Q=-2b-2S-G\). For the low gcd row use \(Q_0+D_1=(p-S)/2\) and \(\mathcal B-2Q=-2t-2b\). In both cases \(B_1'\le c_*+t+\Delta_k\), by \(x\ge0\) and \(x_0=j+t-S-G\), so increasing \(k\) to \(k_0\) is allowed by the slope \(2-2\nu\). In order, the residuals are \(-6S-2G-V_d\) and \(-9S/2-V_d\). The remaining expressions \(4j+2t-2a+2\nu(c_*+t)\) and \(4j-2a+p/2+2\nu(c_*+t)\) have increasing endpoint slopes. Thus define
\[
G_{\rm hi}=4c_*+b-2a+\tfrac7{32}(c_*+b/2),\qquad
G_{\rm lo}=4c_*-2a+p/2+\tfrac7{32}(c_*+b/2).
\tag{2.12}
\]

If \(U_1<1\), (2.9) bounds the whole inverse estimate by the common diagonal up to a constant. If \(U_1\ge1\), put \(e_*=U_1^{1/4}\). Group \(e>e_*\) as one polynomial with support \(O(q_0U_1^{1/2})\); the norm inequality of section 2.2 applies to the group. The row is bounded by \(R_D+\frac12\log_N U_1\), up to fixed-ratio constants. In that expression
\((3/2)Q_0+U/2+D_1\le(3/2)Q\) on the high side and \(\le(p-S)/2+Q/2\) on the low side. Use \(m_2\le2j+S+G\). Substitution of the four deficits gives a common nonpositive remainder
\[
-\tfrac{73}{32}\Delta_j-\tfrac{41}{32}\Delta_k-\tfrac9{32}\Delta_x-\tfrac12V_d-\tfrac12R_M
\]
plus, respectively,
\[
a+\tfrac72b-\tfrac52p-3\Delta_t-\tfrac{11}2S-\tfrac52G,\qquad
a+\tfrac52b-2p-\Delta_t-4S-\tfrac32G .
\tag{2.13}
\]
For the small group \(e\le e_*\), \(4z\le\log_N U_1\) and \(\log_N U_e=\log_N U_1-2z\ge0\). This last test will be applied to the actual grouped scale.

## 3. The complete inverse estimate at low level and at small lift

### 3.1. Low singleton density

For \(Q_0\le(p-S)/2\) the fixed-level complete inverse estimate in section 2.2 applies with \(Q_0+D_1=(p-S)/2\), including equality and \(q_0=1\). The old density row is
\(\mathcal B-2Q+Q_0+D_1+2k+x+m_2-V_d-R_M+2\nu B_1'\).
Using \(m_2\le2j+S+G\) cancels \(U\) and gives
\[
R_O\le a+\tfrac72 b-\tfrac52p
-\tfrac{89}{32}\Delta_j-\Delta_t-\tfrac{25}{32}\Delta_x
-\tfrac{57}{32}\Delta_k-\tfrac92 S-2G-V_d-R_M .
\tag{3.1}
\]
For example the pre-deficit expression, with \(x_0,k_0\) substituted, is \(3j+t-2a+p/2+2\nu\Delta_j-9S/2-2G-V_d-R_M\). Returning \(x,k\) to their actual endpoints costs \(-(1-2\nu)\Delta_x-(2-2\nu)\Delta_k\). This proves all the stated coefficients. The full old spectrum already sums the Hecke parameters. If \(U_1<1\), \(R_O\le R_D\) by (2.9). The complete inverse estimate thus covers this range without the low-level geometric length row.

### 3.2. High singleton density and the corrected lift relation

For \(Q_0>(p-S)/2\), \(D_1=0\). Put \(r=R_L\) at \(e=1\), and define \(\ell=t-S-G-2j\). Direct substitution gives
\[
\begin{aligned}
r&=-2b-2S-G-\delta_q+4j+k+x-R_M+2\nu B_1'\\
 &=4a+5b-5p-\tfrac{153}{32}\Delta_j-2\Delta_t
 -\tfrac{25}{32}(\Delta_x+\Delta_k)-5S-3G-R_M-\delta_q .
\end{aligned}
\tag{B}
\]
The top value of \(2\ell+8(a+b)-9p\) at \(j=c_*,t=b/2\) and \(S=G=0\) is \(4a+5b-5p\). The displacement from this value is \(4\Delta_j-2\Delta_t-2S-2G\). Subtracting (B) gives the exact relation
\[
2\ell+8(a+b)-9p-r=\tfrac{281}{32}\Delta_j
 +\tfrac{25}{32}(\Delta_x+\Delta_k)+3S+G+R_M+\delta_q .
\tag{C}
\]
In inequality form this reads \(\ell\ge9p/2-4(a+b)+r/2\). The factor \(1/2\) on \(r\) must be included when rearranging the inequality. For illustration, at \(P_2\) take \(j=385/3037,\ t=2j,\ Q_0=Q=2t,\ x=x_0,\ k=k_0\), with \(S=G=U=V_d=R_M=0\). Then \(\ell=0,\ r=43/3037,\ R_O=-71/3037\) and equality holds in (C). The bound obtained by replacing \(8(a+b)-9p\) by \(4(a+b)-9p/2\) fails there, and also fails under a sufficiently small equal inward change with \(j=c_*,t=2j,Q_0=Q\).

Since \(Q=t-S+(t-S-G)\ge Q_0\), high density gives
\[
\ell+j=t-S-G-j>(p+S)/2-t-j
\ge \tfrac32p-a-\tfrac32b+S/2\ge \frac{613}{6074}.
\tag{3.2}
\]
For the last inequality the four parent values of \(3/2-a-3b/2\) are \(5/22,37/363,613/6074,1/3\). Under (2.2) the expression increases by \(\lambda+3\mu/2+\delta_0\). Thus \(R_f=0\), and \(\max(\ell,-j)=\ell\). More generally the difference in (2.9), the upper bound \(m_2\le2j+R_f\), and \(k=k_0-\Delta_k\) yield
\[
R_O\le r+b-a+\ell+(-\ell-j)_+-S-V_d-\Delta_k
 =r+b-a+\max(\ell,-j)-S-V_d-\Delta_k .
\]
Use (3.2) and (C). With \(\ell_0=1/200\), the complete inverse estimate in the branch \(\ell\le\ell_0\) satisfies
\[
R_O\le3\ell+7a+9b-9p-S-V_d-\Delta_k\le-\frac{5089}{607400}.
\tag{3.3}
\]
To see the global constant directly, \(7a+9b=(2615/3037)(5a+2b)+(31/3037)(264a+713b)\). At the parent its maximum minus \(9\) is \(-71/3037\), and the expression \(7a+9b-9p\) decreases by \(7\lambda+9\mu+7\delta_0\). Adding \(3/200\) proves (3.3). This leaves the complementary branch \(\ell>\ell_0\), where the lifting ratio \(D_\alpha/J^2\gg N^{\ell_0}\) is fixed directly. The earlier sum restriction supplied both a negative low geometric length row and a positive lifting margin on high active blocks. The two complete inverse replacements and the direct lifting test supply these two requirements on the enlarged region.

## 4. High-level geometry and signed folding

### 4.1. Forward square and the unsigned estimates

In the geometric branch the positive forward Maass trace uses
\(h_Q(t)=\exp(1-(t/Q_*)^2)(t^2+1/4)/(1/4-\nu^2)\). It dominates the retained spectral weight on the regular and exceptional range and is nonnegative on the full unitary range. The continuous contribution is nonnegative. For each retained even \(\kappa\) use Petersson with geometric multiplier \(2\pi(\kappa-1)i^{-\kappa}\) in the normalization of section 2.2. Each second square is bounded by \(Q_*^{O(1)}\|d_e\|_2^2\) and the absolute value of a geometric quadratic form. The forward kernels \(\mathcal H=\phi_+\) or \(J_{\kappa-1}\) satisfy, by [P6, section 3, Uniform kernel estimates] and [P9, (3.1)],
\[
|(y\partial_y)^j\mathcal H(y)|\ll_j Q_*^{C_j}y^\sigma\ (y\le1),\qquad
\mathcal H(y)=y^{-1/2}\sum_{\pm} e^{\pm iy}\psi_\pm(y),\quad
|y^j\psi_\pm^{(j)}(y)|\ll_j Q_*^{C_j}\ (y\ge1).
\tag{4.1}
\]
Here \(\sigma=2\) for the Maass test and \(\sigma=1\) is uniform for all retained holomorphic weights, including two. The Maass small-argument estimate follows by shifting the Bessel integral to \(\Im t=-1\), with the zero at \(-i/2\) cancelling the pole. The holomorphic estimate follows from the Bessel series. The large-argument symbol bounds use the two oscillatory saddles, with a quadratic coordinate in a neighborhood of each saddle and integration by parts on its complement.

For a fixed \(e\) abbreviate \(L=L_e,\ X=X_e\). On a layer \(c=q_0l,\ l\asymp H\), put \(\Omega_H=U_e/H\). Two Poisson summations in the variables of the short \(k'\)-polynomials, followed by replacing the unit by its negative, give
\[
\sum_{q_0\mid c}\frac{L^2}{c}\sum_{m,m'}a_m\overline{a_{m'}}
 \sum_{d\bmod c}^{*}\!
 \sum_{\substack{r'\equiv m\bar d\ (c)\\s'\equiv-m'd\ (c)}}\!
 \iint \psi_2(x')\psi_2(y')\mathcal H(4\pi L\sqrt{mm'x'y'}/c)
 e\bigl(-(Lr'/c-\xi')x'+(Ls'/c-\xi')y'\bigr)\,dx'\,dy'.
\tag{4.2}
\]
In high density, \((p-S)/2-x_0\ge3p/2-a-3b/2+S/2+G\ge613/6074\). As \(X_1=N^{x-U-R_M}\) and \(x\le x_0\), the ratio \(q_0/X_1\) exceeds a fixed power of \(N\). In particular \(q_0>2X_1\) for large \(N\), with room for support constants, and neither Poisson frequency is zero on any high layer.

For nonzero \(r',s'\) put \(d_*=(m,m',c)\) and \(v'=(r's'+mm')/c\). Division by \((m,c)\) and \((m',c)\) in the congruences gives at most \(d_*\) unit lifts and \(v'\in d_*\mathbb Z\). For \(v'\) in an interval of length \(D_v\), factor the nonzero integer \(cv'-mm'=r's'\), with a divisor cost. The total lift count is \(O_\varepsilon(N^\varepsilon(D_v+d_*))\). The variables may be restricted to polynomial size. For instance, \(c>N^{1000}\) is bounded before Poisson using \(|\mathcal H(4\pi\sqrt{nn'}/c)|\ll Q_*^{O(1)}\sqrt{nn'}/c\) and the Weil--Estermann estimate. The resulting modulus sum is \(O(N^{-100}L\|a\|_2^2)\) since \(n,n'\ll N^5\). Frequency tails in (4.2) are bounded by repeated integration by parts.

When \(\Omega_H>N^{C\rho}\) for a sufficiently large fixed \(C\), only the matching oscillatory branches have a stationary point. On these branches \(|\widetilde r|,|\widetilde s|\asymp X\), where \(\widetilde r=r'-c\xi'/L\) and \(\widetilde s=s'-c\xi'/L\). With \(y'=x'w^2\), \(M_1=\sqrt{mm'}\), and the saddle sign \(\sigma_1\in\{-1,1\}\), the phase divided by \(2\pi\) is
\[
\frac{Lx'}c\left(\widetilde s(w+\sigma_1 M_1/\widetilde s)^2
                                      -\widetilde r-M_1^2/\widetilde s\right).
\]
If \(|\widetilde r+M_1^2/\widetilde s|\gg N^{C'\rho}c/L\), split into a neighborhood of the saddle of radius a small multiple of \(\sqrt{|\widetilde r+M_1^2/\widetilde s|/|\widetilde s|}\) and its dyadic complement. In the first region the derivative in \(x'\) is at least a constant times \(L|\widetilde r+M_1^2/\widetilde s|/c\). In the complement integration in \(w\) gains powers of the inverse of \((LX/c)\) times the squared normalized distance to the saddle. Repeating the integrations makes these terms negligible. For the retained terms,
\[
\widetilde r\widetilde s+M_1^2
 = c\frac{\widetilde s}{s'}\left(v'-\frac{\xi'}L(s'-M_1^2/\widetilde s)\right)
\]
places \(v'\) in an interval of length \(O(N^{O(\rho)}X/L)\). The quadratic integral costs \(O(N^{O(\rho)}\Omega_H^{-1/2})\) by the oscillatory integral estimate for a quadratic phase with bounded-variation amplitude. Together with the kernel amplitude this gives \(O(N^{O(\rho)}\Omega_H^{-1})\). When \(\Omega_H\le N^{C\rho}\), integration in the two linear variables gives \(|r'|,|s'|\ll N^{O(\rho)}c/L\), so \(D_v\ll N^{O(\rho)}c/L^2\), and the kernel costs \(O(N^{O(\rho)}\min(1,\Omega_H^\sigma))\). Nonmatching zero frequencies are negligible in the large-\(\Omega_H\) range. The length part of the layer is therefore bounded by \(N^{\varepsilon+O(\rho)}J^4H\) in the large range and by \(N^{\varepsilon+O(\rho)}J^4H\min(1,\Omega_H^\sigma)\) in the rest. Summing gives the length bound \(N^{\varepsilon+O(\rho)}J^4U_e\), with a logarithmic count of layers allowed. In the genuinely large range the individual layer gains \(\Omega_H^{-1}\) relative to \(J^4U_e\).

For the gcd part expand \((m,m',q_0l)=\sum_{d\mid(m,m',q_0l)}\varphi(d)\). Each \(d\mid(m,m')\) forces \(d/(d,q_0)\mid l\). If it occurs in the layer, there are \(\ll H(d,q_0)/d\) such multiples. The sum is therefore \(\ll N^\varepsilon H(m,m',q_0)\), and \((m,m',q_0)\le g(m,m',\alpha\beta)\). For \(d\mid\alpha\beta\), the support of \(d\mid m\) forces \(ud\mid\Delta\), and the \((ud,\alpha)\) and \((ud,\beta)\) parts divide the two opposite nonzero frequency coordinates. Counting their multiples gives \(\sum_{d\mid m}|a_m|\ll J^2/(ud,\alpha\beta)\). At a prime with \(A_1=v_l(\alpha\beta)\), \(B_1=v_l(u)\), the local divisor sum obeys
\[
\sum_{i=0}^{A_1}\varphi(l^i)l^{-2\min(A_1,B_1+i)}
 \ll l^{-\min(A_1,B_1)} .
\]
For \(i\le(A_1-B_1)_+\) use the decreasing powers \(l^{-i-2B_1}\) when \(B_1\le A_1\), and for larger \(i\) sum the increasing powers \(l^{i-2A_1}\). If \(B_1>A_1\), the bound follows by summing \(l^{i-2A_1}\) over the full interval. Thus the weighted gcd average is \(\ll N^\varepsilon gHJ^4/(u,\alpha\beta)\le N^\varepsilon g^2HJ^4/u\). Ignoring the \(u\) saving gives \(N^\varepsilon gHJ^4\).

For completeness, if the low-level gcd estimate is used, a single zero \(r'=0\) requires \(c\mid m\). The nonzero \(s'\) lie in multiples of \((m',c)\), and their multiplicity is at most that gcd. In the frequency box their total multiplicity is \(O(N^{O(\rho)}c/L)\). Summation over moduli dividing \(m\), and \(\sum_{q_0\mid m}|a_m|\ll J^2g/(uq_0)\) from \(q_0u\mid g\alpha\beta\), give cost \(\ll N^{\varepsilon+O(\rho)}LJ^4g/(uq_0)\). A double zero requires both divisibilities, has at most \(\varphi(c)\) lifts, and costs \(\ll N^{\varepsilon+O(\rho)}L^2J^4g/(uq_0)\), using only one of the support savings. Both fit the improved gcd estimate as \(L\gg1\). This proves the gcd and length entries of (2.8). At fixed \(e\) the geometric gcd and length squares have a factor \(e^{-2}\) relative to \(e=1\).

### 4.2. Separation for the signed estimate

Write \(w=\log(\sqrt{mm'x'y'}/X)\) and cut off a fixed compact \(w\)-interval containing all ratios in (4.2). As a function \(B(w)\) of this variable the kernel satisfies, for \(\Omega_H\ge1\),
\(\|B\|_2\ll Q_*^{O(1)}\Omega_H^{-1/2}\) and
\(\|B''\|_2\ll Q_*^{O(1)}\Omega_H^{3/2}\).
Cauchy--Schwarz below \(|\tau|=\Omega_H\) and, using the second derivative, above it bounds
\(\int(1+|\tau|)|\widehat B(\tau)|\,d\tau\ll Q_*^{O(1)}\Omega_H\).
For \(\Omega_H\le1\), split at 1 and use (4.1) to obtain \(Q_*^{O(1)}\Omega_H^\sigma\). The factor \(e^{i\tau w}\) separates into powers of \(m,m',x',y'\). A fibre power on its fixed positive ratio interval has additive Fourier \(L^1\) norm \(O((1+|\tau|)^{1/2})\), by Cauchy--Schwarz below \(1+|\tau|\) and the first derivative above it. Its linear difference then separates in the two original frequency variables. The other fibre gives the second square root of \(1+|\tau|\). A sharp integer difference endpoint uses the separate half-integer construction in section 2.1. Thus the total separation weight \(\mathcal M_H\) is \(\ll N^{\varepsilon+O(\rho)}\Omega_H\), and
\[
H\mathcal M_H\ll N^{\varepsilon+O(\rho)}U_e.
\tag{4.3}
\]
The physical weights in the two integration variables are bounded and remain supported in fixed positive compact intervals. Primitive completion evaluates the weights themselves on this support.

### 4.3. CRT lifts, primitive characters, and local Parseval

Work on a fixed modulus \(c=q_0l\) in (4.2), with \(l\asymp H\). For each packet put \(d_i=(m_i,c)\), \(m_i=d_i z_i\), \(c_i=c/d_i\), and \(c'=c/[d_1,d_2]\). Divide the two Poisson frequencies by \(d_i\), giving \(R_i\). The required unit residue exists exactly when \(R_i,z_i\) are units modulo \(c_i\) and \(R_1R_2\equiv-z_1z_2\pmod{c'}\). In that case it is fixed modulo \([c_1,c_2]=c/(d_1,d_2)\), and the reduction on unit groups gives \(\varphi(c)/\varphi(c/(d_1,d_2))\) lifts. Character orthogonality modulo \(c'\) splits into primitive averages at \(f\mid c'\), each divided by \(\varphi(f)\) and weighted by \(\varphi(f)/\varphi(c')\). The product of this density and the lift number is \(\ll N^\varepsilon d_1d_2 f/c\). This holds for an empty primitive family as well.

At primes dividing \(c_i\) outside \(f\), expand the unit masks by Mobius inversion. Write the physical mask as \(R_i=b_iR_i'\) with \((b_i,f)=1\). For a fibre mask use \(1_{a\mid z_i}=a^{-1}\sum_{v\bmod a}e(vz_i/a)\), which separates into linear phases since
\(z_i=\sigma_i(\beta h_{i,1}-\alpha h_{i,2})/D_i\) with \(\sigma_i=\pm1\) and \(D_i=ur_Med_i\). The total mask cost is \(N^\varepsilon\). Set \(Y_i=c/(Ld_i)\), \(\tau_f(\chi)=\sum_{v\bmod f}\chi(v)e_f(v)\), and \(F=c/f\). Primitive Poisson on the physical sums gives factors \(Y_i\tau_f(\chi)/(b_if)\), with an extra \(\chi(-1)\) on the first side. This cancels \(\bar\chi(-1)\) from the product congruence, leaving \(\chi(b_1b_2)\) from the masks. To verify the completion, apply \(\sum_{v\bmod f}\chi(v)e_f(kv)=\bar\chi(k)\tau_f(\chi)\), including the vanishing for nonunit \(k\). The dual weights are bounded on positive compact dilates with lengths \(\Lambda_i=fb_i/Y_i\), and vanish if no positive integer lies in the support. For \(f=1\), ordinary Poisson gives the same formula. The dual product \(x'=k_1k_2\) has divisor-bounded multiplicity and support of length \(O(M)\), where
\[
M=L^2d_1d_2b_1b_2/F^2,\qquad
\frac{L^2}{c}\frac{\varphi(c)}{\varphi(c/(d_1,d_2))}
 \frac{\varphi(f)}{\varphi(c')}\frac{Y_1Y_2}{b_1b_2 f}
 \ll_\varepsilon \frac{N^\varepsilon}{b_1b_2}.
\tag{4.4}
\]

Factor \(f=f_\alpha f_\beta T\) by the disjoint prime supports of \(\alpha,\beta\) and their complement. The product rule for coprime moduli \(A,B\) is \(\tau_{AB}(\chi_A\chi_B)=\chi_A(B)\chi_B(A)\tau_A(\chi_A)\tau_B(\chi_B)\). On the \(T\) factor replace each \((\tau_T(\chi)/\sqrt{T})\bar\chi(z_i)\) by \(T^{-1/2}\sum_{t_i\bmod T}\chi(t_i)e_T(t_i z_i)\). Put \(D'=f_\alpha f_\beta\). Inverting the induction of characters by Mobius inversion changes the primitive character average on this factor to
\[
\frac1{\varphi(T)}\sum_{d\mid T}\mu(T/d)\varphi(d)
  1_{x'\equiv D'^2b_1b_2t_1t_2\ (d)},\qquad
(t_1t_2x',T)=1.
\tag{4.5}
\]
The exponential phases on this factor separate in the two \(h_{i,j}\) because \(D_i\) is fixed on the packet.

At a prime \(l\mid\alpha\) put \(A_1=v_l(\alpha)\), \(s_1=v_l(f)\), \(D_i'=v_l(D_i)\) and \(r_i=(s_1+D_i'-A_1)_+\). The vertices are the classes of \(h_{i,1}\) modulo \(l^{D_i'}\) and \(h_{i,2}\) modulo \(l^{r_i}\), with an edge when \(\beta h_{i,1}\equiv\alpha h_{i,2}\pmod{l^{D_i'}}\). A second vertex fixes the first. Eligible first classes are multiples of \(l^{\min(A_1,D_i')}\), and have degree \(l^{r_i-(D_i'-A_1)_+}\). Within an edge \(z_i\) modulo \(l^{s_1}\) depends only on the first variable, since the change in the second numerator is divisible by \(l^{s_1+D_i'}\). For \(l\mid\beta\) exchange the two variables. At other primes of \(D_i\), the compatibility is a bijection of the two equal-modulus classes. Form the product of these graphs using CRT. If \(n_1,n_2\) are the actual populations of the signed nonzero intervals at the vertices, then
\[
\sum_{\rm edges}\sqrt{n_1n_2}
 \le\left(\sum_{\text{first vertices}}\deg(v)n_1(v)\right)^{1/2}
     \left(\sum_{\text{second vertices}}\deg(v)n_2(v)\right)^{1/2}.
\]
The count of eligible nonzero integers divisible by \(d\) is \(O(J/d)\), including the zero count when \(d\) exceeds the support. The local residual on each side is \(l^{(r_i-D_i')/2}\), since \((D_i'-A_1)_++\min(A_1,D_i')=D_i'\). The two fibres give the combined local factor \(l^{(r_1+r_2-D_1'-D_2')/2}\) with a global factor \(J^2\).

For fixed edges, on the \(\alpha\)-side let \(B_\alpha(x')\) be the primitive average in \(\chi_\alpha\) with the Gauss square of modulus one, the fixed unit twists, the two \(\bar\chi_\alpha(z_i)\) fibre sums, and the factor \(\bar\chi_\alpha(x')\). Extend it by zero on nonunits. Parseval on the unit group bounds its mean square over residue classes by the product energy divided by \(\varphi(f_\alpha)\), since the Gauss multiplier has modulus one. Multiply a normalized product congruence by \(D_1D_2\) and reduce modulo \((f_\alpha,\alpha)\). Since \(\beta\) is a unit there, the resulting congruence compares the products \(h_{1,1}h_{2,1}\) in that modulus. Each such product is nonzero of size \(O(J^2)\), and in one residue class there are \(O(1+J^2/(f_\alpha,\alpha))\) possible values, each with divisor-bounded multiplicity. Therefore
\[
\|B_\alpha\|_{\rm mean,2}^2
 \ll_\varepsilon \frac{N^\varepsilon}{f_\alpha}
  n_{1,\alpha}n_{2,\alpha}\left(1+\frac{J^2}{(f_\alpha,\alpha)}\right).
\tag{4.6}
\]
The same estimate for \(B_\beta\) uses the second variables and \((f_\beta,\beta)\). Here \(n_{i,\alpha}\) and \(n_{i,\beta}\) are the respective populations for fibre \(i\) on its fixed edges. The condition \(\ell>\ell_0\) gives \(J^2\ll D_\alpha\asymp\alpha\asymp\beta\), so the product of the two collision factors after square roots is \(O(\sqrt{\alpha\beta/(f,\alpha\beta)})\). On a progression \(x'\equiv v\pmod d\) in (4.5), both periods are coprime to \(d\). Cauchy--Schwarz and separate summation of the periodic squares give
\[
\sum_{x'\equiv v\ (d)}|b(x')B_\alpha(x')B_\beta(x')|
\ll N^\varepsilon(M/d+\max(f_\alpha,f_\beta))\|B_\alpha\|_{\rm mean,2}\|B_\beta\|_{\rm mean,2},
\]
where \(b(x')\) is the bounded-divisor dual-product coefficient. Indeed a sum of squares with period \(f_\alpha\) is bounded by \((M/d+f_\alpha)\) times its mean square, and likewise for \(f_\beta\). The coefficient of this progression is \(O(N^\varepsilon d/T)\), the \(t_1,t_2\) sum costs \(T^2\), and the two Gauss expansions cost \(1/T\). The resulting factor is \(N^\varepsilon(M+T\max(f_\alpha,f_\beta))\).

For the prime-power simplification let \(v_i=v_l(d_i)\) and \(\xi=v_l(c)-A_1\) at \(l\mid\alpha\beta\), with \(A_1=v_l(\alpha\beta)\). Relative to \(1/D_\alpha\), the graph, Parseval and collision factors contribute exponent \((s_1-A_1)/2\) when \(s_1\ge A_1\). When \(s_1<A_1\), writing \(u_1=A_1-s_1\), they contribute \(u_1-\frac12(\min(u_1,D'_1)+\min(u_1,D'_2))\). These follow by adding the graph exponent, \(-s_1/2+(A_1-\min(s_1,A_1))/2\), and the \(A_1/2\) from comparison with \(1/D_\alpha\). The main part from \(M\) adds \(v_1+v_2-2v_l(F)\), and \(b_1b_2\) cancels in (4.4). The divisibility \(f\mid c'\) gives \(D_i'\ge v_i\) and \(v_i\le v_l(F)\). If \(s_1\ge A_1\), the exponent is at most \(\xi_+/2\). If \(s_1<A_1\), use \(v_l(F)=u_1+\xi\) and maximize \(v-\min(u_1,v)/2\) at \(v=u_1+\xi\) for both \(i\). The bound is then \(\xi_+/2+(-\xi)_+\) for either sign of \(\xi\). Off the support of \(\alpha\beta\) the main part has nonpositive exponent by \(d_1d_2\mid F^2\). In the progression part discard \(1/(b_1b_2)\), and bound the graph and Parseval exponent by \(\xi_+/2+(-\xi)_++v_l(F)\). For \(s_1<A_1\) this follows from \(u_1\le(-\xi)_++v_l(F)\), and the other case follows from \(s_1\le v_l(c)\). Finally \(T\max(f_\alpha,f_\beta)\le gl\max(\alpha,\beta)\ll gHD_\alpha\), by restricting \(c\mid g\alpha\beta l\) to the prime supports that occur in the product on the left.

Thus, setting \(\Gamma_c=\alpha\beta/(c,\alpha\beta)\) and \(E_c=\prod_{l\mid\alpha\beta}l^{(v_l(c)-v_l(\alpha\beta))_+}\), we obtain the individual packet bound
\[
|\mathcal G_{d_1,d_2,f}(c)|
 \ll_\varepsilon N^\varepsilon\mathcal M_H J^2
    \frac{\Gamma_c\sqrt{E_c}}{D_\alpha}(L^2+FgHD_\alpha).
\tag{4.7}
\]
Here the two Poisson prefactors and all character densities have been included. On the layer \(\Gamma_c\le q/q_0\) and \(E_c\le g l_{\rm sh}\), where \(l_{\rm sh}\) is the part of the layer integer \(l\) supported on primes of \(\alpha\beta\). Summing over multiples of each possible shared part gives
\(\sum_{l\asymp H}\sqrt{l_{\rm sh}}\ll H\prod_{p'\mid\alpha\beta}(1-p'^{-1/2})^{-1}\ll_\varepsilon HN^\varepsilon\).
The last inequality follows by treating finitely many primes separately and using \((1-p'^{-1/2})^{-1}\le(p')^\varepsilon\) at the other primes. Together with (4.3), this gives the signed primary layer
\(N^{\varepsilon+O(\rho)}U_e L^2 J^2 (q/q_0)\sqrt g/D_\alpha\).

## 5. Activity, conductor switching, and the weight-two splice

From now on take high density and \(\ell>\ell_0\). The common diagonal and the grouped large-\(e\) range are covered by section 2.4. For the remaining \(e\), \(U_e\ge1\). The lift bound gives \(\|a_e\|_2^2\ll J^2\), because two representations of an exact difference differ by a multiple of \((\alpha,\beta)\), whose nonzero step is larger than the signed intervals for large \(N\).

### 5.1. Activity and nonunits

Take a positive tolerance \(\epsilon_*\), chosen in section 6. If \(r<-\epsilon_*\), the unsigned length bound gives the row \(r-2z<-\epsilon_*-2z\) and the gcd row is paid independently. On the remaining blocks \(r\ge-\epsilon_*\). Set the nonunit cutoff \(\tau=5/88\). The high corner \(4a+5b-5p\) has parent maximum \(157/3037\) and decreases by \(4\lambda+5\mu+4\delta_0\). From (B),
\[
r\le 4c_*-(p-b)-\tfrac{153}{32}\Delta_j
=4j-(p-b)-\tfrac{25}{32}\Delta_j .
\]
Since \(p-b=1-b_0+\mu\ge5/11\), activity gives \(j\ge5/44-\epsilon_*/4>5/88\) for the tolerances below.

If \(\log_N d_i\ge\tau\), count the pairs with \(d_i\mid\beta h_1-\alpha h_2\). The coprime divisors \((d_i,\alpha)\) and \((d_i,\beta)\) force multiples in the first and second variable, respectively. After division, the remaining congruence is a single residue condition in either variable modulo \(d_i/((d_i,\alpha)(d_i,\beta))\). Its coefficients are units there, as can be checked at each prime power by removal of the forced divisors. Thus the count is \(O(J^2/d_i+J)\). Applying this to the length count in section 4.1, with the gcd part paid by its independent bound, gives
\[
R_{\rm nu}=r-2z-\min(\log_N d_i,j)
 \le-\frac{1369}{267256}-2z.
\tag{5.1}
\]
The margin is \(5/88-157/3037=1369/267256\).

Use \(h=\log_N(H/U_e)\), so \(\log_N\Omega_H=-h\). The large-\(\Omega_H\) length estimate permits discarding those layers for which \(\Omega_H>N^{C\rho}\) and \(-h>r+\epsilon_*\). The contribution then has row \(r-2z+h<-\epsilon_*-2z\) with gcd paid separately. Thus the retained near layers satisfy
\[
-h\le\max(0,r)+\mathrm{pad}_\Omega
\tag{5.2}
\]
where \(\mathrm{pad}_\Omega\) can be taken of size \(O(\epsilon_*+\rho)\) plus the scale padding. In the exact dyadic bookkeeping one can use \(\mathrm{pad}_\Omega=\max(\epsilon_*,C\rho)\) before fixed-ratio errors.

Let \(\Gamma=\log_N(X_e/L_e)=x-k+V_d-U-R_M\). Subtracting (B) and expanding the deficits gives
\[
\begin{aligned}
\Gamma-r={}&4p-2a-5b+2\Delta_t+\tfrac{121}{32}\Delta_j
+\tfrac{57}{32}\Delta_k-\tfrac7{32}\Delta_x\\
&+6S+3G+(\delta_q-U)+V_d.
\end{aligned}
\tag{5.3}
\]
Indeed before substituting endpoints it is \(2b+2S+G+\delta_q-4j-2k+V_d-U-2\nu B_1'\). The parent minimum of \(4p-2a-5b\) is \(342/3037\), and it increases by \(2\lambda+5\mu+3\delta_0\). Activity and (B) give \(\Delta_x\le (157/3037+\epsilon_*)/(25/32)\). Since \(\delta_q\ge U\),
\[
\Gamma-r\ge\frac{7451}{75925}-\frac7{25}\epsilon_*,
\qquad
\Gamma+h\ge\frac{7451}{75925}-\frac{32}{25}\epsilon_*-\mathrm{pad}_\Omega>\frac5{88}.
\tag{5.4}
\]
The second bound uses \(r-\max(0,r)\ge-\epsilon_*\). The unpadded physical surplus is \(7451/75925-5/88=276063/6681400\). In a small nonunit packet both \(\log_N d_i<5/88\), so \(\log_N(c/L_e^2)=\Gamma+h+O(1/\log N)\) implies \(c\gg L_e^2d_i\). The same packet has \(f\le c/d_i\), so \(Y_i=c/(L_ed_i)\gg\sqrt f\).

### 5.2. Conductor switching and the progression remainder

Use the primitive-character expression before folding, for a separated small nonunit packet. For the fourth moment of each fibre factor, first choose the two input pairs on one side of its product congruence. Since \(d_i<J\), there are \(O((J^2/d_i)^2)\) choices by the congruence count above. Multiply the normalized product congruence by \(D_i^2\), then reduce modulo \((f,\alpha)\) and \((f,\beta)\). The two resulting nonzero products of the relevant signed variables have sizes \(O(J^2)\). Their possible values and representations have count at most
\[
N^\varepsilon(1+J^2/(f,\alpha))(1+J^2/(f,\beta))
\]
by residue and divisor counting. Orthogonality proves the stated count as a fourth-moment upper bound after multiplication by the first pair of choices. The product of the collision factors, taken to power \(1/2\) after the two fibre fourth roots, is \(O(\sqrt{\alpha\beta/(f,\alpha\beta)})\) by the lift bound.

For a physical sum after a Mobius mask \(b_i\), put \(Y=Y_i/b_i\). Primitive completion gives magnitude prefactor \(Y/\sqrt f\) and dual length \(T'=f/Y\). The character fourth moment for bounded coefficients in a positive interval of that length is \(O_\varepsilon(N^\varepsilon(T')^2(1+(T')^2/f))\), by fixing one integer product and counting congruent products with divisors. It holds with the same average denominator when restricted to primitive characters. An empty dual interval contributes zero. Multiplying the fourth root by the prefactor gives
\[
\|R_{i,b_i}\|_4\ll N^\varepsilon(\sqrt{Y_i/b_i}+f^{1/4})
\ll N^\varepsilon\sqrt{Y_i}
\]
by (5.4). The case \(f=1\) is ordinary Poisson with the same bound. The mask sum costs \(N^\varepsilon\) by Minkowski. Apply Holder to the two fibre and two physical factors, and multiply by the lift-density cost and \(L_e^2/c\). The product of the \(d_i,Y_i\) factors is
\[
\frac{L_e^2d_1d_2f}{c^2}\frac{J^2}{\sqrt{d_1d_2}}\sqrt{Y_1Y_2}
=\frac{L_eJ^2}{F}.
\]
Also \(\alpha\beta/(f,\alpha\beta)\le(q/q_0)F\), since \(q_0\mid c,\ f\mid c\) give \((q_0,\alpha\beta)/(f,\alpha\beta)\le F\), and \(\alpha\beta/(q_0,\alpha\beta)\le q/q_0\). Thus the packet estimate, per unit separation weight, is
\(N^\varepsilon L_eJ^2 N^{\delta_q/2}/\sqrt F\).
For each \(c\) the number of divisor and conductor packets is \(O_\varepsilon(N^\varepsilon)\) in the polynomial modulus range. After summation on the layer using (4.3), write \(W=\log_N L_e=k-V_d-z\) and \(\mathrm{lf}=\log_N F\). Relative to the length square \(r-2z\), the normalized fallback row is
\[
R_{\rm fb}=r-2z+W-2j+\delta_q/2-\mathrm{lf}/2 .
\]
It is strictly below \(-\epsilon_*-2z\) if \(\mathrm{lf}>2(r+W-2j+\delta_q/2+\epsilon_*)\). Otherwise the signed estimate (4.7) is used with
\[
\mathrm{lf}\le C_f:=2(r+W-2j+\delta_q/2+\epsilon_*).
\tag{F}
\]

The signed primary row, from the last bound in section 4.3, is
\[
\begin{aligned}
R_{\rm s}
&=r-2z+2W-2j-(t-S-G)+\delta_q+G/2\\
&=\tfrac{11}2 b-3p-\tfrac{89}{32}(\Delta_j+\Delta_k)
-3\Delta_t-\tfrac{25}{32}\Delta_x-8S-\tfrac72G-2V_d-R_M-4z .
\end{aligned}
\tag{5.5}
\]
To check this expansion, before substituting endpoints the expression after (B) has \(2j+3k+x-2b-t-S+G/2\), with remaining terms \(-2V_d-R_M-4z+2\nu B_1'\). The progression remainder relative to that row has logarithmic ratio
\[
L_{\rm pr}=\mathrm{lf}+G+(h+\log_N U_1-2z)+(t-S-G)-2W .
\]
Replacing \(\mathrm{lf}\) by \(C_f\) and substituting (B), the upper expression before using the four deficits is
\(-4b-3S-G-t+4j+3k+3x-U-V_d-3R_M-2z+4\nu B_1'+h+2\epsilon_*\).
Hence
\[
\begin{aligned}
L_{\rm pr}\le{}&4a+\tfrac{17}2 b-7p+h+2\epsilon_*
-\tfrac{105}{16}\Delta_j-5\Delta_t-\tfrac{41}{16}(\Delta_x+\Delta_k)\\
&-12S-7G-U-V_d-3R_M-2z .
\end{aligned}
\tag{H}
\]
This evaluates \(R_{\rm s}+L_{\rm pr}\) without imposing a further lower bound on \(x\) or \(k\).

### 5.3. Reverse Kuznetsov on the entire far layer

For an entire layer with \(\Omega_H<1\), return to the quadratic form before double Poisson and use a smooth shell \(\omega(c/(q_0H))\). Mellin-expand the shell using \(c/(q_0H)=4\pi\sqrt{nn'}\,\Omega_H/(L_eX_e y)\), where \(y=4\pi\sqrt{nn'}/c\). On that shell insert a smooth cutoff \(\psi(y/\Omega_H)\) equal to one on the supports. For weight two the inverse test at Mellin frequency \(\tau'\) is \(\psi(y/\Omega_H)J_1(y)y^{-i\tau'}\). Its scaled derivatives of each fixed order are \(O(\Omega_H(1+|\tau'|)^C)\). For the other forward kernels (4.1) gives at least the same small-argument power, with an allowed \(N^{O(\rho)}\) factor. Same-sign inverse Kuznetsov [BHM, (2.11)] includes all positive indices \(n,n'\), including \(n=n'\), with the holomorphic, Maass and Eisenstein terms. There is no separate diagonal term in that inverse identity. It is applied to the entire shell before decomposing by packets.

The coefficient twists \(n^{i\tau'/2},(n')^{i\tau'/2}\) have the same sign, so apply Cauchy--Schwarz to the two twisted spectral polynomials. They have the same coefficient norms as the original. The regular transforms sum against the sequence sieve by (Sp.8). The exceptional part loses at most \(\Omega_H^{-2\nu}\). The factor \(1+|\log\Omega_H|\) and the fixed Mellin seminorms are absorbed by \(N^\varepsilon\) and the rapid decay of the shell transform. Thus the layer is bounded by
\[
N^{\varepsilon+O(\rho)}(1+U_e)L_e\|a_e\|_2^2\,\Omega_H^{25/32}.
\tag{5.6}
\]
Here \(25/32=1-2\nu\). In the small-\(e\) range \(U_e\ge1\) and \(\|a_e\|_2^2\ll J^2\). Relative to \(r-2z\), add \(W-2j-(25/32)h\). Before substituting endpoints the resulting expression is
\(2j+2k+x-2b-2S-G-\delta_q-R_M-V_d-3z+2\nu B_1'-(25/32)h\).
Equivalently,
\[
\begin{aligned}
R_{\rm inv}={}&a+\tfrac92 b-3p-\tfrac{25}{32}h
-\tfrac{89}{32}\Delta_j-3\Delta_t-\tfrac{25}{32}\Delta_x
-\tfrac{57}{32}\Delta_k\\
&-7S-4G-\delta_q-R_M-V_d-3z .
\end{aligned}
\tag{5.7}
\]

### 5.4. Parent-dependent cutoff

For a fixed parent define
\[
h_-=\tfrac{32}{25}(a_0+\tfrac92b_0-3),\qquad
h_+=7-4a_0-\tfrac{17}2b_0,\qquad
h_+-h_-=\frac{542-264a_0-713b_0}{50}.
\tag{5.8}
\]
The last equality follows by collecting the coefficients over the denominator 50. The parent maxima of \(4a+17b/2-7\) in the four-vertex table imply \(h_+\ge128/3037>0\) on the closure. Take \(h_*=(\max(0,h_-)+h_+)/2\) at an interior parent. Proposition 5.1 below specifies the order of the whole-layer and near-layer estimates, including the treatment of inactive blocks. Under (2.2) the subblock lower endpoint in (5.8), with \(3\) replaced by \(3p\), decreases by \((32/25)(\lambda+9\mu/2+5\delta_0/2)\). The upper endpoint, with \(7\) replaced by \(7p\), increases by \(4\lambda+17\mu/2+11\delta_0/2\). Thus a parent's switch works for its entire family of subblocks. Taking \(2\epsilon_*<h_+-h_*\) makes (H) negative throughout the near range and (5.7) is strictly negative throughout the far range.

### 5.5. Exhaustive analytic routing

**Proposition 5.1 (Exhaustive Case-Routing Proposition).** After the elementary terms and the continuous spectrum have been estimated, the following ordered decisions cover every retained discrete block, Hecke group, geometric layer and packet at the appropriate stage. A terminal estimate ends the route for that contribution. All tests use the actual scales of the block, layer or packet. The common spectral diagonal is bounded by (2.10) wherever it occurs.

1. **Low level.** If \(Q_0\le(p-S)/2\), including equality, use the complete old inverse estimate of section 3.1 for all \(e\). This includes \(q_0=1\). No double Poisson zero axes occur in this route. If one also uses the optional low geometric gcd bound, the single and double zero axes are covered in section 4.1. When \(U_1<1\) the old density term is absorbed by \(R_D\) through (2.9).

2. **High level and Hecke grouping.** Suppose \(Q_0>(p-S)/2\). If \(U_1<1\), bound the complete old inverse estimate by the common diagonal as above. For \(U_1\ge1\), use \(e_*=U_1^{1/4}\) and estimate \(e>e_*\) by the single grouped norm in (2.13). Send \(1\le e\le e_*\) to step 3, with \(e=e_*\) in this small group. Thus at \(U_1=1\) the admissible \(e=1\) is small and any \(e>1\) belongs to the grouped estimate. The small group has \(U_e\ge1\), including equality. Only Hecke indices permitted in section 2.2 occur in either group.

3. **High level and lift.** In the small Hecke group, use the complete inverse estimate of section 3.2 when \(\ell\le\ell_0=1/200\), including equality. Restricting the sum in \(e\) to this group uses the same triangle and Cauchy--Schwarz bounds from section 2.2 before evaluating the norm sum. For \(\ell>\ell_0\), use the forward square. Pay its diagonal separately. If \(r<-\epsilon_*\), use the unsigned length estimate and the independent high gcd estimate. The equality \(r=-\epsilon_*\) belongs to the active branch, which proceeds to step 4.

4. **Whole far layer.** In an active block, take \(h=\log_N(H/U_e)\). If \(h\ge h_*\), including equality, apply (5.6) to the entire geometric layer before any decomposition by \(d_i\) or \(f\). This is the weight-two estimate as well, and includes equal spectral indices in the same-sign inverse formula. Only layers with \(h<h_*\) proceed to step 5.

5. **Near layers and nonunits.** Discard a near layer by the improved unsigned length row only when \(\Omega_H>N^{C\rho}\) and \(-h>r+\epsilon_*\) both hold. Pay the gcd row separately. Equality in either test leaves the layer in the retained near range of (5.2). For a retained near layer, if either \(\log_N d_i\ge\tau=5/88\), including equality, use the large-nonunit length estimate (5.1) and the independent gcd bound. Only packets with both \(\log_N d_i<\tau\) proceed to step 6.

6. **Small nonunits and conductors.** The small-nonunit packet satisfies (5.4). Put \(\mathrm{lf}=\log_N F\) and use \(C_f\) from (F). If \(\mathrm{lf}>C_f\), pay the conductor fallback \(R_{\rm fb}\). If \(\mathrm{lf}\le C_f\), including equality, use the signed primary row (5.5) and the progression remainder (H). These tests cover all primitive conductors, including \(f=1\).

**Proof.** Each decision pairs a strict test with its complement. Step 2 partitions the Hecke sum before any geometric calculation, and (2.13) controls the entire large group without a further sum of spectral norms. In the small group the estimates of sections 2.4 and 5 retain at least \(e^{-2}\) in the geometric second square, so taking spectral square roots costs at most a harmonic sum. The high spacing bound of section 4.1 excludes the zero axes before the near calculation, and step 4 sends the whole far layer to inverse Kuznetsov before packet conditions are introduced. The bounds on the final branches are precisely the conditional rows in section 6.2. Section 6.3 accounts for padding after the actual branch decisions. \(\square\)

## 6. Complete row certificate and assembly

### 6.1. Elementary clearances and contraction

At exact scale, retained outer frequencies have \(c_*\ge0\) and \(j\le c_*\), so \(\lambda+\mu+\delta_0\le a_0+b_0-1\). In particular \(a\ge1-b_0+\mu\), \(b\ge1-a_0+\lambda\), and \(a>b/2\) since \(b_0\le6/11\). Also \(p-b=1-b_0+\mu\ge5/11\). The two candidates for \(r_{\rm opt}-c_*\) are
\[
p-a-\tfrac23b,\qquad (4p-5a-2b)/3.
\]
Their increments under (2.2) are \(\lambda+\frac23\mu+\frac23\delta_0\) and \(\frac53\lambda+\frac23\mu+\delta_0\), respectively. The first candidate at a parent is at least \(3/55\), since
\(1-a-2b/3=(4-5a-2b)/5+1/5-4b/15\).
The second is positive at a fixed interior parent. Hence \(r_{\rm opt}>j\ge0\) on retained exact blocks. The actual inequalities have the padding treated below.

Define \(\mathcal C_{\rm opt}=r_{\rm opt}-c_*\). At \(j=c_*,t=r_{\rm opt}\),
\(I_1\le-\mathcal C_{\rm opt}/2\), because \(3r_{\rm opt}\le p-2a+b\). At every retained point \(I_0\le b-p\), \(F_{\rm diag}\le-\mathcal C_{\rm opt}/2\) and \(F_{\rm zero}\le-\mathcal C_{\rm opt}/2+(a-p)/2\), since \(F_{\rm zero}-F_{\rm diag}=(j-b)/2\). The quantities \(b-p,a-p\) decrease by \(\mu,\lambda\), respectively. Finally the indices in the original inverse formula differ in absolute value. Using \(|\Delta|\ge1,\ |k'|\ll K'\), \(k\le k_0\), and \(t\le b/2\), the exponent of \(P|\Delta|/|k'|\) is at least \(p+a-3b/2+S+G\) up to scale tolerances. This is at least \(2-5b_0/2\ge7/11\), by \(a\ge p-b\) and (2.2).

The low old corner is \(O_{\rm lo}=a+7b/2-5p/2\) and the high small-lift bound is \(O_{\rm sl}=3/200+7a+9b-9p\). The other affine corners below are \(D_c,G_{\rm lo},G_{\rm hi}\) from section 2.4, \(A_r=4a+5b-5p\), \(S_{\rm hi}=11b/2-3p\), \(P_{\rm pr}=4a+17b/2-7p\), and \(T_{\rm inv}=a+9b/2-3p\). For an affine row \(Aa+Bb-Cp\) the quantities subtracted are \(A\lambda+B\mu+(A+B-C)\delta_0\). In the order indicated the exact triples are
\[
\begin{array}{c|ccc}
D_c&1&5/2&3/2\\
O_{\rm lo}&1&7/2&2\\
O_{\rm sl}&7&9&7\\
G_{\rm lo}&71/32&277/64&181/64\\
G_{\rm hi}&71/32&341/64&213/64\\
A_r&4&5&4\\
S_{\rm hi}&0&11/2&5/2\\
P_{\rm pr}&4&17/2&11/2\\
T_{\rm inv}&1&9/2&5/2.
\end{array}
\tag{6.1}
\]
For the diagonal \(D\) in (2.11), \((p/2-b)_+\) increases by at most \(\mu+\delta_0/2\). Its remaining affine part gives a net decrease of at least \(25\lambda/32+89\mu/64+57\delta_0/64\). Consequently the four-vertex calculation for this convex piecewise-affine row suffices. The spacing and depth lower bounds increase by the amounts in (3.2) and (5.3). Under (2.2) with \(\lambda,\mu,\delta_0\ge0\), the monotone comparisons apply to the affine or convex piecewise-affine **corner upper bounds** for the rows. The uniform bounds obtained on the applicable branches also survive contraction. They follow either from these corner bounds or directly from tests on the actual subblock. For example, the fallback test gives \(R_{\rm fb}<-\epsilon_*-2z\) at fixed auxiliary parameters. Each strict guard is re-evaluated on the actual subblock, layer or packet. The comparison across scales is of the upper bounds, and supplies no ordering between raw values in different branches.

The raw functions \(R_O\) and \(R_{\rm fb}\) can increase at fixed ledger coordinates. For a fixed-coordinate comparison with \(\lambda=\delta_0=0\), hold the ten block coordinates fixed and, for \(R_{\rm fb}\), also hold \(z,\mathrm{lf}\) fixed. Let \(Y_B=2(Q+b-t)-(p-S)-x-k\) before the change \(b\mapsto b-\mu\). For \(R_O\) in either level range and for \(R_{\rm fb}\) in the high range, the raw difference on comparable feasible blocks is
\[
2\mu+\tfrac7{32}\bigl((Y_B-2\mu)_+-(Y_B)_+\bigr)
\in[25\mu/16,\,2\mu].
\]
Here the common prefix changes by \(2\mu\), the exceptional argument by \(-2\mu\), and all other terms are fixed. This increase is consistent with a contracting corner bound for \(R_O\) and with the strict fallback cap wherever the actual fallback test holds.

For explicit fixed-coordinate checks, take \(p=1\) and \(S=G=U=V_d=R_M=0\). In the low example,
\((a,b,j,t,Q_0,x,k)=(29/50,27/50,1/10,1/4,1/2,1/4,71/570)\), and \(\mu=1/100\) changes \(R_O\) from \(-43/128\) to \(-41/128\). Both blocks lie on the low level boundary. In the high fallback example,
\((a,b,j,t,Q_0,x,k)=(29/50,68/125,123/1000,27/100,27/50,393/1000,233/1000)\). With \(z=h=0\), \(\log_N d_i=0\), \(\mathrm{lf}=109/2000\) and \(\epsilon_*=1/100000\), the actual fallback test holds before and after \(\mu=1/10000\), and \(R_{\rm fb}\) increases from \(-157/16000\) to \(-309/32000\).

### 6.2. The seventeen contributions

All entries bound \(4E\) at exact scales. The repeated entries in row 7 describe two uses of the one old-density row. The table lists the value of each displayed upper formula at the four parent vertices. In the adaptive rows the value is conditional on the indicated branch. Row 15 is used for \(h<h_*\) under (F), and row 16 receives \(h\ge h_*\). The strict parent decisions are imposed after evaluating the limiting corner values.

| No. and contribution | Upper formula or branch | \(P_0\) | \(P_1\) | \(P_2\) | \(P_3\) |
|---|---|---:|---:|---:|---:|
| 1. Type I zero | \(4(b-p)\) | \(-20/11\) | \(-20/11\) | \(-5532/3037\) | \(-8/3\) |
| 2. Type I nonzero | \(-2\mathcal C_{\rm opt}\) | \(-4/11\) | \(-7/1089\) | \(0\) | \(0\) |
| 3. Outer difference diagonal | \(-2\mathcal C_{\rm opt}\) | \(-4/11\) | \(-7/1089\) | \(0\) | \(0\) |
| 4. Outer zero frequency in (2.5) with \(\Delta\ne0\) | \(-2\mathcal C_{\rm opt}+2(a-p)\) | \(-16/11\) | \(-922/1089\) | \(-2538/3037\) | \(-2/3\) |
| 5. Common spectral diagonal | \(D\) | \(-43/352\) | \(-563/23232\) | \(-1189/48592\) | \(-19/64\) |
| 6. Continuous spectrum | \(D_c\) | \(-2/11\) | \(-41/726\) | \(-171/3037\) | \(-1/2\) |
| 7a. Old density, low level | \(O_{\rm lo}\) | \(-3/22\) | \(-4/363\) | \(-71/6074\) | \(-2/3\) |
| 7b. Old density, high small lift | \(O_{\rm sl}\) | \(-1967/2200\) | \(-1211/72600\) | \(-5089/607400\) | \(-791/600\) |
| 8. Grouped large \(e\), high / low | \(O_{\rm lo}\) / \(D_c\) | \(-3/22,\ -2/11\) | \(-4/363,\ -41/726\) | \(-71/6074,\ -171/3037\) | \(-2/3,\ -1/2\) |
| 9. Inactive high length | \(r-2z<-\epsilon_*-2z\) | same | same | same | same |
| 10. Large nonunit | \(A_r-5/88-2z\) | \(-45/88-2z\) | \(-29/2904-2z\) | \(-1369/267256-2z\) | \(-191/264-2z\) |
| 11. Discarded large-\(\Omega_H\) layer | \(r-2z+h<-\epsilon_*-2z\) | same | same | same | same |
| 12. Low gcd | \(G_{\rm lo}\) | \(-123/352\) | \(-1657/23232\) | \(-1699/24296\) | \(-51/64\) |
| 13. High gcd | \(G_{\rm hi}\) | \(-107/352\) | \(-601/23232\) | \(-615/24296\) | \(-185/192\) |
| 14. Signed primary | \(S_{\rm hi}-4z\) | \(-4z\) | \(-4z\) | \(-14/3037-4z\) | \(-7/6-4z\) |
| 15. Signed progression | \(S_{\rm hi}-4z+(P_{\rm pr}+h+2\epsilon_*)\) | \(-6/11+h+2\epsilon_*-4z\) | \(-16/363+h+2\epsilon_*-4z\) | \(-142/3037+h+2\epsilon_*-4z\) | \(-8/3+h+2\epsilon_*-4z\) |
| 16. Inverse far layer | \(T_{\rm inv}-25h/32-3z\) | \(-1/11-25h/32-3z\) | \(25/726-25h/32-3z\) | \(100/3037-25h/32-3z\) | \(-5/6-25h/32-3z\) |
| 17. Far-conductor fallback | \(R_{\rm fb}<-\epsilon_*-2z\) | same | same | same | same |

The progression base \(P_{\rm pr}\) itself is \((-6/11,-16/363,-128/3037,-3/2)\). The pure upper bound for the high activity corner is \((-5/11,17/363,157/3037,-2/3)\). The four values of \(4p-2a-5b\) at \(p=1\) are \((4/11,41/363,342/3037,1)\), giving the physical lower bound used above. Thus the only vanishing exterior clearances in the table are accounted for by \(5a_0+2b_0<4,\ b_0<6/11\), and the strict interval in (5.8). When \(\log_N U_1\le0\), (2.9) absorbs row 7 into row 5.

### 6.3. Fixed parents, the inward strip, and the padding budget

At a general strict parent, choose \(h_*\) from (5.8), and let \(m_0\) be the minimum of
\[
1/1000,\quad 2\mathcal C_{\rm opt}\big|_{(a_0,b_0,1)},\quad
3-11b_0/2,\quad h_+-h_*,\quad (25/32)(h_*-h_-).
\]
All are positive. Take \(\epsilon_*=m_0/4\). The fixed numerical bounds in the table have margins greater than \(m_0\). The progression ratio is at most \(-m_0/2\), the far inverse row is at most \(-m_0\), and the inactive, discarded and far-conductor rows give at most \(-m_0/4\). The physical and frequency guards have fixed excess after these choices. Thus every retained exact contribution has \(4E\le-m_0/4\).

On the closed edge \(P_1P_2\) take \(h_E=h_-(E)=h_+(E)\in[128/3037,16/363]\). On \((a_E-\eta,b_E-\eta)\) the upper endpoint increases by \(25\eta/2\), and the lower endpoint decreases by \((32/25)(11/2)\eta\). For \(0<\eta\le10^{-5}\) the inward point is strict in all four inequalities. The tolerance \(4\eta\) gives \(L_{\rm pr}\le-9\eta/2\) and \(R_{\rm inv}\le-11\eta/2-3z\). The signed row is at most \(-11\eta/2-4z\). The second candidate for \(\mathcal C_{\rm opt}\) is at least \(7\eta/3\), and the first is at least \(499/9111+5\eta/3\ge7\eta/3\). The three activity and switching bounds which use \(-\epsilon_*\) give \(-4\eta\), and all other constant negative bounds have larger margins. This proves the exact strip bound \(4E\le-4\eta\). The old single cutoff \(39/880\) would be above the upper endpoint at the entire limiting edge. Distinct edge limits require the parent-dependent choice.

Here are details of passing to actual integer scales. Comparison constants contribute \(O(1/\log N)\). The outer and inner frequency endpoints have errors \(O(\zeta+\chi+1/\log N)\), and sign-fixed dyads are retained in their entirety. Denote a common bound for these endpoint errors by \(\pi\), enlarging it by a fixed factor for the choice of scales. Divisibilities in \(U,V_d,Q_0\) are exact at the actual scales. One can compare with an exactly feasible ledger by keeping \(j,S,G,U,V_d,R_M,x,k\) fixed and setting
\[
(a',b',p',t',Q_0')=(a+7\pi,b+12\pi,p+6\pi,t+5\pi,Q_0+4\pi\,1_{\rm high}).
\tag{6.2}
\]
Indeed \(c_*,x_0,k_0,Q\) increase by \(13\pi,5\pi,10\pi,10\pi\), respectively. The upper endpoint \(b/2\) increases by \(6\pi\), while \(r_{\rm opt}\) increases by at most \(4\pi\). The difference \(a-b/2\) increases by \(\pi\), the short-factor constraint gains \(5\pi\), and the density decision is preserved as its dividing level increases by \(3\pi\). These verify the repaired endpoint conditions when each original endpoint error is at most \(\pi\). Positivity of \(a,b,p,r_{\rm opt}\) and \(j<t\) follows for sufficiently small \(\pi\) from the positive fixed-parent clearances and their contractions. Their strip lower bounds allow this choice uniformly on the closed edge for each \(\eta>0\).

For an actual small-lift block the representative has \(\ell'\le\ell_0+5\pi\), so the proof of (3.3) loses at most \(15\pi\) from the larger lift endpoint, besides the affine changes. For an actual large-lift block the integer ratio is tested on its own scales and has fixed margin \(1/200\). In high density, \(\delta_q'=\delta_q+6\pi\) and \(r'-r\) is between \(-30\pi\) and \(0\), since the argument of \(B_1'\) increases by \(28\pi\) and \(2\nu=7/32\). Activity on the original scales transfers with tolerance \(\epsilon_*+30\pi\). The retained-layer test transfers with \(\mathrm{pad}_\Omega+30\pi\), and the near-conductor cutoff can be enlarged by \(O(\pi)\) in the comparison. The three strict rows 9, 11 and 17 use their actual tests directly. The small-Hecke inequality \(U_e\ge1\) is likewise tested on actual scales before using the analytical estimate. Each affine corner evaluated at \((a',b',p')\) differs from its value at \((a,b,p)\) by \(O(\pi)\). Every remaining row is a fixed combination of affine functions, positive parts and minima. The latter two operations change by at most the maximum coordinate error in their arguments. This proves uniform \(O(\pi)\) comparison for all rows even when an actual frequency endpoint is near zero, and at the \(m_2\) or density breakpoints. The representative is only used for exponent algebra.

Choose \(\rho>0\), then \(\zeta,\chi>0\) with \(\zeta+\chi\le\rho/2\), all sufficiently small for the margins in question. For the fixed parent one may preserve \(4E\le-m_0/8\), giving \(\sigma=m_0/32\). On the strip, \(\eta\) and the final \(\varepsilon>0\) are fixed, and the choices can be made uniformly in \(E\). All \(O(\rho+\pi)\) losses can be absorbed in the final \(N^\varepsilon\), giving the saving \(\eta\). The positivity of \(q_0/X_1\), of the large lift guard, of \(j-\tau\), and of the physical length surplus survives with these choices. The high regular spectral tail and geometric frequency tails are then made negligible by choosing derivative orders after these parameters. In the geometric group, row 14 has \(e^{-4}\), row 16 has \(e^{-3}\), and rows 9, 10, 11, 13 and 17 have \(e^{-2}\) in their squares. The progression correction retains at least the summability of row 14. Their spectral square roots cost a harmonic sum or better. Common diagonals and large-\(e\) terms use the single norm bound of section 2.2. All dyadic, divisor and sharp endpoint losses thus fit within \(N^\varepsilon\).

### 6.4. Nonzero and zero frequencies

For each \(d_0\) and dyadic block multiply the normalized nonzero bound by \(P_*/(AB)\) from (2.1). Sum over the logarithmically many dyads, restore the divisor logarithms, and use \(P_*\le N\) and \(\tau(N)\ll_\varepsilon N^\varepsilon\). This gives Theorem 2. The previous two Paper 6 components follow from [P6, Theorem 1]. The old \(9/8\) component is contained in the new one. Replacing \(f_0(x)\) by \(f_0(1-x)\) interchanges the cutoffs and preserves its integral.

The zero frequency is \(N\widehat f_0(0)\mathcal C(Y,Z;N)\), where
\[
\mathcal C(Y,Z;N)=
\sum_{\substack{v\le Y,w\le Z\\(v,w)\mid N}}
\frac{\mu(v)\mu(w)(v,w)}{vw}\log v\log w .
\]
For the associated Dirichlet series without logarithms put \(X_l=l^{-1-s}\), \(Y_l=l^{-1-t}\). The Euler factor is \(1-X_l-Y_l+l1_{l\mid N}X_lY_l\). Extract \(\zeta(1+s)^{-1}\zeta(1+t)^{-1}\), leaving
\[
1+\frac{(l1_{l\mid N}-1)X_lY_l}{(1-X_l)(1-Y_l)}.
\]
Let \(g_N(d,e)\) be the coefficients of this remaining product in \(d^{-s}e^{-t}\). Consequently
\[
\mathcal C(Y,Z;N)=\sum_{d,e}g_N(d,e)L_Y(d)L_Z(e),\qquad
L_X(d)=\sum_{n\le X/d}\frac{\mu(n)\log(dn)}n.
\tag{6.3}
\]
For \(0<\omega<1/2\), each increment of the absolute Euler product for \(\sum|g_N(d,e)|(de)^{1/2-\omega}\) is
\[
\frac{|l1_{l\mid N}-1|l^{-1-2\omega}}{(1-l^{-1/2-\omega})^2}.
\]
The increments away from \(N\) are summable. For primes dividing \(N\), the factor is \(\le l^\varepsilon\) apart from finitely many small primes. Thus this weighted mass is \(O_{\omega,\varepsilon}(N^\varepsilon)\). Without the weight the mass is \(O(\prod_{l\mid N}(1-l^{-1})^{-1})=O(1+\log N)\). For the last bound, use \((1-l^{-1})^{-1}=(1+l^{-1})(1-l^{-2})^{-1}\) and compare the sum over divisors of \(\operatorname{rad}(N)\) with the harmonic sum up to \(N\).

The Vinogradov--Korobov bound \(M(T)=\sum_{n\le T}\mu(n)\ll Te^{-c\Psi(T)}\) and partial summation give the convergent values \(\sum\mu(n)/n=0\), \(\sum\mu(n)\log n/n=-1\), with tails \(O(e^{-c'\Psi(T)})\), by the value and derivative of \(1/\zeta(s)\) at \(1\). In particular \(L_X(d)+1\ll(1+\log d)e^{-c'\Psi(X/d)}\) for \(d\le\sqrt X\). Use
\[
L_Y(d)L_Z(e)-1=(L_Y(d)+1)L_Z(e)-(L_Z(e)+1).
\]
For \(d\le\sqrt Y\) in the first term and \(e\le\sqrt Z\) in the second, the unweighted mass and the tail bounds apply. In each complement use the weighted mass with \(\omega=1/4\), and \(|L_X(d)|\ll(1+\log X)^2\). The factors \(Y^{-1/8}\) and \(Z^{-1/8}\) on the respective complements absorb the \(N^\varepsilon\) loss since the exponents are fixed and positive. At \(s=t=0\) the remaining local factor equals \(1-(l-1)^{-2}\) for \(l\nmid N\) and \((1-l^{-1})^{-1}\) for \(l\mid N\). This gives \(\mathcal C(Y,Z;N)=\mathfrak S(N)+O(e^{-c_0\Psi(N)})\) and proves Theorem 1. The case \(N=1\) has both terms zero.

Under RH for \(\zeta\), \(M(T)\ll_\omega T^{1/2+\omega/2}\) gives tails \(O_\omega(T^{-1/2+\omega})\) for the same two sums. Hence
\[
|L_X(d)+1|\ll_\omega(1+\log d)X^{-1/2+\omega}d^{1/2-\omega}
\]
also when \(d>X\), where the sum is empty. Apply this directly to the two terms in (6.3) and use the weighted mass, absorbing logarithms. The normalized zero-mode error is \(O_{a,b,\varepsilon}(N^{-\min(a,b)/2+\varepsilon})\), which proves the stated GRH and RH conclusions. On the inward strip the two cutoff exponents are uniformly bounded away from zero and \(\min(a,b)/2>\eta\).

## References and analytical interfaces

The repository source identifiers below refer to the snapshot at commit c19013da3f9e5a190d96570c0af13de18929e88e of *longinuslkr-collab/farey-goldbach-grh*.

- [P6] K. Lin, *The spectral four-ninths threshold for unconditional sharp-cutoff Goldbach correlations*, repository source *paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex*. Section 2 gives the reciprocal sum, Type I and Type II reduction. The separation, inverse transform and primitive-level interfaces are (Sp.2), (Sp.3), (Sp.8), and the old second-square estimate (8). The complete inverse rows are accounted for in (16)--(20).
- [P9] K. Lin, *The nine-eighths threshold for unconditional sharp-cutoff truncated Goldbach correlations*, repository source *notes/UNCONDITIONAL_NINE_EIGHTHS_DRAFT.md*. The signed geometric and local inputs there are (3.1)--(3.5), (4.1)--(4.4), (5.3), and (6.1)--(6.5). The finite bookkeeping source is *lean/FareyGoldbach/SpectralNineEighths.lean*.
- [BHM] V. Blomer, G. Harcos and P. Michel, *Bounds for modular L-functions in the level aspect*, Ann. Sci. Ecole Norm. Sup. 40 (2007), 697--740. The inverse and forward identities are (2.11)--(2.13), and the sequence sieve is (2.14). [Published article](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf)
- [DI] J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, Invent. Math. 70 (1982), 219--288, Theorem 2. [Article](https://doi.org/10.1007/BF01390728)
- [Pa] A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of \(n^2+1\)*, Forum Math. Pi 14 (2026), e8. [Version 3, Lemmas G and H and (3.28)](https://arxiv.org/html/2404.04239v3)
- [KS] H. Kim, with an appendix by H. Kim and P. Sarnak, *Functoriality for the exterior square of \(\mathrm{GL}_4\) and the symmetric fourth of \(\mathrm{GL}_2\)*, J. Amer. Math. Soc. 16 (2003), 139--183. [Article](https://doi.org/10.1090/S0894-0347-02-00410-1)
- [Zero mode] E. S. Lee and N. Leong, *New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*, version 5, Theorem 1.1 (12). For the RH bound see E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Theorem 14.25(C). [Lee--Leong](https://arxiv.org/abs/2208.06141v5)

## Appendix A. Lean 4.36.0 blueprint for the finite rational certificate

The proposed module is *FareyGoldbach/Spectral3422.lean*. Its goal is to verify rational identities, real inequalities, and the finite case split. Import the frozen *FareyGoldbach/SpectralNineEighths.lean* and reuse **SpectralNineEighths.Block**, **SpectralNineEighths.ExactBlock**, **SpectralNineEighths.Low**, and **SpectralNineEighths.High**. Reuse **SpectralNineEighths.packet_conductor_divisibilities** for \(c>0\), \(d_i\mid c\) and \(f\mid c/[d_1,d_2]\), obtaining \(f\mid c/d_i\), \(d_i\mid c/f\), and \(f\le c/d_i\) for both \(i\). Reuse **SpectralNineEighths.physical_conductor_clearance** to turn the physical length guard and \(\log_N f\le\log_N c-\log_N d_i\) into \(\tfrac12\log_N f<\log_N(c/(L_ed_i))\). The depth margin that supplies the length guard uses the new constants in (5.4). The declaration list below specifies the intended hypotheses and conclusions.

| Proposed declarations | Statement and verification |
|---|---|
| **directed3422**, **closed3422**, **vertex**, **frontier** | Use the four strict or non-strict inequalities in section 1, exact rational vertices indexed by \(\mathrm{Fin}\ 4\), and \(P_1P_2\) parametrized by \(s\in[0,1]\). |
| **closed3422_iff_convexHull_vertices**, **closure_directed3422** | For \(1/3\le b\le6/11\), the allowed \(a\)-interval runs from \(1-b\) to \(\min((4-2b)/5,(542-713b)/264)\). The second upper branch minus the first is \((1654-3037b)/1320\). Interpolate along each endpoint segment. Use the strict point \((11/20,53/100)\) for closure. |
| **product_lp_identity**, **product_supremum**, **beyond_nine_eighths**, **directed_increment**, **outer_wall_supremum** | Prove (1.1), the strict upper bound and approach via \(P_2-(\eta,\eta)\), the exact difference \(43/24296\), the increment in Theorem 3, and the two-wall bound \(62/55\). |
| **directedUnion3422**, **directed_union_vertices**, **closure_directed_union_six_vertices** | Adjoin the new component to **SpectralNineEighths.directedTotal**. Index the six cyclic vertices by \(\mathrm{Fin}\ 6\) as \((2/5,3/5),(5/9,5/9),(25/44,6/11),P_1,P_2,P_3\). Identify the closure by its lower graph \(1-a\) and the successive upper segments of Theorem 3, with the boundary the union of the six successive closed segments. |
| **new_directed_gain_iff**, **gain_includes_nine_eighths_boundary**, **symmetric_gain_eq**, **gain_disjoint_swap**, **sum_sup_symmetric_union** | Use the exact directed gain formula of Theorem 3, including \(9/8-a\le b\) so that \(a+b=9/8\) is included wherever the other gain tests hold. For the symmetric increment prove \(\mathcal D_{\rm total}\setminus(\mathcal D_{\rm prev}\cup\mathcal D_{\rm prev}^{\rm swap})=\mathcal G\cup\mathcal G^{\rm swap}\) and \(\mathcal G\cap\mathcal G^{\rm swap}=\varnothing\). Establish \(\operatorname{IsLUB}(\{s:\exists(a,b)\in\mathcal D_{\rm total},\ s=a+b\},3422/3037)\) by the bounds on the old components, (1.1), reflection invariance, and the sequence of strict inward points approaching \(P_2\). |
| **low**, **high**, **liftCut**, **nonunitCut**, **logU1**, **losses_nonnegative** | Reuse the ten nonnegative coordinates and the exact inequalities in section 2.3. Define the density split by \(Q_0\le(p-S)/2\) and \(Q_0>(p-S)/2\), and set the two rational cuts to \(1/200,5/88\). |
| **old_density_sub_diag**, **old_density_sub_length**, **bessel_deficit**, **low_old_density_deficits**, **high_length_deficits** | Prove (2.9), (3.1), and (B) under their exact guards. The minimum is bounded by \(2j+R_f\), while \(R_f\le\min(j,S+G)\). Include the equality in the low-level branch and the implication \(\log_N U_1\le0\Rightarrow R_O\le R_D\). |
| **corrected_lift_identity**, **high_lift_plus_j**, **high_density_spacing**, **high_small_lift**, **high_small_fixed_margin** | Prove (C) by ring normalization, (3.2) via \(Q_0\le Q\), and the inequalities (3.3) with their signed loss terms. Derive \(R_f=0\) on the exact high branch. Verify \(3/200-71/3037=-5089/607400\). |
| **active_j_lower**, **large_nonunit_margin**, **physical_length_deficits**, **physical_margin**, **small_hecke_nonnegative** | Under activity, use (B) to bound \(j\) and \(\Delta_x\). Verify \(5/88-157/3037=1369/267256\) and \(7451/75925-5/88=276063/6681400\), with the losses \((32/25)\epsilon_*+\mathrm{pad}_\Omega\) as in (5.4). For the small Hecke branch assume \(z\ge0,\ 4z\le\log_N U_1\) and derive \(\log_N U_e\ge0\). |
| **Contribution**, **rawRow**, **Retained**, **row_vertex_table** | Use seventeen constructors in the order of section 6.2. Row 7 is a single constructor with alternative guards low, high small lift, and \(\log_N U_1\le0\). Give rows 9, 11 and 17 conclusions conditional on their strict tests. Include the small and large Hecke tests and both near and far layer tests in **Retained**. Treat \(L_{\rm pr}\), \(C_f\) and the density, lift, depth and layer inequalities as guards, with the physical and exceptional estimates stated separately as input implications. |
| **AnalyticRoute**, **routeGuard**, **exhaustive_case_routing**, **case_routing_equalities** | Encode Proposition 5.1 as ordered decisions on actual block, Hecke group, layer and packet data, with a unique applicable leaf once the data required at that stage are given. Assign the level equality to low, \(U_1=1\) to high grouping when high, and select the small Hecke group by \(e\le e_*\) (deducing \(U_e\ge 1\) within that group, with equality \(U_e=1\) attained there only when \(e=U_1=1\)). Assign \(\ell=\ell_0\) to old inverse, \(r=-\epsilon_*\) to active, and \(h=h_*\) to whole-layer inverse before packets. Equality in either large-\(\Omega_H\) discard test leaves the near layer retained. Assign \(\log_N d_i=5/88\) to large nonunit and \(\mathrm{lf}=C_f\) to signed progression. Prove the partition before attaching the analytic estimates. |
| **original_index_ratio_7_11**, **original_index_separation** | For the exact retained block prove \(p-S-k\ge p+a-3b/2+S+G\ge 2p-5b/2=2-5b_0/2+5\mu/2+\delta_0/2\ge7/11\). Transfer this to \(\log_N(P|\Delta|/|k'|)\) using \(|\Delta|\ge1\). With endpoint allowances \(c_*\ge-\pi_c\), \(t\le b/2+\pi_t\), and \(\log_N|k'|\le k_0+\pi_k\), deduct at most \(\pi_c+\pi_t+\pi_k\) and require this sum to be less than \(7/11\) for strict separation. |
| **diagonal_corner**, **continuous_corner**, **gcd_corners**, **large_hecke_corners** | Prove (2.10)--(2.13) and the low/high extra conditions. For the diagonal split the \(x\) variable at \(2j-R_f\), and account for the level positive part with \((u+d)_+-d\le u_+\). |
| **signed_primary_deficits**, **conductor_progression_deficits**, **inverse_tail_deficits**, **far_conductor_fallback** | Prove (5.5), (H), (5.7) and the branch implication following (F). The progression inequality uses \(\mathrm{lf}\le C_f\). The fallback uses its strict complement and retains \(-2z\). |
| **affine_contracts**, **diag_contracts**, **opt_clearance_contracts** | Derive every contraction coefficient for the corner upper bounds in section 6.1, the diagonal lower bound on its decrease, and the two Type I clearance increments, assuming \(\lambda,\mu,\delta_0\ge0\). |
| **switch_width**, **choose_parent_switch**, **switch_survives_subblocks**, **edge_switch_equal**, **edge_inward_guards**, **edge_inward_rows_le_neg_four_eta** | Verify (5.8), the midpoint construction, its strict survival under contraction, the edge endpoint values \(16/363,128/3037\), and the complete strip certificate of section 6.3 when \(0<\eta\le10^{-5}\) and \(\epsilon_*=4\eta\). |
| **raw_row_lipschitz**, **exact_representative**, **padded_rows_budget** | Use (6.2) for the comparison, with its preservation of low/high and its increase of \(\ell\) by \(5\pi\). Keep the Hecke guard on the actual block and compare the other algebraic rows with their exact representative. Prove the fixed bounds on perturbations and the absorbing tolerance conclusion in section 6.3. |

The rational table can be encoded over \(\mathbb Q\) and then cast into the real row expressions. The affine identities reduce to ring arithmetic, the inequalities to linear arithmetic after sign or minimum splits, and the literal rational comparisons to numerical normalization. The intended validation would build the module under Lean 4.36.0, audit the axioms of every public statement, and require every goal to be discharged without a new axiom.

This blueprint is a specification for a later finite formalization. The analytic inputs are the Poisson, Hecke and oldform identities and estimates in section 2, the trace formulae and large sieves, the analytic norm and remainder estimates in sections 4--5, and the zero-mode estimates in section 6. The finite certificate checks their exponent consequences under explicit branch hypotheses. It does not formalize the analytic asymptotic.
