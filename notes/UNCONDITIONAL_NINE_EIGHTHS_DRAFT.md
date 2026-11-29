# The nine-eighths threshold for unconditional sharp-cutoff truncated Goldbach correlations

Proof draft for independent audit. The reference normalization is K. Lin, *The spectral four-ninths threshold for unconditional sharp-cutoff Goldbach correlations*, cited as [P6], with source `paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex`. All exponents below are normalized to the ambient integer \(N\). Equations (A)–(H) isolate the new local argument and its use in the exponent calculation. Here \(9/8\) is the supremum of the cutoff-product exponent \(a+b\) in the unconditional region proved in this paper. The argument leaves larger cutoff-product exponents open.

## 1. Statements and geometry

Let \(f_0\in C_c^\infty((0,1))\), extended by zero, and use \(e(x)=e^{2\pi i x}\), \(e_c(x)=e(x/c)\), and \(\widehat f(\xi)=\int f(x)e(-x\xi)\,dx\). Define
\[
\Lambda_{\le X}(n)=-\sum_{\substack{d\mid n\\d\le X}}\mu(d)\log d,\qquad
\mathcal R_{Y,Z}(N)=\sum_{1\le n<N}f_0(n/N)\Lambda_{\le Y}(n)\Lambda_{\le Z}(N-n).
\]
Write \(\mathcal D^\mathrm{swap}=\{(b,a):(a,b)\in\mathcal D\}\) and put
\[
\begin{aligned}
\mathcal D_{\rm spec}&=\{a+b>1,\ 5a+2b<4,\ 2a+9b<6\},\\
\mathcal D_{\rm imp}&=\{a+b>1,\ 5a+2b<4,\ 2a+7b<5,\ 4a+5b<5\},\\
\mathcal D_{9/8}&=\{1<a+b<9/8,\ b<6/11,\ 5a+2b<4\},\\
\mathcal D_{\rm dir}&=\mathcal D_{\rm spec}\cup\mathcal D_{\rm imp}\cup\mathcal D_{9/8},
\qquad
\mathcal D_{\rm total}=\mathcal D_{\rm dir}\cup\mathcal D_{\rm dir}^\mathrm{swap}.
\end{aligned}
\]

**Theorem 1.** For every fixed \((a,b)\in\mathcal D_{\rm total}\), with \(Y=N^a\) and \(Z=N^b\), there is \(c_0(a,b)>0\) such that
\[
\mathcal R_{Y,Z}(N)=N\widehat f_0(0)\mathfrak S(N)
 +O_{f_0,a,b}\bigl(N\exp(-c_0(a,b)\Psi(N))\bigr),
\]
where
\[
\mathfrak S(N)=
\prod_{l\mid N}(1-1/l)^{-1}
\prod_{l\nmid N}\left(1-\frac1{(l-1)^2}\right),\qquad
\Psi(N)=(\log N)^{3/5}(\log\log N)^{-1/5}\quad(N\ge3).
\]
Products indexed by \(l\) here run over primes. The constants are uniform in the prime factorization of \(N\). The singular series vanishes for odd \(N\). Interpret \(\Psi(1),\Psi(2)\) as \(\Psi(3)\).

**Theorem 2.** For a fixed interior point of \(\mathcal D_{9/8}\), the nonzero outer frequencies are \(O_{f_0,a,b,\varepsilon}(N^{1-\sigma+\varepsilon})\), for the explicit admissible \(\sigma\) in §7. On the entire inward contraction
\[
a=9/8-\theta-\eta,\qquad b=\theta-\eta,\qquad
13/24\le\theta\le6/11,\qquad 0<\eta\le10^{-5},
\tag{1.1}
\]
one can take \(\sigma=\eta\), uniformly in \(\theta\). On the Riemann hypothesis the error in Theorem 1 is \(O_{f_0,a,b,\varepsilon}(N^{1-\min(\sigma,\min(a,b)/2)+\varepsilon})\) whenever the stated nonzero-frequency bound is used. In particular the full error on (1.1) is \(O_{f_0,\eta,\varepsilon}(N^{1-\eta+\varepsilon})\). The reflected statements follow by replacing \(f_0(x)\) by \(f_0(1-x)\).

**Theorem 3.** The closure of \(\mathcal D_{9/8}\) has cyclic vertices
\[
(5/11,6/11),\quad(51/88,6/11),\quad(7/12,13/24),\quad(2/3,1/3).
\]
The outer boundary of the closure of \(\mathcal D_{\rm dir}\) has cyclic vertices
\[
(2/5,3/5),\quad(5/9,5/9),\quad(25/44,6/11),\quad
(51/88,6/11),\quad(7/12,13/24),\quad(2/3,1/3).
\]
The supremum of \(a+b\) on \(\mathcal D_{\rm total}\) is \(9/8\). Every point of the closed segment between \((51/88,6/11)\) and \((7/12,13/24)\) can be approached from \(\mathcal D_{9/8}\).

To verify the geometry, set \(R=(4-5a)/2\), \(H_0=(5-4a)/5\) and \(O=(6-2a)/9\). The old directed upper envelope \(V_{\rm old}(a)\), above \(1-a\), is \((5-2a)/7,H_0,O,R\) on successive intervals with endpoints \(2/5,5/9,15/26,24/41,2/3\). The new component has upper envelope \(\min(6/11,9/8-a,R)\), on \(5/11<a<2/3\). The old first segment dominates the horizontal new bound until the old envelope moves to \(H_0\). That line meets \(6/11\) at \(25/44\). The new horizontal line, sum line and \(R\) then take over successively at \(51/88\) and \(7/12\). This proves both vertex assertions. Beyond \(24/41\) both envelopes equal \(R\). The directional set difference is exactly
\[
G=\left\{25/44<a<24/41,\quad V_{\rm old}(a)\le b<
 \min(6/11,9/8-a,R)\right\}.
\tag{1.2}
\]
On \(a\ge b\), membership in an old reflected component implies membership in the old directed component. For \(\mathcal D_{\rm imp}\) this uses \(4a+5b\le4b+5a\), \(2a+7b\le2b+7a\) and \(5a+2b=(7a+2b)-2a<4\) because \(a>1/2\). For \(\mathcal D_{\rm spec}\), use \(2a+9b\le2b+9a\) and \(5a+2b<6-4a<4\). As every point of \(G\) has \(a>b\), the symmetric gain is exactly \(G\cup G^\mathrm{swap}\). The same argument for the new reflection uses \(a<6/11\) and \(5a+2b\le7a<4\) on \(a\ge b\). Finally, the old supremum is \(46/41\) by the old envelope, with equality on its closure at \((24/41,22/41)\). The new excess is \(9/8-46/41=1/328\). The new high row at \((5/9,5/9)\) is \(1/18\), so the improved directed branch leaves the old balanced supremum \(5/9\) in place.

## 2. Reduction and normalization

### 2.1 Outer frequencies

Expand the two truncated divisor sums. For \(w\le Y\) dividing \(n\) and \(v\le Z\) dividing \(N-n\), put \(d_0=(v,w)\). Compatibility is equivalent to \(d_0\mid N\). Set \(v=d_0v'\), \(w=d_0w'\), \(P_*=N/d_0\) and \(F_0(x)=f_0(1-x)\). With \(N-n=vu\), the exact progression Poisson identity is
\[
\sum_{u\equiv P_*\overline{v'}\ (w')}F_0(v'u/P_*)
=\frac{P_*}{v'w'}\sum_{h\in\mathbf Z}
 \widehat F_0(P_*h/(v'w'))e_{w'}(P_*h\overline{v'}).
\tag{2.1}
\]
Here \(e_q(x)=e(x/q)\). For \(q=1\) the unit sum has one term. Only squarefree \(d_0\) occur. The remaining Möbius functions factor with separate masks \((v',d_0)=(w',d_0)=1\). This requires no condition on \((d_0,N/d_0)\).

For parent \((a_0,b_0)\), split both variables into smooth proportional blocks while retaining the integer cutoffs. Their reduced scales are \(A=N^a,B=N^b\), and \(P_*=N^p\), with
\[
a=a_0-\lambda-\delta_0,\quad b=b_0-\mu-\delta_0,\quad p=1-\delta_0,
\qquad \lambda,\mu,\delta_0\ge0.
\tag{2.2}
\]
Schwartz decay first restricts \(1\le |h|\ll (AB/P_*)N^\zeta\), with an arbitrarily small error after all polynomial counts. Use signed blocks of length \(J=N^j\), and write \(c_*=a+b-p\). Thus \(0\le j\le c_*+\zeta+O(1/\log N)\). With reciprocal additive characters, the block to be saved relative to \(AB\) is
\[
\sum_{\substack{u\asymp A,\ v\asymp B\\(u,v)=(u,d_0)=(v,d_0)=1}}
 \beta_u\mu(v)\sum_{|h|\asymp J}\Phi(u/A,v/B,h/J)e_v(P_*h\bar u).
\tag{2.3}
\]
Here \(\beta\) is bounded. The normalized weight from (2.1) includes the factor
\((xy)^{-1}\widehat F_0(-P_*Jz/(ABxy))e(-P_*Jz/(ABxy))\). Its fixed-order derivatives are uniformly bounded on its signed compact support by the Schwartz seminorms. Normalize the divisor logarithms by \(\log(2N)\), and restore them after summation. Fourier separation of an integer interval costs \(O(\log(2N))\). For example, use a smooth transition centered at the logarithm of the half-integer endpoint, of scaled width \(1/B\). Its Fourier transform is bounded by \(\min(1,|\xi|^{-1},B|\xi|^{-2})\). The same device applies to signed difference intervals later.

### 2.2 Type I, Type II and trace inputs

Set \(r_{\rm opt}=\min(b/3,(p-2a+b)/3)\) and \(R_0=N^{r_{\rm opt}}\). Split \(\mu=\mu_{\rm s}+\mu_{\rm l}\) at \(R_0\) and use \(\mu_{\rm l}*\mu_{\rm l}*1=\mu-2\mu_{\rm s}+\mu_{\rm s}*\mu_{\rm s}*1\). After swapping factors where needed, Type II has shorter factor scale \(D=N^t\), \(r_{\rm opt}\le t\le b/2\), and longer scale \(M_{\rm out}=B/D\). In Type I completion the zero mode contributes \(N^{\varepsilon+O(\zeta)}JB\) and the nonzero modes contribute \(N^{\varepsilon+O(\zeta)}A^{3/2}R_0J\). Indeed reciprocal completion in the long variable gives the zero bound by \(\sum_{u\asymp A}(u,P_*h)\ll_\varepsilon A N^\varepsilon\). The nonzero completion costs \(A^{1/2+\varepsilon}\) for each \(u,d,h\), by Weil–Estermann and the \(1/|k|\) interval coefficients. The extra \(d_0\)-coprimality mask is expanded by Möbius, with divisor cost only. The two normalized rows in \(E\) are
\[
I_0=j-a,\qquad I_1=j+r_{\rm opt}+a/2-b .
\tag{2.4}
\]

In Type II put \(s=(d,P_*)\), \(P=P_*/s\). The shortened factors are written \(g\alpha,g\beta\), with \((\alpha,\beta)=1\) and \(\alpha,\beta\asymp D/(sg)\). Put \(q=g\alpha\beta\). The phase difference is \(\Delta=\beta h_1-\alpha h_2\). Cauchy in the long and outer variables, then unit-class Poisson, gives the Kloosterman sum \(S(P\Delta,k;qm)\) with convention
\[
S(m,n;c)=\sum_{d\bmod c}^{*}e_c(m\bar d+nd).
\]
The \(\Delta=0\) and \(k=0\), \(\Delta\ne0\) contributions have respective rows \(F_{\rm diag}=(j-t)/2\) and \(F_{\rm zero}=j-t/2-b/2\). For the first count \((h_1,h_2)=v(\alpha,\beta)\), \(v\ne0\). For the second use the Ramanujan bound and divide \((q,\Delta)\) into \((g,\Delta)(\alpha,h_1)(\beta,h_2)\), summing each divisor average using the nonzero \(h_i\). The two remaining coefficients are supported at \(n=|\Delta|\asymp V\) and \(k\asymp K'\) in signed dyads. The \(k\) cutoff from Poisson is \(K'\ll qM_{\rm out}N^\chi/A\). Writing \(C=qM_{\rm out}\) for this paragraph, separate the smooth weight \(W(n/V,k/K',c/C)\) by Fourier inversion in its first two coordinates after replacing its third coordinate by \(\sqrt{(n/V)(k/K')}/(y/Y_o)\), where \(y=4\pi\sqrt{Pnk}/c\) and \(Y_o=4\pi\sqrt{PVK'}/C\). Include the factor \(c/C\) in the transformed weight. This puts \(S(Pn,\pm k;c)/c\) against a test of support \(y\asymp Y_o\). The auxiliary Fourier variables \(\xi,\xi'\) are at most \(N^\rho\) after a Schwartz truncation. The \(k\) coefficient is exactly \(\psi_2(k/K')e(k\xi'/K')\), with \(\psi_2\) a smooth dyadic cutoff. These operations are [P6, (Sp.2)–(Sp.3)]. They involve no lower bound on the spectral level.

The analytic inputs inherited from [P6] are the same-cusp inverse Kuznetsov formula in the \(S/c\) normalization, its derivative bound (Sp.8), the positive forward Maass formula and weight-\(\kappa\) Petersson formula, and the fixed-index and sequence large sieves. For the reader checking normalization, the coefficients are \(R_F(n)=\sqrt{|n|}\rho_F(n)\) for the \(W_{0,it}\) expansion of a Maass form, \(R_F(n)=(\Gamma(\kappa)/(4\pi)^{\kappa-1})^{1/2}n^{-(\kappa-1)/2}\psi_F(n)\) for the \(e(nz)\) expansion of a holomorphic form, and \(R_{\mathfrak a}(n,t)=\sqrt{|n|/\cosh(\pi t)}\,\rho_{\mathfrak a}(n,t)\) at a width-one Eisenstein cusp. The basis is orthonormal for the unnormalized hyperbolic measure. The Maass spectral weight is \(1/\cosh(\pi t_F)\) with these \(R_F\). The holomorphic Petersson geometric multiplier is \(2\pi(\kappa-1)i^{-\kappa}\). In inverse Kuznetsov the sign \(\pm\) acts on the second index, with test transforms \(\widetilde\phi(t)\) for the same sign and \(\check\phi(t)\) for the opposite sign in [BHM, (2.10)–(2.12)]. The initial inverse weight has support \(y\asymp Y_o\). Its regular transform at height \(T\) is at most
\[
C_A \max_{k\le A+1}Y_o^k\|\phi^{(k)}\|_\infty
\,\frac{1+|\log Y_o|}{1+Y_o}
   \left(\frac{1+Y_o}{1+T}\right)^A ,
\]
and on the exceptional spectrum is at most a fixed seminorm times \((1+|\log Y_o|)(1+Y_o^{-2\nu})\). These are [P6, (Sp.8) and the exceptional companion]. In this normalization the oldform dilation multipliers for \(u,v\mid q/q_0\), \(q_0\mid q\), give \(N^\varepsilon(q_0/q)\sqrt{uv}\). Since \((P,q)=1\), Hecke extraction gives \(r_M\mid P\), \((r_M,q_0)=1\), and first index \(P/r_M\). The product polynomial on the second side is the sum over \((e,q_0)=1\) of the sequences
\[
L_e=K'/(ve),\quad X_e=V/(ur_Me),\quad U_e=L_eX_e/q_0=U_1/e^2,
\quad a_m=A_{ur_Mem},\quad
d_e(n)=\sum_{mk=n}a_m\psi_2(k/L_e)e(k\xi'/L_e).
\tag{2.5}
\]
The coefficient \(A_{|\Delta|}\) carries the separated unit phase in \(|\Delta|\). In every occurrence of it choose a fixed sign \(\sigma_i\) with \(\Delta_i=\sigma_i ur_Me\,m_i\). Conjugate the second coefficient in the spectral square. The finite number of signs is harmless. The Hecke product rule is \(\lambda(l)\lambda(k)=\sum_{e\mid(l,k),(e,q_0)=1}\lambda(lk/e^2)\).

For clarity, the large sieve facts used here give the first square \(T^\varepsilon(T^2+\sqrt{P/r_M}/q_0)\) and the second square \((T^2+Z/q_0)\|d\|_2^2\) for support length \(Z\). The exceptional-only version uses \(T=1\). Also
\[
\|d_e\|_2^2\ll_\varepsilon N^\varepsilon L_e\|a\|_2^2,\qquad
\sum_e L_e^{1/2}\|A_{ur_Me\cdot}\|_2
 \ll_\varepsilon N^\varepsilon (K'/v)^{1/2}\|A_{ur_M\cdot}\|_2.
\tag{2.6}
\]
For the second inequality, sum \(L_e\) harmonically and use that an index occurs in at most a divisor-bounded number of squared norms. The complete inverse spectrum can be used with the old sieve. For the forward improvement restrict the inverse spectrum to regular parameters and even weights at most \(Q_*=N^\rho\), retaining all exceptional parameters. The regular inverse transform decays to arbitrary order in height beyond \(Q_*\) by (Sp.8), since \(Y_o\ll N^{O(\zeta+\chi)}\). All unretained inverse-spectrum terms are \(O(N^{-100})\) after normalization by taking the derivative order sufficiently large after \(\rho\) is fixed. The continuous spectrum can be estimated separately throughout and has the row in §2.3. These are the usual inverse and forward inputs listed in §9. Only fixed-order kernel seminorms occur in the retained estimates.

### 2.3 The ten-variable ledger

Set \(s=N^S,g=N^G,q=N^Q,q_0=N^{Q_0},u=N^U,v=N^{V_d},r_M=N^{R_M}\), \(x=\log_N V\), \(k=\log_N K'\). In this ledger the ten independent block coordinates, for fixed \(a,b,p\), are \((j,t,S,G,Q_0,U,V_d,R_M,x,k)\). The expressions
\[
\begin{gathered}
Q=2t-2S-G,\quad x_0=j+t-S-G,\quad k_0=b+t-a-2S-G,\quad
R_f=(j-t+S+G)_+,\\
m_2=\min(2j+R_f,x+2R_f),\quad D_1=((p-S)/2-Q_0)_+,\\
B_1'=(2(Q+b-t)-(p-S)-x-k)_+,\quad \nu=7/64
\end{gathered}
\tag{2.7}
\]
are derived coordinates. Use \(S+G\le t,\ Q_0+U,Q_0+V_d\le Q\), \(0\le x\le x_0,\ 0\le k\le k_0\). In the exact scale calculation take \(0\le j\le c_*\). Frequency padding of size \(O(\zeta+\chi+1/\log N)\) is discussed in §7. The fibre bound is \(\|A_V\|_2^2\ll\min(J^2(1+J/(D/(sg))),V(1+J/(D/(sg)))^2)\), since each fibre lies on a translate of \(\mathbf Z(\alpha,\beta)\).

Let \(E\) be the exponent after the outer square root and division by \(\|\beta\|_\infty AB\). The common prefix in \(4E\) is \(\mathcal B=2(t-b-2S-G)\). Indeed the Cauchy factor \(AM_{\rm out}\), the \(A/C\) in Poisson and the \(C\) in separation give \(1/(DB)\) before the \(O(D^2/(s^2N^G))\) ordered factor pairs, and the outer square root doubles the resulting exponent in \(4E\). Write
\[
\mathcal F=\mathcal B+2(Q_0-Q)+U+V_d+D_1+2\nu B_1'.
\]
The common diagonal, the old density, the forward length and the forward gcd row, respectively, before adding \(\mathcal F\), are
\[
k-V_d+m_2,\quad
2k+x+m_2-U-2V_d-R_M-Q_0,\quad
4j+k+x-U-V_d-R_M-Q_0,\quad
4j+G+2k-2V_d-Q_0.
\tag{2.8}
\]
These entries follow by multiplying the first square, the second square and the square of the dilation factor. For the forward entries the second square is bounded by the diagonal plus \(J^4U_1+gJ^4L_1^2/q_0\), after (2.6) and harmonic summation in \(e\). Section 3 verifies this geometric estimate including the lower levels where it is used here.

For reference, the common diagonal, continuous spectrum and high-level gcd are bounded by
\[
\begin{aligned}
4E_{\rm diag}&\le 2j+3t-a-b+(p/2-2t)_+
                       +2\nu(c_*-j)_++2\nu(t-j)_+,\\
4E_{\rm cont}&\le 2j+3t-a-b+(b-a-t)_+,\\
4E_{\rm gcd,hi}&\le 4j+2t-2a+2\nu(c_*+t)_+ .
\end{aligned}
\tag{2.9}
\]
For the diagonal, \(2(Q_0-Q)+U+D_1\le((p-S)/2-Q)_+\). The \(k\) endpoint is increasing even with \(B_1'\). At \(k_0\) the maximum in \(x\) of \(m_2+2\nu B_1'\) occurs at \(2j-R_f\), with \(x_0-(2j-R_f)=(t-S-G-j)_+\). Insert this and \(R_f\le S+G\) to get the displayed row. The continuous sieves give \(\mathcal B+2j+R_f+k+(x-Q)_++(k-Q)_+\). Insert \(x_0,k_0\). In the high gcd row use \(Q_0+U\le Q\), \(V_d\ge0\), \(k=k_0\) and \(B_1'\le(c_*+t-S-G)_+\). The old high-density estimate when \(q_0\ll X_1\) is also bounded by the last line, using \(Q_0\le x-U-R_M+O(1/\log N)\). Thus if that case arises no new length estimate is required there. In fact within our polygon, if \(Q_0>(p-S)/2\) then \(q_0>2X_1\) for large \(N\), since \((p-S)/2-x_0\ge 3p/2-a-3b/2+S/2+G\), which is at least \(9/88\) at the parents and increases under (2.2), up to the padding.


## 3. The geometric square and the low-level extension

The positive forward Maass formula uses the even test
\(h_Q(t)=\exp(1-(t/Q_*)^2)(t^2+1/4)/(1/4-\nu^2)\). It is at least one on the retained regular and exceptional parameters, and nonnegative on the real axis and the full unitary complementary interval. The contribution from Eisenstein series is nonnegative and can be dropped in the upper bound. Petersson gives the same reduction for each retained even weight. In both cases the bound is the diagonal \(O(Q_*^C\|d_e\|_2^2)\) plus the absolute value of a signed geometric quadratic form. The forward kernels \(\mathcal H\) are \(\phi_+\) and \(J_{\kappa-1}\), with weights and harmless constants as in [P6, (3)–(5)]. On positive compact ratios of \(y\), their bounds are
\[
|(y\partial_y)^j\mathcal H(y)|\ll_j Q_*^{C+j}y^\sigma\quad (y\le1),\qquad
\mathcal H(y)=y^{-1/2}\sum_\pm e^{\pm iy}\psi_\pm(y),\quad
|y^j\psi_\pm^{(j)}(y)|\ll_j Q_*^{C+j}\quad (y\ge1).
\tag{3.1}
\]
Here \(\sigma=2\) for \(\phi_+\) and \(\sigma=1\) works uniformly for \(\kappa\ge2\). The first Maass bound follows by moving the \(J\)-integral from \(\Im t=0\) to \(\Im t=-1\), with the zero of \(h_Q\) canceling the pole at \(-i/2\). The integer-order bound follows from the power series. The symbols in the second bound come from the quadratic saddle of the \(K_{2it}(\pm iy)\) integral and the periodic integral of \(J_{\kappa-1}\). An exact quadratic coordinate is \(w=2\sinh(v/2)\) in the first case. Rescale \(w\) by \(y^{-1/2}\) and integrate by parts away from the saddle. The two integer-order saddles use \(\sin v=\pm(1-w^2/2)\). This gives (3.1) with a fixed power of \(Q_*\) for every fixed number of derivatives used below.

Write \(L=L_e,X=X_e,\Omega_H=U_e/H\) on a layer \(c=q_0\ell,\ \ell\asymp H\). After two ordinary Poisson summations the signed form is
\[
\sum_{q_0\mid c}\frac{L^2}{c}\sum_{m,m'}a_m\overline{a_{m'}}
\sum_{d\bmod c}^{*}
\sum_{\substack{r'\equiv m\bar d\ (c)\\s'\equiv-m'd\ (c)}}
\iint \psi_2(x)\psi_2(y)\,
\mathcal H(4\pi L\sqrt{mm'xy}/c)
e\bigl(-(Lr'/c-\xi')x+(Ls'/c-\xi')y\bigr)\,dx\,dy .
\tag{3.2}
\]
The signs result by relabeling the original unit by its negative after Poisson. The two shifts are retained. The modes \(m,m'\) are positive. At \(q_0>2X_1\) both \(r',s'\) are nonzero. The following argument also permits \(q_0\le2X_1\).

For \(r's'\ne0\) put \(d_*=(m,m',c)\) and \(z=(r's'+mm')/c\). Division by \(d_i=(m_i,c)\) and CRT give \(z\in d_*\mathbf Z\) and at most \(d_*\) lifts per frequency pair. On any interval of \(z\) of length \(D_z\) the sum of lifts is \(O_\varepsilon(N^\varepsilon(d_*+D_z))\): for each \(z\) factor the nonzero integer \(cz-mm'=r's'\). All variables can first be restricted to polynomial size using integration by parts and the Weil bound. For example the tail \(c>N^{1000}\) before Poisson uses \(|\mathcal H(4\pi\sqrt{nn'}/c)|\ll Q_*^C\sqrt{nn'}/c\) and \(|S(n,n';c)|\ll c^{1/2}\tau(c)(n,n',c)^{1/2}\); since \(n,n'\ll N^5\) it is \(O(N^{-100}L\|a\|_2^2)\).

In the large-\(\Omega_H\) range, the matching branches of (3.1) have \(|r'-c\xi'/L|,|s'-c\xi'/L|\asymp X\). Nonmatching branches are negligible when \(\Omega_H>N^{C\rho}\), by integration in \(x\) or \(y\). With \(y=xw^2\), put \(\widetilde s=s'-c\xi'/L,\ \widetilde r=r'-c\xi'/L,\ M_1=\sqrt{mm'}\). The phase becomes
\[
(Lx/c)\left(\widetilde s(w+\sigma M_1/\widetilde s)^2-
                 \widetilde r-M_1^2/\widetilde s\right)
\]
on the sign-\(\sigma\) branch. If the last constant is larger than \(N^{C\rho}c/L\) in modulus, integration in \(x\) near the saddle and in \(w\) away from it gives negligible error. In detail, when the \(w\)-distance to the saddle is at most a small multiple of \(\sqrt{|\widetilde r+M_1^2/\widetilde s|/|\widetilde s|}\), the \(x\)-derivative has the size of that constant times \(L/c\). At greater distances integration in \(w\) on dyadic annuli gives arbitrary powers of \(\Omega_H\) times the squared distance in the denominator. In the retained range, substitution of \(r'=(cz-M_1^2)/s'\) gives
\[
\widetilde r\widetilde s+M_1^2
 =\frac{c(s'-c\xi'/L)}{s'}(z-z_0(s')),\qquad
z_0(s')=\frac{\xi'}{L}\left(s'-\frac{M_1^2}{s'-c\xi'/L}\right).
\]
Since \(|z_0(s')|\ll N^\rho X/L\), all retained \(z\) belong to an interval \(D_z\ll N^{C\rho}X/L\). The quadratic integral in \(w\) is \(O(\Omega_H^{-1/2})\) against a bounded-variation symbol. The kernel already gives \(\Omega_H^{-1/2}\). Thus its total size is \(O(Q_*^C\Omega_H^{-1})\).

For \(\Omega_H\le N^{C\rho}\), integration by parts in the linear phases restricts \(|r'|,|s'|\ll N^{C'\rho}c/L\) and gives \(D_z\ll N^{C''\rho}c/L^2\). The kernel then has size \(O(Q_*^C\min(1,\Omega_H^\sigma))\), allowing \(N^{O(\rho)}\) losses. The derivative orders can be taken sufficiently large for all discarded tails. Consequently the length term is \(N^{\varepsilon+O(\rho)}J^4H\) per large-parameter layer and \(N^{\varepsilon+O(\rho)}J^4H\min(1,\Omega_H^\sigma)\) per remaining layer. The large-parameter length therefore saves \(N^{-\log_N\Omega_H}\) relative to \(J^4U_e\).

For the gcd term, \(\sum_{\ell\asymp H}(m,m',q_0\ell)\ll N^\varepsilon H(m,m',q_0)\) by divisor expansion. Since \(q_0\mid g\alpha\beta\), use \((m,m',q_0)\le g(m,m',\alpha\beta)\). If \(d\mid\alpha\beta\) and \(d\mid m\), then \(ud\mid\Delta\). The primitive coprime pair \(\alpha,\beta\) forces the parts of \((ud,\alpha\beta)\) into the corresponding nonzero \(h_i\), so that
\[
\sum_{d\mid m}|a_m|\ll J^2/(ud,\alpha\beta).
\tag{3.3}
\]
At \(l^a\parallel\alpha\beta\), \(l^b\parallel u\) with \(b\ge0\), one has
\(\sum_{i=0}^a\varphi(l^i)l^{-2\min(a,b+i)}\ll l^{-\min(a,b)}\), by splitting at \(i=(a-b)_+\). Thus
\[
\sum_{\ell\asymp H}\sum_{m,m'}|a_ma_{m'}|(m,m',q_0\ell)
\ll_\varepsilon N^\varepsilon\,\frac{g HJ^4}{(u,\alpha\beta)}
\le N^\varepsilon\frac{g^2 HJ^4}{u}.
\tag{3.4}
\]
Dropping the \(u\) restriction before the same calculation gives the familiar \(gHJ^4\). The geometric gcd terms after summation over \(H\) are therefore bounded by \(N^{\varepsilon+O(\rho)}J^4L^2/q_0\) times \(g\), or \(g^2/u\) when the latter is used.

Here is the zero-axis count. At large \(\Omega_H>N^{C\rho}\), a zero frequency is nonmatching and the same integration by parts applies. Otherwise \(r'=0\) implies \(c\mid m\), and the nonzero \(s'\)'s lie among the nonzero multiples of \((m',c)\) in a box of size \(N^{O(\rho)}c/L\). Multiplicity is at most \((m',c)\). The total is \(O(N^{O(\rho)}c/L)\), including when that gcd is larger than the box. After the factor \(L^2/c\), use \(\sum_{c:q_0\mid c,\ c\mid m}1\ll N^\varepsilon\) and
\(\sum_{q_0\mid m}|a_m|\ll J^2g/(uq_0)\), because \(q_0u\mid g\alpha\beta\). Both single-zero axes cost at most \(N^{\varepsilon+O(\rho)}LJ^4g/(uq_0)\). The double zero has at most \(\varphi(c)\) lifts and costs at most \(N^{\varepsilon+O(\rho)}L^2J^4g/(uq_0)\). Since \(L\gg1\) on a nonempty block, both are absorbed into (3.4)'s contribution.

When \(Q_0\le(p-S)/2\), \(Q_0+D_1=(p-S)/2\). Using (2.8), the length row after the \(x,k\) endpoints is at most
\[
5j-a-b+p/2+2\nu(c_*-j)_+ -7S/2-2G-R_M.
\]
For the gcd row, replace \(G\) by \(2G-U\) in (2.8), and insert \(k_0\). The result is at most
\[
4j-2a+p/2+2\nu(c_*+t)_+-9S/2-V_d.
\tag{3.5}
\]
The two corner rows are \(4(a+b)-9p/2\) and the \(j=c_*,t=b/2\) value of (3.5). The geometric proof includes the entire \(q_0\le2X_1\) range, also covering any level below the singleton-density split but above \(2X_1\). The weight-2 length bound here sums logarithmically, which suffices.

## 4. Full-conductor local folding

### 4.1 A pointwise block estimate

Let \(T_D=\sqrt{\alpha\beta}=D_\alpha\) and suppose \(J^2\ll T_D\). The following estimate is for a single modulus \(c=q_0\ell\) with \(\ell\asymp H\). After separation of the Bessel and rectangular weights, let \(\mathcal M_H\) be the total absolute weight of that separation, with each remaining bounded test and fibre phase normalized to have supremum \(O(1)\). In §6 we use \(\mathcal M_H\ll N^{O(\rho)+\varepsilon}\Omega_H\) for all \(H\). Define
\[
F=c/f,\qquad \Gamma_c=\frac{\alpha\beta}{(c,\alpha\beta)},\qquad
E_c=\prod_{l\mid\alpha\beta}l^{(v_l(c)-v_l(\alpha\beta))_+}.
\]
For every packet \(d_i=(m_i,c)\), \(f\mid c/[d_1,d_2]\), its signed contribution to (3.2), with the \(L^2/c\) included, satisfies
\[
|\mathcal G_{d_1,d_2,f}(c)|
 \ll_\varepsilon N^\varepsilon\mathcal M_H\,
 J^2\frac{\Gamma_c\sqrt{E_c}}{D_\alpha}
 \bigl(L^2+FgHD_\alpha\bigr).
\tag{4.1}
\]
This estimate treats all prime powers, including primes common to \(q_0\) and \(\ell\).

For the proof, first write \(m_i=d_i z_i\), \(c_i=c/d_i\). In (3.2), \(d_i\) divides the corresponding physical frequency. Write the resulting physical frequencies as \(R_1,R_2\). One needs \(R_i,z_i\) units modulo \(c_i\) and
\(R_1R_2\equiv-z_1z_2\bmod c_*'\), where \(c_*'=c/[d_1,d_2]\). If these conditions hold, CRT on the equations for \(d\) gives exactly \(\varphi(c)/\varphi(c/(d_1,d_2))\) lifts. Indeed the compatible unit class is fixed modulo \([c_1,c_2]=c/(d_1,d_2)\), and reduction on unit groups is onto. Orthogonality modulo \(c_*'\) introduces \(\chi(R_1R_2)\overline{\chi(-z_1z_2)}\). Writing \(\chi\) by its actual primitive conductor \(f\mid c_*'\) gives density \(\varphi(f)/\varphi(c_*')\) when the primitive average is divided by \(\varphi(f)\). The product of lift and density is \(\ll_\varepsilon N^\varepsilon d_1d_2 f/c\). No cardinality lower bound for the primitive family is used.

For each \(i\), the only extra unit masks are on primes dividing \(c_i\) but absent from \(f\). Expand the physical masks by Möbius, with \(R_i=b_iR_i'\) and \((b_i,f)=1\). Expand the fibre masks by additive Fourier after Möbius. For example \(1_{a\mid z_i}=a^{-1}\sum_{w\bmod a}e(w z_i/a)\), which splits into two bounded phases because \(z_i=\sigma_i(\beta h_{i,1}-\alpha h_{i,2})/(ur_Me d_i)\) on the support. The total cost is divisor-bounded. This convention keeps \(D_i=ur_Me d_i\) throughout. In particular the exact condition \(d_i=(m_i,c)\) is retained in the packet.

Put \(Y_i=c/(L d_i)\) and \(\tau_f(\chi)=\sum_{w\bmod f}\chi(w)e_f(w)\). The separated physical functions are \(\widehat W_1(b_1R'_1/Y_1)\) and \(\widehat W_2(-b_2R'_2/Y_2)\) with \(W_i\) supported in a fixed positive compact interval. The shifts from (3.2) have already been absorbed into \(W_i\). Completing the two primitive character sums gives factors
\[
\frac{Y_1}{b_1 f}\chi(-1)\tau_f(\chi),\qquad
\frac{Y_2}{b_2 f}\tau_f(\chi),
\qquad \Lambda_i=L d_i b_i f/c
\]
and dual sums over \(k_i\asymp\Lambda_i\) with bounded weights, containing \(\bar\chi(k_i)\). The original \(\bar\chi(-1)\) cancels the first Poisson sign. The factors \(\chi(b_1b_2)\) from the masks remain. This follows directly from \(\sum_{w\bmod f}\chi(w)e_f(vw)=\bar\chi(v)\tau_f(\chi)\) for primitive \(\chi\), including the vanishing at nonunit \(v\). At \(f=1\) use the single trivial character and ordinary Poisson. The dual support is positive, so if a dual interval is too short to contain a positive integer its contribution is zero. In every nonempty packet the dual product \(x'=k_1k_2\) has divisor-bounded coefficient \(b(x')\) and spans \(O(M)\), where
\[
M=\Lambda_1\Lambda_2=L^2d_1d_2 b_1b_2/F^2,\qquad
\frac{L^2}{c}\frac{\varphi(c)}{\varphi(c/(d_1,d_2))}
\frac{\varphi(f)}{\varphi(c_*')}\frac{Y_1Y_2}{b_1b_2f}
\ll_\varepsilon\frac{N^\varepsilon}{b_1b_2}.
\tag{D}
\]

Split \(f=f_\alpha f_\beta f_\perp\) by the disjoint supports of \(\alpha,\beta\) and their complement. For coprime \(f=AB\), the Gauss identity is
\(\tau_f(\chi_A\chi_B)=\chi_A(B)\chi_B(A)\tau_A(\chi_A)\tau_B(\chi_B)\).
Let \(D'=f_\alpha f_\beta\), \(T=f_\perp\) and \(c_b=b_1b_2\). On \(T\) use both linear identities
\[
\epsilon_T(\chi)\bar\chi(z_i)=T^{-1/2}\sum_{t_i\bmod T}\chi(t_i)e_T(t_i z_i),
\qquad \epsilon_T(\chi)=\tau_T(\chi)/\sqrt T.
\]
The surviving primitive average is
\[
\frac1{\varphi(T)}\sum_{\chi\bmod T}^{*}\chi(D'^2 c_b t_1t_2\overline{x'})
=\frac1{\varphi(T)}\sum_{d\mid T}\mu(T/d)\varphi(d)
           1_{x'\equiv D'^2 c_b t_1t_2\ (d)},
\qquad (t_1,T)=(t_2,T)=(x',T)=1.
\tag{4.2}
\]
This is Möbius inversion of induction of characters, valid for prime powers. On each fibre the exact additive separation is
\[
e_T(t_i z_i)
 =e\!\left(\frac{t_i\sigma_i\beta h_{i,1}}{TD_i}\right)
  e\!\left(-\frac{t_i\sigma_i\alpha h_{i,2}}{TD_i}\right).
\]
The larger factors retain Gauss squares and unit twists. Thus the calculation never opens a Kloosterman sum of modulus \(c\). The argument equally works with signs \(\sigma_1,\sigma_2\) in the fibres. These signs cancel in product equalities. The cases \(T=1\) and empty primitive families use the same formulas with the stated conventions.

### 4.2 The residue graph and local Parseval

Fix the linear phases in (4.2). At \(l\mid\alpha\), use \(a=v_l(\alpha),s=v_l(f),d_i'=v_l(D_i)\). The vertex classes for \(h_{i,2}\) and \(h_{i,1}\) have moduli \(l^{r_i}\) and \(l^{d_i'}\), where \(r_i=(s+d_i'-a)_+\). The edges express \(\beta h_{i,1}\equiv\alpha h_{i,2}\bmod l^{d_i'}\). Fixing the second class fixes the first. A first class with an edge has degree \(l^{r_i-(d_i'-a)_+}\) and consists of multiples of \(l^{\min(a,d_i')}\). Within one edge, \(z_i\bmod l^s\) depends only on \(h_{i,1}\). For \(l\mid\beta\) exchange the roles. At other primes dividing \(D_i\) the relation is a bijection of the two \(l^{d_i'}\)-classes.

Over all primes, take the CRT product of these graphs. Write \(n_1(v_1),n_2(v_2)\) for the number of nonzero integers in each class in the signed \(J\)-interval. Cauchy on the edges gives
\[
\sum_{(v_1,v_2)}\sqrt{n_1(v_1)n_2(v_2)}
\le \left(\sum_{v_1}\deg(v_1)n_1(v_1)\right)^{1/2}
     \left(\sum_{v_2}\deg(v_2)n_2(v_2)\right)^{1/2}.
\]
The sum of \(n_1(v_1)\) over eligible first classes is bounded by \(O(J/d)\) where \(d\) is the product of the required divisors on that side, by counting nonzero multiples. This is valid for \(d>J\) as well, since the count is zero past the fixed support. The quotient of the two degree factors by these divisors gives \(l^{(r_i-d_i')/2}\) at \(l\mid\alpha\) or \(l\mid\beta\). The two opposite-side weights can therefore be summed with a cost \(O(J)\) per fibre and with the prime factor
\[
l^{\{(s+d'_1-a)_++(s+d'_2-a)_+-d'_1-d'_2\}/2}
\tag{A}
\]
for the two fibres together. This proof uses actual class populations before Cauchy and so incurs no rounding cost when the class modulus exceeds \(J\).

For a fixed pair of edges, the \(\alpha\)-side local function of \(x'\) is a convolution of two \(\alpha\)-side fibres with
\[
B_\alpha(x')=\frac1{\varphi(f_\alpha)}
  \sum_{\chi_\alpha}^{*}\epsilon_{f_\alpha}(\chi_\alpha)^2
             \chi_\alpha(\text{fixed unit})\,\overline{\chi_\alpha(x')}\,\mathcal A_\alpha(\chi_\alpha).
\]
Here \(\mathcal A_\alpha\) is the product of the two fibre sums with \(\bar\chi_\alpha(z_i)\), using the actual conjugate on the second coefficient. The weights on each side have modulus at most a constant. The \(\beta\)-side has the analogous expression. Mean square on the residue classes is bounded, by multiplication-character Parseval, by the fibre product energy divided by \(\varphi(f_\alpha)\). Indeed each primitive Gauss multiplier has modulus one. Dropping the primitive restriction in the positive moment recovers the unit product congruences.

Multiplying a local product congruence \(z_1z_2\equiv z'_1z'_2\bmod f_\alpha\) by \(D_1D_2\), then reducing modulo \((f_\alpha,\alpha)\), yields
\(h_{1,1}h_{2,1}\equiv h'_{1,1}h'_{2,1}\bmod(f_\alpha,\alpha)\).
Each product integer is nonzero and \(O(J^2)\). In a specified residue there are \(O(1+J^2/(f_\alpha,\alpha))\) candidates and each has \(O_\varepsilon(N^\varepsilon)\) representations. Thus the local mean square is
\[
\ll_\varepsilon\frac{N^\varepsilon}{f_\alpha}
   \left(1+\frac{J^2}{(f_\alpha,\alpha)}\right)n_{1,\alpha}n_{2,\alpha},
\tag{4.3}
\]
where \(n_{i,\alpha}\) are the actual populations of the relevant classes. The \(\beta\) estimate is identical with the roles exchanged. When \(J^2\ll D_\alpha\), the product of their two collision factors after square roots is at most \(N^\varepsilon(\alpha\beta/(f,\alpha\beta))^{1/2}\).

For each projection modulus \(d\mid T\), the progression in (4.2) passes periodically through \(f_\alpha\) and \(f_\beta\), since both are coprime to \(d\). Separate Cauchy in the two periods gives
\[
\sum_{x'\equiv v\ (d)} |b(x')B_\alpha(x')B_\beta(x')|
 \ll_\varepsilon N^\varepsilon\bigl(M/d+\max(f_\alpha,f_\beta)\bigr)
                  \|B_\alpha\|_{\mathrm{mean},2}\|B_\beta\|_{\mathrm{mean},2}.
\]
Summing over \(t_1,t_2\) costs at most \(T^2\). Their prefactor is \(1/T\), and a projection coefficient is \(\ll_\varepsilon N^\varepsilon d/T\). The net progression factor is therefore \(N^\varepsilon(M+T\max(f_\alpha,f_\beta))\). Sum the residue edges using (A) and the real populations in (4.3). These calculations prove the claimed progression estimate before the prime-power simplification.

### 4.3 Prime-power simplification and layer averaging

At \(l\mid\alpha\beta\), write \(\xi_l=v_l(c)-a\) and \(v_i=v_l(d_i)\). The conditions \(f\mid c/[d_1,d_2]\) give \(v_i\le v_l(F)\) and \(d_i'\ge v_i\). In the \(M\)-term, \(b_1b_2\) cancels via (D). The residual exponent relative to \(1/D_\alpha\) at \(s\ge a\) is at most \((s-a)/2+v_1+v_2-2v_l(F)\le(\xi_l)_+/2\). At \(s<a\), put \(z=a-s>0\). The exponent is bounded by
\[
z-\frac{\min(z,d'_1)+\min(z,d'_2)}2+v_1+v_2-2(z+\xi_l).
\]
Each \(v_i-\frac12\min(z,v_i)\) is increasing in \(v_i\). If \(\xi_l\ge0\), its maximum on \(v_i\le z+\xi_l\) is \(z/2+\xi_l\). If \(\xi_l<0\), the maximum is \((z+\xi_l)/2\). The resulting local bound in both cases is
\[
l^{(\xi_l)_+/2+(-\xi_l)_+}.
\tag{E}
\]
Primes outside \(\alpha\beta\) have exponent at most zero by \(d_1d_2\mid F^2\).

For the progression remainder discard \(d_1d_2/F^2\) and \(1/(b_1b_2)\). The local exponent relative to \(1/D_\alpha\) is at most \((s-a)/2\) when \(s\ge a\), and at most \(a-s\) when \(s<a\). The latter is at most \((-\xi_l)_+ + v_l(F)\). Moreover
\[
T\max(f_\alpha,f_\beta)\le g\ell\max(\alpha,\beta)\ll gHD_\alpha
\]
because \(c\mid g\alpha\beta\ell\) and the product on the left omits one entire prime support. Hence the progression remainder has the additional factor \(FgHD_\alpha/L^2\), which proves (4.1).

We have \(\Gamma_c\le q/q_0\). If \(\ell_{\rm sh}\) is the part of \(\ell\) supported on primes of \(\alpha\beta\), then \(E_c\le g\ell_{\rm sh}\), and
\[
\sum_{\ell\asymp H}\sqrt{\ell_{\rm sh}}
\ll H\sum_{\substack{d\ge1\\l\mid d\Rightarrow l\mid\alpha\beta}}d^{-1/2}
=H\prod_{l\mid\alpha\beta}(1-l^{-1/2})^{-1}\ll_\varepsilon HN^\varepsilon .
\tag{4.4}
\]
The last bound follows by separating finitely many small primes and comparing each remaining Euler factor to \(l^\varepsilon\). The absolute-value loss in (4.4) is in the outer moduli only, after the finite Gauss sums have been evaluated.


## 5. Activity, nonunits and the conductor split

### 5.1 The old row as a deficit budget

In the high singleton-density range \(Q_0>(p-S)/2\) put \(\delta_q=Q-Q_0\) and
\(\Delta_j=c_*-j,\ \Delta_t=b/2-t,\ \Delta_x=x_0-x,\ \Delta_k=k_0-k\).
These are nonnegative in the exact-scale calculation. Then \(B_1'=\Delta_j+\Delta_x+\Delta_k\). The old forward length row, evaluated at \(e=1\), is
\[
\begin{aligned}
r&=-2b-2S-G-\delta_q+4j+k+x-R_M+2\nu B_1'\\
 &=4a+5b-5p-(5-2\nu)\Delta_j-2\Delta_t
 -(1-2\nu)(\Delta_x+\Delta_k)-5S-3G-R_M-\delta_q .
\end{aligned}
\tag{B}
\]
The \(e\)th old length square carries \(e^{-2}\) on top of this row. Use the old estimate when \(r<-\epsilon_*\), where the positive tolerance \(\epsilon_*\) is fixed in §7. On the active blocks \(r\ge-\epsilon_*\), the deficit budget gives \(2\Delta_t+5S+3G\le4a+5b-5p-r\), whence
\[
\begin{aligned}
\log_N(D_\alpha/J^2)
 &= (t-S-G)-2j+O(1/\log N)\\
 &\ge \frac b2-2c_*-\frac{4a+5b-5p-r}{2}+O(1/\log N)\\
 &=\frac92p-4(a+b)+\frac r2+O(1/\log N).
\end{aligned}
\tag{C}
\]
In particular the parent low-length clearance, preserved by contraction, supplies the integer lifting guard in (4.1). At the top corner \(D_\alpha=N^{24/88}\), \(J^2=N^{22/88}\). At the opposite top vertex \(D_\alpha=N^{13/48}\), \(J^2=N^{1/4}\).

Several uniform guards will be useful. The following bounds hold on the closed four-vertex polygon of Theorem 3 and contract under (2.2):
\[
4a+5b-5p\le4/88,\quad
4p-2a-5b\ge10/88,\quad
a+\tfrac92b-3p\le3/88,\quad
4a+\tfrac{17}{2}b-7p\le-4/88.
\tag{5.1}
\]
They follow either by evaluation at its four vertices or from the sum bound and the \(b\) bound. From \(4a+5b-5p=4c_*-(p-b)\), \(p-b=1-b_0+\mu\ge5/11\), and (B), an active block has
\[
j\ge \frac{10-4/(5-2\nu)}{88}-O(\epsilon_*)>\frac5{88}.
\tag{5.2}
\]
Also \(D_\alpha/J\) grows as a fixed power of \(N\) by (C) and (5.2), so each exact difference has \(O(1)\) representations. In particular \(\|a_e\|_2^2\ll J^2\).

If one \(d_i=(m_i,c)\) is at least \(N^{5/88}\), use the bound \(O(J^2/d_i+J)\) for that fibre mass, obtained by solving the linear congruence \(\beta h_1-\alpha h_2\equiv0\bmod d_i\). To verify the bound, force the \((d_i,\alpha)\)-part of \(h_1\) and the \((d_i,\beta)\)-part of \(h_2\), then count one residue class on one side modulo the remaining part. The main product count is \(O(J^2/d_i)\), and the end term is at most \(O(J)\). Summing over the divisor choices costs \(N^\varepsilon\). By (5.2) the length term saves \(N^{-5/88}\), giving the row at most \(-1/88\) before parameter padding. Its gcd term uses the original \(gHJ^4\) estimate of §3.

Independently, discard large-parameter layers with \(\log_N\Omega_H>r+\epsilon_*\) by the improved stationary length count of §3. At \(\Omega_H\le N^{O(\rho)}\) the distinction is absorbed in the permissible parameter losses, so in the retained active layers one may use \(\log_N\Omega_H\le\max(0,r)+O(\epsilon_*+\rho)\). Set \(\Gamma=\log_N(X_e/L_e)=x-k+V_d-U-R_M\). The exact expression (B) gives
\[
\begin{aligned}
\Gamma-r
&=2b+2S+G+\delta_q-4j-2k+V_d-U-2\nu B_1'\\
&\ge4p-2a-5b-2\nu\Delta_x.
\end{aligned}
\tag{5.3}
\]
For the inequality use \(t\le b/2\), \(U\le\delta_q\), \(V_d\ge0\) and the nonnegative deficits in \(j,k\). Since \(\Delta_x\le(4/88+\epsilon_*)/(1-2\nu)\), (5.1) gives the fixed lower bound \((10-28/25)/88-O(\epsilon_*)\) in (5.3). For the small nonunit packets \(d_i<N^{5/88}\), it follows that \(c\gg L_e^2d_i\). Indeed \(\log_N(c/L_e^2)=\Gamma-\log_N\Omega_H+O(1/\log N)\) and \(r\ge-\epsilon_*\). This length guard is used with \(f\le c/d_i\), and therefore implies \(c/(L_ed_i)\gg\sqrt f\).

### 5.2 Fourth moments and the adaptive cutoff

Work for a separated term of the geometric form, in the original primitive character expression before folding. Its \(i\)th fibre factor is a sum over \(h_1,h_2\) with \(d_i\mid\beta h_1-\alpha h_2\). To bound its fourth moment, first choose the two pairs on one side of the product congruence in \(O((J^2/d_i)^2)\) ways, using \(d_i<J\) and the preceding congruence count. Multiply the congruence of normalized fibre products by \((ur_Me d_i)^2\) and reduce on each of \((f,\alpha)\), \((f,\beta)\). For the two other pairs the product candidates and their representations are at most
\[
N^\varepsilon\bigl(1+J^2/(f,\alpha)\bigr)\bigl(1+J^2/(f,\beta)\bigr).
\]
By orthogonality, the fourth moment is bounded by the product of these expressions. The square root of the product of the two collision factors is at most \(N^\varepsilon(\alpha\beta/(f,\alpha\beta))^{1/2}\), by (C).

For the physical factor, after a Möbius mask \(b_i\), write \(Y=Y_i/b_i\). Primitive completion gives prefactor \(Y/\sqrt f\) and dual length \(f/Y\), with bounded coefficients. Counting products of the dual variables gives
\[
\|R_{i,b_i}\|_{4} \ll_\varepsilon N^\varepsilon
            (\sqrt Y+f^{1/4}).
\]
Indeed the unnormalized fourth moment of a bounded sequence of length \(T\) averaged over all characters modulo \(f\) is \(O_\varepsilon(N^\varepsilon T^2(1+T^2/f))\), by fixing one product and counting congruent integer products by divisors. Restricting to primitive characters with the same denominator can only lower it. The transformed supports are compact positive intervals, so empty dual intervals and conductor \(1\) obey the same estimate. The length guard (5.3) bounds this by \(N^\varepsilon\sqrt{Y_i}\), uniformly in \(b_i\). Minkowski over the masks has divisor-bounded cost.

Combining the four moments by Hölder and multiplying by \(L_e^2/c\), lift and conductor density, the separated packet is bounded by
\[
N^\varepsilon L_eJ^2\,\frac{(\alpha\beta/(f,\alpha\beta))^{1/2}}{F}
\le N^\varepsilon L_eJ^2\,\frac{N^{\delta_q/2}}{\sqrt F}.
\]
The last step uses \(\alpha\beta/(f,\alpha\beta)\le(q/q_0)F\). After the layer factor \(H\mathcal M_H\ll N^{O(\rho)+\varepsilon}U_e\), its row is at most
\(r-2\log_N e+W-2j+\delta_q/2-\frac12\log_N F\) where \(W=\log_N L_e\). Thus the signed estimate is needed only for
\[
\log_N F\le2\bigl(r+W-2j+\delta_q/2+\epsilon_*\bigr).
\tag{F}
\]
When the right side is negative there are no such packets. At the left top vertex, \(e=1\) gives the transition \(F=N^{6/88+2\epsilon_*}\). The complementary packets contribute a row at most \(-\epsilon_*-2\log_N e\). A fixed conductor index or a fixed nonunit divisor can attain the same exponent upper bound as the signed main row at a boundary point. The proof requires strict savings only for interior parents.

### 5.3 The incomplete progression term

In (4.1) the extra term relative to the uniform signed primary estimate is bounded by
\[
\frac{FgHD_\alpha}{L_e^2}.
\tag{G}
\]
Set \(E_e=\log_N e\) and \(h=\log_N(H/U_e)\). Then
\(\log_N H=h+x+k-U-V_d-R_M-2E_e-Q_0\).
Inserting (F) into the logarithm of (G), and then (B), gives
\[
-4b-3S-G-t+4j+3k+3x-U-V_d-3R_M-2E_e
    +4\nu B_1'+h+2\epsilon_* ,
\]
up to fixed-ratio padding. Each \(x,k\) slope is at least \(3-4\nu>0\). Insert \(x_0,k_0\). The \(j,t\) endpoint slopes remain positive. The result is
\[
4a+\tfrac{17}{2}b-7p-12S-7G-U-V_d-3R_M-2E_e
          +h+2\epsilon_*.
\tag{H}
\]
This keeps the progression remainder subordinate without an extra lower bound on the actual \(k\) or \(x\).

## 6. The Hecke parameter and the whole geometric range

### 6.1 Large \(e\) and the two density ranges

If \(U_1<1\), the second-square density is already of diagonal size. Otherwise put \(e_*=U_1^{1/4}\). Collect all \(e>e_*\) before using the old sieve. Their combined support has length \(O(q_0 U_1^{1/2})\), and (2.6) bounds the combined coefficient norm. The additional density exponent on top of the common diagonal expression \(\mathcal F+k-V_d+m_2\) is at most \((x+k-U-V_d-R_M-Q_0)/2\) in the case \(U_1\ge1\). Discard an \(O(1)\) factor in this logarithmic account. More generally with \(\vartheta=1/2\) the terms involving \(Q_0,U\) are \((2-\vartheta)Q_0+(1-\vartheta)U+D_1\) after taking \(\mathcal B-2Q\) out of the row. If \(D_1=0\), bound them by \((2-\vartheta)Q\). If \(Q_0\le(p-S)/2\), use \(Q_0+D_1=(p-S)/2\) and \((1-\vartheta)(Q_0+U)\le(1-\vartheta)Q\). In both cases the \(x,k\) endpoint slopes are nonnegative, since \(\vartheta\ge2\nu\). With \(m_2\le2j+S+G\), the high case is at most
\[
(2+\vartheta)j+3t-(1+\vartheta)a+(\vartheta-1)b+
2\nu(c_*-j)_+-(5+\vartheta)S-(2+\vartheta)G .
\]
The low case adds \(p/2-2t+3S/2+G\). The endpoints \(j=c_*,t=b/2\) give \(a+7b/2-5p/2\) and \(a+5b/2-2p\). Their respective values are \(-1/88,-5/88\) at the left top vertex and \(-1/48,-3/48\) at the right top vertex. This tail is bounded as one spectral norm, so no additional density loss comes from summing the individual \(e\)'s.

### 6.2 Mellin separation on a single product

For \(e\le e_*\), consider a modulus layer with \(H\ge1\). Let \(w=\log(\sqrt{mm'xy}/X_e)\). On the supports of (3.2) this lies in a fixed compact interval. After inserting a cutoff equal to one there, the Bessel factor is a function \(B(w)=\chi(w)\mathcal H(4\pi L_eX_e e^w/c)\), with \(L_eX_e/c\asymp\Omega_H\). For \(\Omega_H\ge1\), (3.1) gives
\[
\|B\|_2\ll Q_*^C\Omega_H^{-1/2},\qquad
\|B''\|_2\ll Q_*^C\Omega_H^{3/2}.
\]
Use Fourier in the convention \(B(w)=\int\widehat B(\tau)e^{i\tau w}\,d\tau/(2\pi)\). Cauchy–Schwarz below \(\Omega_H\) with \(\|B\|_2\), and above it with \(\|\tau^2\widehat B\|_2\), gives
\[
\int(1+|\tau|)|\widehat B(\tau)|\,d\tau\ll Q_*^C\Omega_H.
\tag{6.1}
\]
For \(0<\Omega_H<1\), the same argument split at \(1\) gives \(O(Q_*^C\Omega_H^\sigma)\). The Mellin factors are \(m^{i\tau/2},(m')^{i\tau/2},x^{i\tau/2},y^{i\tau/2}\), up to a constant of modulus one. The two smooth compact factors in \(x,y\) retain bounded modulus. For each fibre, the normalized \(m^{i\tau/2}\) factor on the fixed positive support is a smooth function of the normalized linear difference. Its one-dimensional additive Fourier \(L^1\) norm is \(O((1+|\tau|)^{1/2})\), by Cauchy below \(1+|\tau|\) and one derivative above it. Separate the sharp dyadic endpoint independently with a finite additive transform of \(O(\log(2N))\) cost, or the half-integer transition of §2.1. These two fibre separations explain exactly the weight \(1+|\tau|\) in (6.1). No high derivative of a twisted physical weight is used in the Gauss–Poisson step: that step returns the weight itself at a positive compact dual argument.

Consequently \(\mathcal M_H\ll N^{O(\rho)+\varepsilon}\Omega_H\) for every layer, and \(H\mathcal M_H\ll N^{O(\rho)+\varepsilon}U_e\). After (4.4), the signed primary square per layer is
\[
N^{\varepsilon+O(\rho)} U_e L_e^2J^2\frac{(q/q_0)\sqrt g}{D_\alpha}.
\tag{6.2}
\]
The normalized primary row is obtained from \(r-2E_e\) by adding \(2W-2j-(t-S-G)+\delta_q+G/2\). Insert the \(x,k\) endpoints to obtain
\[
4E_{\rm signed}\le
3j+3t+b-3a+2\nu(c_*-j)_+
-8S-\tfrac72G-2V_d-R_M-4E_e.
\tag{6.3}
\]
Its corner is \(11b/2-3p\). The power \(e^{-4}\) in (6.2) leaves \(e^{-2}\) after the spectral square root. Terms controlled by the old length row or the conductor fallback have at least \(e^{-2}\) in their squares, and hence cost at most a logarithm in Minkowski.

### 6.3 Reverse Kuznetsov for the small-argument far tail

For the weight-2 kernel and any small-argument dyad, take \(c\asymp q_0H\), \(y=4\pi\sqrt{nn'}/c\), and use a smooth shell \(\omega(c/(q_0H))\). Mellin-expand the shell using \(c/(q_0H)=4\pi\sqrt{nn'}\,\Omega_H/(L_eX_e y)\). Insert a fixed smooth cutoff \(\psi(y/\Omega_H)\) equal to one on the shell and on the compact ratios \(n,n'\asymp L_eX_e\). The resulting same-sign inverse test for each Mellin frequency is
\[
\phi_\tau(y)=\psi(y/\Omega_H)J_1(y)y^{-i\tau}.
\]
It is compactly supported away from zero for each dyad. The two coefficient powers \((\sqrt{nn'})^{i\tau}\) have the same sign, so use Cauchy on the two twisted polynomials on the spectral side. Their coefficient norms equal the original norm. All scaled derivatives of the test up to any fixed order are \(O(\Omega_H(1+|\tau|)^C)\). The inverse formula [BHM, (2.11)] includes equality of the two indices in this normalization, with the Maass, Eisenstein and holomorphic terms, and has no additional separate diagonal term. The regular transform is summable by (Sp.8), the Mellin shell transform decreases rapidly in \(\tau\), and the exceptional term has the extra factor \(\Omega_H^{-2\nu}\). Thus the layer is bounded by
\[
N^{\varepsilon+O(\rho)}
  (1+U_e)L_e\|a_e\|_2^2 (U_e/H)^{25/32},
\qquad 25/32=1-2\nu .
\tag{6.4}
\]
The same argument applies to any retained even \(\kappa\ge2\) by the small-argument bound in (3.1), and to the Maass kernel with an additional power of \(\Omega_H\). Use \(U_e\ge1\), \(\|a_e\|_2^2\ll J^2\) on active blocks. Relative to \(r-2E_e\) the row (6.4) adds \(W-2j-(25/32)h\). Before the \(-(25/32)h\) term this is at most \(2j+2k+x-2b-2S-G-\delta_q-R_M-V_d-3E_e+2\nu B_1'\). Both \(k,x\) slopes are positive. At \(k_0,x_0\), this is at most \(3j+3t-2a+2\nu(c_*-j)_+-7S-4G-\delta_q-R_M-V_d-3E_e\). The \(j,t\) endpoints therefore give
\[
a+\tfrac92 b-3p-\tfrac{25}{32}h.
\tag{6.5}
\]

Use (4.1) through \(H=U_eN^{h_*}\) and (6.4) beyond, with \(h_*=39/880\). At the left top vertex the permissible open interval for \(h_*\) is \((3.84/88,4/88)\). The chosen rational has near-end progression gap \(1/880\) in (H) before \(2\epsilon_*\), and far-end gap \(3/5632\) in (6.5). At the opposite top vertex the open interval is \((2/75,3/48)\). More generally on \(a=9/8-\theta,b=\theta\) with \(13/24\le\theta\le6/11\) the interval is
\[
\frac{32}{25}\left(\frac72\theta-\frac{15}{8}\right)<h_*<
\frac52-\frac92\theta .
\tag{6.6}
\]
Both ends move away from the chosen cutoff as \(\theta\) decreases. By (5.1), the same cutoff works on the entire closed polygon, with the same strict worst-case margins. This choice precedes the small analytic padding parameters. No exclusion of weight \(2\) or alteration of the outer sharp truncation is needed. The dyads can be summed with a logarithm, since the polynomial distant tail is already covered in §3.


## 7. Uniform contraction and a power-saving certificate

Write the parent as \((a_0,b_0,1)\). Let
\[
\begin{gathered}
L_{\rm clr}=9/2-4(a_0+b_0),\qquad H_{\rm clr}=3-11b_0/2,\\
R_{\rm clr}=\min\{1-a_0-2b_0/3,\ (4-5a_0-2b_0)/3\},\\
m=\min\{L_{\rm clr},H_{\rm clr},2R_{\rm clr},1/1760\}.
\end{gathered}
\tag{7.1}
\]
All four entries are positive for \(\mathcal D_{9/8}\). The bound \(3a_0+2b_0<3\) follows by checking the four closed vertices. An admissible saving in Theorem 2 is \(\sigma=m/8\).

Here are the contractions underlying that assertion. The two candidates for \(r_{\rm opt}-c_*\) in a subblock are \(p-a-2b/3\) and \((4p-5a-2b)/3\). Under (2.2) they increase respectively by \(\lambda+2\mu/3+2\delta_0/3\) and \(5\lambda/3+2\mu/3+\delta_0\). Thus \(j<t\) and \(r_{\rm opt}>0\) in retained Type II blocks when the outer padding is sufficiently small. At \(j=c_*, t=r_{\rm opt}\), \(I_1\le F_{\rm diag}=(c_*-r_{\rm opt})/2\) since \(3r_{\rm opt}\le p-2a+b\). Also \(I_0\le b-p\) and \(F_{\rm zero}\le F_{\rm diag}+(a-p)/2\). Both \(b-p\) and \(a-p\) decrease under (2.2). The separation \(P|\Delta|\ne |k|\) in the original inverse formula has a logarithmic ratio at least \(2-3b_0-O(\zeta+\chi+1/\log N)>0\), from \(t\le b/2\), \(K'\ll BDN^\chi/A\) and \(\lambda+\mu+\delta_0\le a_0+b_0-1+O(\zeta)\).

In (2.9) the endpoint slopes in \(j,t\) are nonnegative, and \(t-j>0\) at the endpoints used for the common diagonal. Its corner is
\[
D_{\rm diag}=a+\tfrac52 b-2p+(p/2-b)_++2\nu(p-a-b/2).
\]
The inequality \((p/2-b)_+\le(1/2-b_0)_++\mu+\delta_0/2\) shows that this decreases by at least \(25\lambda/32+89\mu/64+57\delta_0/64\). For the continuous row the possible additional endpoint term \((b/2-a)_+\) vanishes, since \(a\ge1-b_0-O(\zeta)>b_0/2\). The remaining corner rows are affine in \(a,b,p\). A row \(A a+B b-Cp\) with \(A,B\ge0\) and \(A+B\ge C\) decreases under contraction by \(A\lambda+B\mu+(A+B-C)\delta_0\). All affine rows used here have this property. This includes the old high guard \(4a+5b-5p\), its far-tail companion \(a+9b/2-3p\), the progression guard \(4a+17b/2-7p\), and the negative of the length guard \(4p-2a-5b\). In particular, \(11b/2-3p\) decreases by \(11\mu/2+5\delta_0/2\), and \(4(a+b)-9p/2\) decreases by \(4\lambda+4\mu+7\delta_0/2\).

The following table records exact corner bounds on the closed polygon. The columns are the left lower, left upper, right upper and right lower vertices, in the order of Theorem 3. Values are \(4E\) except for the last row. For the piecewise-affine diagonal, convexity bounds its maximum by the largest vertex value.

| Row | \((5/11,6/11)\) | \((51/88,6/11)\) | \((7/12,13/24)\) | \((2/3,1/3)\) |
|---|---:|---:|---:|---:|
| Low length \(4(a+b)-9/2\) | \(-1/2\) | \(0\) | \(0\) | \(-1/2\) |
| Signed high \(11b/2-3\) | \(0\) | \(0\) | \(-1/48\) | \(-7/6\) |
| Low gcd (3.5) | \(-123/352\) | \(-203/2816\) | \(-41/512\) | \(-51/64\) |
| High gcd (2.9) | \(-107/352\) | \(-75/2816\) | \(-59/1536\) | \(-185/192\) |
| Common spectral diagonal | \(-43/352\) | \(-69/2816\) | \(-47/1536\) | \(-19/64\) |
| Continuous spectrum | \(-2/11\) | \(-5/88\) | \(-1/16\) | \(-1/2\) |
| Large \(e\), high first density | \(-3/22\) | \(-1/88\) | \(-1/48\) | \(-2/3\) |
| Large \(e\), low first density | \(-2/11\) | \(-5/88\) | \(-1/16\) | \(-1/2\) |
| Incomplete progression ratio at \(h=0\), before tolerance | \(-6/11\) | \(-4/88\) | \(-1/16\) | \(-3/2\) |
| Inverse tail before subtracting \(25h/32\) | \(-1/11\) | \(3/88\) | \(1/48\) | \(-5/6\) |
| \(E\) for the outer diagonal, bounded by \(-R_{\rm clr}/2\) | \(-1/11\) | \(-1/528\) | \(0\) | \(0\) |

Fix \(h_*=39/880\) first. For (7.1), use \(\epsilon_*=m/2\). The guard (C) then has positive clearance at least \(L_{\rm clr}-\epsilon_*/2\). The incomplete-progression ratio at the switch is negative because \(2\epsilon_*\le1/1760\), giving at least \(1/1760\) separation from its primary bound. The inverse tail has \(4E\le-3/5632\), the large nonunit length row has \(4E\le-1/88\), and the inactive, large-\(\Omega_H\) discarded and far-conductor rows have \(4E\le-\epsilon_*\) by construction. The fixed margins listed in the table, the elementary bounds and the two main-row clearances yield \(E\le-m/8\) in the ideal exponents.

Along (1.1), use \(\epsilon_*=4\eta\) instead. The low clearance is \(8\eta\) and the high clearance is at least \(11\eta/2\). Both elementary candidate clearances are at least \(7\eta/3\) on the stated range. The second is \(\theta-13/24+7\eta/3\), and the first is \(1-(9/8-\theta-\eta)-2(\theta-\eta)/3\). The progression ratio still has margin \(1/880-8\eta>0\) at the uniform cutoff, and the fixed inverse gap \(3/5632\) exceeds \(4\eta\). Thus every row has \(E\le-\eta\). This is a uniform explicit saving across the contracted top edge. It concerns \(0<\eta\le10^{-5}\).

For actual integer blocks replace equalities of scales by \(O(1/\log N)\), and allow \(j\le c_*+\zeta+O(1/\log N)\), \(k\le k_0+\chi+O(1/\log N)\). Every row and guard just used is a fixed finite combination of affine maps, positive parts and minima, hence has uniformly bounded slopes. The active-block argument extends with an \(O(\rho+\zeta+\chi+1/\log N)\) perturbation of the displayed inequalities. If an exact coordinate upper endpoint is slightly negative in a nonempty block, it is within the same padding of zero. Treat the perturbed rows by the same endpoint bounds with this explicit tolerance, including the slightly negative \(c_*\) allowed by the outer frequency restriction. Select \(h_*\) first, then the parent margin and \(\epsilon_*\), then \(\rho\), and finally \(\zeta,\chi\) with \(\zeta+\chi\le\rho/2\). Take these last three as small as required by the desired final \(N^\varepsilon\) and the guard clearances. The truncation derivative orders are selected after these choices. This order gives a strict saving on every retained subblock of (2.2). It also makes the derived \(N^{O(\rho)+O(\zeta+\chi)}\) factors part of the final \(N^\varepsilon\).

## 8. Completing the asymptotic

### 8.1 Nonzero outer frequencies

Multiply the saved estimate for (2.3) by \(P_*/(AB)\) from (2.1). Sum the logarithmically many dyadic blocks, restore the divisor logarithms, and sum over \(d_0\mid N\) using \(\tau(N)\ll_\varepsilon N^\varepsilon\) and \(P_*\le N\). This proves Theorem 2 on the new component with the constants stated there. The same operation on the old two components uses the subblock bounds of [P6]. Reflection interchanges the cutoffs and replaces the test by \(f_0(1-x)\), preserving its integral.

### 8.2 The uniform zero frequency and RH

The zero term is \(N\widehat f_0(0)\mathcal C(Y,Z;N)\), where, up to exchanging \(v,w\),
\[
\mathcal C(Y,Z;N)=
\sum_{\substack{v\le Y,w\le Z\\(v,w)\mid N}}
  \frac{\mu(v)\mu(w)(v,w)}{vw}\log v\log w .
\]
In the Dirichlet series without the logarithms, set \(X_l=l^{-1-s},Y_l=l^{-1-t}\). Its local factor is \(1-X_l-Y_l+l1_{l\mid N}X_lY_l\). Extract \(\zeta(1+s)^{-1}\zeta(1+t)^{-1}\). The remaining product has local factors
\[
1+\frac{(l1_{l\mid N}-1)X_lY_l}{(1-X_l)(1-Y_l)}.
\]
If its coefficients are \(g_N(d,e)\), then
\[
\mathcal C(Y,Z;N)=\sum_{d,e}g_N(d,e)L_Y(d)L_Z(e),
\qquad L_X(d)=\sum_{n\le X/d}\mu(n)\log(dn)/n .
\]
The weighted absolute mass \(\sum|g_N(d,e)|(de)^{1/2-\omega}\ll_{\omega,\varepsilon}N^\varepsilon\) for \(0<\omega<1/2\). At each prime the increment equals \(|l1_{l\mid N}-1|l^{-1-2\omega}/(1-l^{-1/2-\omega})^2\). The increments away from \(N\) are summable, and for a prime dividing \(N\) the factor can be bounded by \(l^\varepsilon\) outside a fixed finite set. The unweighted sum is \(O(1+\log N)\), using the Euler product \(\ll \prod_{l\mid N}(1-1/l)^{-1}\). These estimates are uniform in the multiplicities of primes dividing \(N\).

Vinogradov–Korobov gives \(M(T)=\sum_{n\le T}\mu(n)\ll T e^{-c\Psi(T)}\). Partial summation and \(s\downarrow1\) in \(1/\zeta(s)\) and its negative derivative give \(\sum\mu(n)/n=0\), \(\sum\mu(n)\log n/n=-1\) with tails \(O(e^{-c'\Psi(T)})\). Thus \(L_X(d)+1\ll(1+\log d)e^{-c'\Psi(X/d)}\) for \(d\le \sqrt X\). Use
\(L_Y(d)L_Z(e)-1=(L_Y(d)+1)L_Z(e)-(L_Z(e)+1)\).
The heads use the preceding tail estimate and unweighted mass. The complements use the weighted mass with \(\omega=1/4\) and the trivial bound \(L_X(d)\ll(1+\log X)^2\). The resulting error is \(O(e^{-c_0\Psi(N)})\) for every fixed pair of positive cutoff exponents. At \(s=t=0\) the remaining Euler product is exactly \(\mathfrak S(N)\). Hence the nonzero power savings prove Theorem 1. At \(N=1\) both terms vanish.

Under RH for \(\zeta\), \(M(T)\ll_\omega T^{1/2+\omega/2}\) gives the partial summation tails \(O_\omega(T^{-1/2+\omega})\). Consequently
\[
|L_X(d)+1|\ll_\omega(1+\log d)X^{-1/2+\omega}d^{1/2-\omega},
\]
also for \(d>X\). Plugging this directly into the preceding two-term decomposition with weighted mass at parameter \(\omega/2\) gives zero-mode error \(O_{f_0,a,b,\varepsilon}(N^{1-\min(a,b)/2+\varepsilon})\) after the factor \(N\). This proves the RH assertions.

## 9. Analytic references and normalization checkpoints

- **[P6]** K. Lin, *The spectral four-ninths threshold for unconditional sharp-cutoff Goldbach correlations*, repository source `paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex`. The interfaces used here are (Sp.2)–(Sp.3), (Sp.8), the forward formulas (3)–(5), the Hecke normalization (6)–(8), the double Poisson convention (9)–(10) and the old ledger (16)–(20).
- **[BHM]** V. Blomer, G. Harcos and P. Michel, *Bounds for modular \(L\)-functions in the level aspect*, Ann. Sci. Éc. Norm. Supér. 40 (2007), §§2.1 and 3, especially the same-sign inverse formula (2.11). [Article](https://doi.org/10.1016/j.ansens.2007.05.003)
- **[DI]** J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, Invent. Math. 70 (1982), Theorem 2. [Article](https://doi.org/10.1007/BF01390728)
- **[Pascadi]** A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of \(n^2+1\)*, in particular Lemmas G and H of arXiv v3 and the exceptional fixed-index bound (3.28). [Article](https://doi.org/10.1017/fmp.2026.10025)
- **[KY, BM]** E. M. Kıral and M. P. Young, *The fifth moment of modular \(L\)-functions*, §3.5. V. Blomer and D. Milićević, *The second moment of twisted modular \(L\)-functions*, §5, Lemma 2 and (5.6). [KY](https://doi.org/10.4171/JEMS/1011) · [BM](https://doi.org/10.1007/s00039-015-0318-7)
- **[Kuznetsov and Petersson]** H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Theorems 9.3 and 9.6. P. Humphries, *Density theorems for exceptional eigenvalues for congruence subgroups*, Theorem 2.3. [Iwaniec](https://doi.org/10.1090/gsm/053) · [Humphries](https://doi.org/10.2140/ant.2018.12.1581)
- **[Exceptional parameter and completion]** H. Kim with an appendix by H. Kim and P. Sarnak, bound \(\nu=7/64\). T. Estermann, *On Kloosterman's sum*. [Kim–Sarnak](https://doi.org/10.1090/S0894-0347-02-00410-1) · [Estermann](https://doi.org/10.1112/S0025579300002187)
- **[Zero mode]** E. S. Lee and N. Leong, *New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*, v5, Theorem 1.1 (12). For the RH Mertens bound see Titchmarsh, *The Theory of the Riemann Zeta-Function*, Theorem 14.25(C). [Lee–Leong](https://arxiv.org/abs/2208.06141v5)


## Appendix A. Lean 4.36.0 declaration blueprint

Target module for a later implementation is `lean/FareyGoldbach/SpectralNineEighths.lean`. This appendix specifies the certificate and its interfaces. The analytic trace identities, the complex finite Fourier and Gauss identities, the analytic norm estimates and the asymptotic are proved or sourced in the text. The proposed certificate verifies the finite algebra, polyhedral geometry and exponent inequalities over their stated domains.

### A.1 Data and normalization

Use Mathlib for real linear arithmetic, intervals, finite sets, and order bounds. Reuse the Paper 6 exponent conventions, and use its definitions only when the resulting declaration matches (2.7) as a real expression. Use `def pp (x : ℝ) := max x 0` and rational literals for \(\nu=7/64\), \(s_0=25/32\), \(h_*=39/880\). Use the independent ten variables \((j,t,S,G,Q_0,U,V_d,R_M,x,k)\) plus a fixed parent or subblock triple \((a,b,p)\). Define \(Q,x_0,k_0,R_f,m_2,D_1,B_1',\mathcal B,\mathcal F\) from (2.7). The predicate `ExactBlock` packages nonnegativity of the ten block coordinates, \(a,b,p>0\), \(a>b/2\), \(0<r_{\rm opt}\le t\le b/2\), \(0\le j\le c_*\), \(j<t\), \(S+G\le t\), \(Q_0+U,Q_0+V_d\le Q\), \(0\le x\le x_0\) and \(0\le k\le k_0\). The predicate `PaddedBlock` records a single nonnegative real pad bounding the endpoint deviations. The branch-specific guards are stated separately:

- **High density.** `High B` is \(Q_0>(p-S)/2\), and `Low B` is \(Q_0\le(p-S)/2\). For the retained parent and subblock domains, prove \((p-S)/2-x_0\ge9/88\) in the exact ledger. Then `high_above_two_X1` takes \(\log_N 2<9/88\) and concludes \(Q_0>x-U-R_M+\log_N 2\), which is \(q_0>2X_1\). The padded form uses the same clearance after deducting the scale pad.
- **Active fibres and large nonunits.** Use \(r=\texttt{highLength}\,B\), \(r\ge-\mathrm{tol}\), \(4a+5b-5p\le4/88\), and \(p-b\ge5/11\). Equation (B) gives \(c_*\ge5/44-\mathrm{tol}/4\) and \(\Delta_j\le(4/88+\mathrm{tol})/(5-2\nu)\). These imply (5.2), \(j>5/88\), for the tolerances fixed in §7. For \(z=\log_N e\ge0\) and \(\ell_d=\log_N d_i\ge5/88\), the large-nonunit row is \(r-2z-\min(\ell_d,j)\le-1/88-2z\).
- **Retained layers and physical length.** Put \(\Gamma=\texttt{depthRatio}\,B=x-k+V_d-U-R_M\), \(h=\log_N(H/U_e)\), and \(\log_N\Omega_H=-h\). Define `RetainedOmega B h padOmega` by \(-h\le\max(0,r)+\mathrm{padOmega}\), with \(\mathrm{padOmega}\ge0\) covering the tolerance and scale losses in §5.1. For the small nonunit branch, `SmallNonunits ld1 ld2` means \(0\le\ell_{d_i}<5/88\) for both \(i\). Equation (5.3) and \(\Delta_x\le(4/88+\mathrm{tol})/(1-2\nu)\) give \(\Gamma-r\ge (10-28/25)/88-(7/25)\mathrm{tol}\). Together with \(r\ge-\mathrm{tol}\) and `RetainedOmega` this gives \(\Gamma+h\ge (10-28/25)/88-(32/25)\mathrm{tol}-\mathrm{padOmega}>5/88\) for the chosen pads. Define `PhysicalLength B h ld1 ld2` by \(\Gamma+h>\ell_{d_i}\) for both \(i\). This is the strict exponent guard for \(c\gg L_e^2d_i\), since \(\log_N(c/L_e^2)=\Gamma+h\) at exact scale. The actual packet also has \(f\mid c/[d_1,d_2]\), which gives \(f\le c/d_i\) in the physical fourth moment.
- **Hecke and tail guards.** The small-\(e\) branches use \(0\le z\) and \(4z\le\log_N U_1\), so \(\log_N U_e=\log_N U_1-2z\ge0\). The signed progression branch has \(h\le h_*\), and the inverse branch has \(h\ge h_*>0\). In the inverse branch the integer lifting guard \(2j\le t-S-G\) ensures bounded fibre multiplicity for (6.4).

The following snippets specify identifiers and signatures. Names such as `highLength` and `signedPrimary` stand for the explicit expressions in (B) and (6.3).

```lean
namespace SpectralNineEighths

def pp (x : ℝ) : ℝ := max x 0

def directedNew (a b : ℝ) : Prop :=
  1 < a + b ∧ a + b < 9 / 8 ∧ b < 6 / 11 ∧ 5*a + 2*b < 4

structure Block where
  a : ℝ
  b : ℝ
  p : ℝ
  j : ℝ
  t : ℝ
  S : ℝ
  G : ℝ
  Q0 : ℝ
  U : ℝ
  Vd : ℝ
  RM : ℝ
  x : ℝ
  k : ℝ

-- Signature targets, with proofs and derived definitions supplied by the module.
-- high_deficit_identity (B : Block) (hb : ExactBlock B) (hi : High B) :
--   highLength B = highCorner B - highDeficit B
-- active_integer_lift (B : Block) (hb : ExactBlock B) (hi : High B) :
--   9*B.p/2 - 4*(B.a+B.b) + highLength B/2 ≤ B.t-B.S-B.G-2*B.j
-- active_fibre_length (B : Block) (hb : ExactBlock B) (hi : High B) :
--   4*B.p-2*B.a-5*B.b-2*nu*lossX B ≤ depthRatio B-highLength B
-- large_e_high (B : Block) (hb : ExactBlock B) (hi : High B) (hu : 0 ≤ logU1 B) :
--   oldTail B ≤ B.a + 7*B.b/2 - 5*B.p/2
-- large_e_low (B : Block) (hb : ExactBlock B) (lo : Low B) (hu : 0 ≤ logU1 B) :
--   oldTail B ≤ B.a + 5*B.b/2 - 2*B.p
-- low_length (B : Block) (hb : ExactBlock B) (lo : Low B) :
--   lowLength B ≤ 4*(B.a+B.b) - 9*B.p/2
-- low_gcd (B : Block) (hb : ExactBlock B) (lo : Low B) :
--   lowGcd B ≤ 4*B.j-2*B.a+B.p/2+2*nu*pp (cStar B+B.t)
-- signed_primary (B : Block) (hb : ExactBlock B) (hi : High B) (z : ℝ) (hz : 0 ≤ z) :
--   rawSignedPrimary B z ≤ 11*B.b/2 - 3*B.p - 4*z
-- signed_progression (B : Block) (hb : ExactBlock B) (hi : High B)
--   (z h lf tol padOmega ld1 ld2 : ℝ)
--   (hz : 0 ≤ z) (he : 4*z ≤ logU1 B) (hh : h ≤ hStar)
--   (htol : 0 ≤ tol) (hactive : -tol ≤ highLength B)
--   (hpad : 0 ≤ padOmega) (homega : RetainedOmega B h padOmega)
--   (hsmall : SmallNonunits ld1 ld2) (hphysical : PhysicalLength B h ld1 ld2)
--   (hlift : 2*B.j ≤ B.t-B.S-B.G)
--   (hlf : 0 ≤ lf) (hcut : lf ≤ conductorCut B z tol) :
--   logProgressionRatio B z h lf ≤ 4*B.a+17*B.b/2-7*B.p
--     -12*B.S-7*B.G-B.U-B.Vd-3*B.RM-2*z+h+2*tol
-- inverse_tail (B : Block) (hb : ExactBlock B) (hi : High B)
--   (z h tol : ℝ) (hz : 0 ≤ z) (he : 4*z ≤ logU1 B)
--   (hh : hStar ≤ h) (htol : 0 ≤ tol) (hactive : -tol ≤ highLength B)
--   (hlift : 2*B.j ≤ B.t-B.S-B.G) :
--   inverseTailRow B z h ≤ B.a+9*B.b/2-3*B.p-(25/32)*h
-- far_conductor_fallback (B : Block) (hb : ExactBlock B) (hi : High B)
--   (z h lf tol padOmega ld1 ld2 : ℝ)
--   (hz : 0 ≤ z) (he : 4*z ≤ logU1 B) (hh : h ≤ hStar)
--   (htol : 0 ≤ tol) (hactive : -tol ≤ highLength B)
--   (hpad : 0 ≤ padOmega) (homega : RetainedOmega B h padOmega)
--   (hsmall : SmallNonunits ld1 ld2) (hphysical : PhysicalLength B h ld1 ld2)
--   (hlift : 2*B.j ≤ B.t-B.S-B.G)
--   (hlf : 0 ≤ lf) (hfar : conductorCut B z tol < lf) :
--   conductorFallbackRow B z lf < -tol-2*z
-- fallback_forces_cutoff (B : Block) (z lf tol : ℝ)
--   (hrow : -tol-2*z ≤ conductorFallbackRow B z lf) :
--   lf ≤ conductorCut B z tol

end SpectralNineEighths
```

Here \(lf=\log_N F\), \(W=k-V_d-z\), \(\delta_q=Q-Q_0\), and `conductorCut B z tol` is \(2(r+W-2j+\delta_q/2+\mathrm{tol})\). After establishing the physical fourth-moment bound under the small-nonunit and physical-length guards, `conductorFallbackRow B z lf` is \(r-2z+W-2j+\delta_q/2-lf/2\). If \(lf>\texttt{conductorCut}\,B\,z\,\mathrm{tol}\), the fallback row is strictly below \(-\mathrm{tol}-2z\). Equivalently a row at or above that target forces \(lf\le\texttt{conductorCut}\,B\,z\,\mathrm{tol}\), precisely (F). The raw progression ratio is \(lf+G+\log_N H+(t-S-G)-2W\), with \(\log_N H=h+\log_N U_1-2z\). For the signed primary and inverse rows use the exact definitions of §§5–6, including the baseline \(-2z\) before the signed correction. Add declarations `diagonal_bound`, `continuous_bound`, `high_gcd_bound` and their parent-corner versions. Proofs should split only at signs of the positive-part arguments and at the two \(m_2\) planes, then use `linarith` or `nlinarith`. Prove the endpoint choices separately and reuse them so that the definitions audit the route from raw rows.

For contraction, define `shrink (a₀ b₀ λ μ δ₀)` by (2.2). Prove the two Type I clearance increments, `affine_row_contracts`, `common_diagonal_contracts`, and the nonzero sign and index-ratio guards. Add `row_padding_lipschitz` for every row generator using the Lipschitz bound for the maximum of two affine functions or a direct positive-part case split. Combine these into `retained_block_saving`, with explicit tolerance hypotheses in terms of (7.1). In the certificate \(4E\) is represented by a real row bounding the analytic sum.

### A.2 Prime-local exponent certificate

Use natural numbers for \(a,s,v_i,D_i,c_p\) and cast to rationals or reals before dividing by two. Signed \(\xi=c_p-a\) is a real or integer difference. Required statements are:

1. `local_degree_identity` verifies the exponent relation \(r-(d-a)_+-\min(a,d)=r-d\) when \(r=(s+d-a)_+\), and the degree exponent \(r-(d-a)_+\) is nonnegative. Attach a combinatorial statement `weighted_edges_cauchy` over finite bipartite graphs with populations \(n_1(v),n_2(w)\ge0\). In the residue-class application the populations count nonzero integers \(0<|h|\le CJ\) in the prescribed signed support and eligibility classes. A class with no such integer has population zero. The eligible multiple count contains no \(+1\), and is zero when the required divisor exceeds \(CJ\). No positive-population hypothesis is imposed on every vertex. If restricting the graph to positive-population vertices, explicitly discard the other vertices and their zero-weight edges. A later implementation can certify the class congruences by direct counting in `ZMod`. The pure exponent certificate only needs the proved degree formula.
2. `local_collision_exponent` records that the complete power from (A), the square root of the collision factor and \(1/\sqrt f\), relative to \(1/\sqrt{\alpha\beta}\), is bounded by \((s-a)/2\) for \(s\ge a\) and by \(a-s\) otherwise. State the sharper latter expression with \(\min(a-s,D_i)\) for use below.
3. `local_primary_E` takes \(v_i\le c_p-s,\ D_i\ge v_i,\ s\le c_p\) and proves the bound \(\mathrm{pp}(\xi)/2+\mathrm{pp}(-\xi)\) for the exponent in (E), separating \(s\ge a\), \(s<a\le c_p\) and \(s\le c_p<a\). The branch \(s\ge a,\ \xi<0\) is empty because \(s\le c_p\) gives \(\xi=c_p-a\ge s-a\ge0\). `local_progression_loss` proves the same bound plus \(c_p-s\) when \(d_1d_2/F^2\) is omitted.
4. `local_low_gcd_exponent` proves the two powers in the split of \(\sum_i\varphi(l^i)l^{-2\min(a,b+i)}\). The arithmetic Euler-product domination in (4.4) is a separate analytic input to summing exponents.

For consistency, certify (D) at the rational normalization level, with the two totient ratios explicitly external. The exact finite character identities and Poisson transforms can be formalized separately with a larger scope.

### A.3 Tail window, vertices and supremum

Prove `edge_glue_interval` by linear arithmetic for every \(13/24\le\theta\le6/11\), verifying strictly both inequalities in (6.6) at \(h_*\). Record the endpoint values as four rational identities. Prove `polygon_glue_margins` on the closed four-vertex polygon, with \(a+9b/2-3-(25/32)h_*\le-3/5632\) and \(4a+17b/2-7+h_*\le-1/880\). Add the tolerances and the other fixed gaps from §7, then prove `equal_inward_strip_saving` for \(\eta\) in (1.1).

Define `newVertices : Fin 4 → ℝ × ℝ` and `totalDirectedVertices : Fin 6 → ℝ × ℝ` from Theorem 3 with exact rational coordinates. For the new component prove the closure equals the intersection of the four corresponding closed half-planes. To show density of the open set inside that intersection, contract along the segment to a specific strict interior point, for example \((11/20,53/100)\). Then identify the four maximal boundary segments with the cyclic consecutive vertices. For the directed total region use the piecewise maximum of the old and new envelopes. Identify the graph segments and lower segment explicitly, with the duplicated endpoint convention handled by closure.

The planned `sum_sup_new` asserts
```lean
IsLUB { r : ℝ | ∃ a b : ℝ, directedNew a b ∧ r = a + b } (9 / 8)
```
and `sum_sup_total` replaces the membership predicate by the directed and swapped union. Give the upper bound by the half-plane and the old envelope. Give the lower approximation by the explicit inward contraction at fixed \(\theta\) in (1.1), or by a sequence \(\eta\downarrow0\). Also certify `strict_improvement : (46 / 41 : ℝ) < 9 / 8`, the directed difference formula (1.2), the symmetric difference as a union of that set and its reflection, and invariance of the sum image under swapping. The six-vertex statement applies to the directed union before reflection, as in Theorem 3. The symmetric boundary follows from the ordered containment argument.

Once implemented, use the pinned Lean 4.36.0 and Mathlib environment and audit the transitive dependencies of the public declarations with `#print axioms`. The intended checker permits only `propext`, `Classical.choice` and `Quot.sound` as applicable. This appendix is a blueprint for the finite verification.

