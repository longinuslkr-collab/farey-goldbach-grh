# Paper 15. Supercontraction for the Split Seesaw Modulo \(p^2\)

**Proof draft for independent review**

## Abstract

On the odd short unit slots for \(N=2p\), the split four-dimensional Weil Fourier operator has compression norm \(O_\varepsilon(p^{-9/8+\varepsilon})\). The proof represents the nonzero digit block by a Fourier submatrix on modular square roots of a balanced interval and bounds its fourth trace by a short-box lattice argument. With unchanged von Mangoldt weights the Weyl period is \(O_\varepsilon(p^{-1/8+\varepsilon})\), and arbitrary-input recovery through the doubly short operator costs at least \(p^{9/8-\varepsilon}\) at fixed error. A separate calculation shows that signed combinations of Bruhat big-cell elements recover the short identity with coefficient mass of order \(p^2\). The recovery acts through the zero digit block, and the high blocks alone have a uniform approximation obstruction. Partial Fourier transform sends the primitive orthogonal coefficient of the adelic theta kernel to a full-rank \(\mathrm{SL}_2\) Poincaré series. Its Whittaker coefficient has an exact cuspidal and Eisenstein expansion and a Kuznetsov-type unfolding. The complete scalar agrees with the circle-method and signed Dirichlet character detectors. Under the hypotheses of the Paper 10 transfer, its normalized ratios threshold is \(2\eta\). A power-saving estimate for the centered period difference remains open. Exact finite-ring checks and numerical diagnostics cover the 93 primes from \(5\) through \(499\).

## 1. Setup and main results

This paper uses the split Weil model and the two adelic detectors of [Paper 14][P14]. The extra contraction comes from the geometry of the short support at both ends of the Fourier operator. The Bruhat results quantify the coefficient mass of a different recovery problem. The spectral results identify the arithmetic scalar and separate the unconditional expansion from the analytic hypothesis used in [Paper 10][P10].

Fix an odd prime \(p\). Put \(N=2p\), \(m=p^2\), \(R=\mathbb Z/m\mathbb Z\), and \(\phi=p(p-1)\). Write \(e_d(t)=\exp(2\pi i t/d)\) and \(e(t)=\exp(2\pi i t)\). All finite Hilbert spaces have counting measure. The inner product is conjugate linear in the first argument. On the rational space \(V=\mathbb Q^2\oplus\mathbb Q^2\) and its reduction \(V_R=R^2\oplus R^2\), put

\[
Q(x,y)=x\cdot y,\qquad B((x,y),(x',y'))=x\cdot y'+x'\cdot y.
\]

For \(M\in R^\times\), let \(c_M=\phi^{-1}\mathbf1_{x_1y_1=M,\ x_2y_2=N-M}\). Each slot has \(\phi^2\) points, because both norms are units. The map \(C:\mathcal H=\ell^2(R^\times)\to\ell^2(V_R)\) given by \(C\delta_M=c_M\) is an isometry. Write \(n(u)=\left(\begin{smallmatrix}1&u\\0&1\end{smallmatrix}\right)\) and \(\bar n(u)=\left(\begin{smallmatrix}1&0\\u&1\end{smallmatrix}\right)\). In the split normalization, \(\rho(n(u))f(z)=e_m(uQ(z))f(z)\), \(\rho(\operatorname{diag}(t,t^{-1}))f(z)=f(tz)\), and for \(w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\),

\[
\rho(w)=\mathcal F,\qquad
\mathcal F f(z)=p^{-4}\sum_{z'\in V_R}e_m(-B(z,z'))f(z'),\qquad
T=C^*\mathcal F C.
\]

Write \(A_g=C^*\rho(g)C\). Put \(I=\{1\le M<2p:M\text{ odd},\ p\nmid M\}\), \(\mathcal H_o=\ell^2(I)\), and \(P=P_I\). We identify \(\mathcal H_o\) with its zero extension in \(\mathcal H\). The map \(I\to\mathbb F_p^\times\) is bijective. Let \(\Pi_0\) be the projection onto functions constant on each fiber modulo \(p\) and put \(\Pi_{\rm hi}=1-\Pi_0\). Thus \(P\Pi_0P=p^{-1}I_{\mathcal H_o}\). We regard \(T_o=PTP\) as an operator on \(\mathcal H_o\).

For the arithmetic specialization use \(a_M=\Lambda(M)\), \(v_M=\Lambda(N-M)\) on \(I\), with zero extension. Define

\[
\begin{gathered}
G(N)=\sum_{\substack{m_1,m_2\ge1\\ m_1+m_2=N}}\Lambda(m_1)\Lambda(m_2),
\qquad
W_p=\langle v,T_o a\rangle,\qquad
\mathcal R_p=G(N)-N\mathfrak S(N),\\
C_2=\prod_{\ell>2\ {\rm prime}}\left(1-\frac1{(\ell-1)^2}\right),
\qquad \mathfrak S(2p)=2\frac{p-1}{p-2}C_2,\\
E_p=(\log p)^2+2(\log 2)^2\mathbf1_{\{p-1\text{ is a positive power of }2\}},\qquad
\Delta_p=\langle v,(I_{\mathcal H_o}-T_o)a\rangle+E_p-N\mathfrak S(N).
\end{gathered}
\tag{1.1}
\]

The only positive pair with a \(p\)-divisible entry is \((p,p)\). In a nonzero even pair both entries are powers of \(2\), and the \(2\)-adic valuation of \(N\) forces the smaller entry to be \(2\). These cases give \(G(N)=\langle v,a\rangle+E_p\) and \(\mathcal R_p=\Delta_p+W_p\).

**Theorem 1 (Double short contraction).** For every \(\varepsilon>0\),

\[
\|T_o\|\ll_\varepsilon p^{-9/8+\varepsilon},
\qquad
|W_p|\ll_\varepsilon p^{-1/8+\varepsilon}.
\tag{1.2}
\]

In particular \(W_p\to0\). Suppose an identity on \(\mathcal H_o\) has the form \(I_{\mathcal H_o}-D=B_pL_1^*T_oL_2+\mathcal E\), where \(B_p\) is scalar, \(D,L_1,L_2,\mathcal E\) are operators on \(\mathcal H_o\), \(\operatorname{rank}D<\dim\mathcal H_o\), and \(\|\mathcal E\|\le\epsilon_0<1\). Then

\[
|B_p|\|L_1\|\|L_2\|\gg_\varepsilon (1-\epsilon_0)p^{9/8-\varepsilon}.
\tag{1.3}
\]

The ambient high block on \(\Pi_{\rm hi}\mathcal H\) has the exact inverse norm \(p\) from [Paper 14][P14]. The bound (1.3) concerns recovery through the fixed double short compression.

**Theorem 2 (Big-cell synthesis and a high digit obstruction).** Let \(\mathcal B=\{g\in\mathrm{SL}_2(R):g_{21}\in R^\times\}\). Every entry, and in particular every diagonal entry, of \(A_g\) for \(g\in\mathcal B\) has absolute value at most \(4p^{-2}\). For \(K=\sum_{g\in\mathcal B}c_g A_g\) and \(0\le\epsilon_0<1\),

\[
\|I_{\mathcal H_o}-PKP\|\le\epsilon_0
\quad\Longrightarrow\quad
\sum_{g\in\mathcal B}|c_g|\ge (1-\epsilon_0)p^2/4.
\tag{1.4}
\]

Put \(\nu=N/p\bmod p=2\bmod p\). Choose \(r_0\) outside \(\{-\nu(z+z^{-1}):z\in\mathbb F_p^\times\}\). For \(g_k=\operatorname{diag}(k,k^{-1})w\) and \(c_k=\cos(2\pi(2\nu)k/p)-\cos(2\pi r_0 k/p)\), one has

\[
\sum_{k\in R^\times}c_k A_{g_k}=p\Pi_0,\qquad
\sum_{k\in R^\times}|c_k|\le 2p(p-1),\qquad
C^*\rho(\bar n(ps))C=\Pi_0\quad(s\in\mathbb F_p^\times).
\tag{1.5}
\]

Equations (1.4)–(1.5) establish the sharp \(p^2\) order of coefficient mass for each fixed \(\epsilon_0<1\). Exact synthesis of \(p\Pi_0\) on \(\mathcal H\) has the universal lower bound \(\sum_{g\in\mathcal B}|c_g|\ge p^2/2\).

For every \(p\ge11\) and every \(K\) as above,

\[
\|P\Pi_{\rm hi}P-P\Pi_{\rm hi}K\Pi_{\rm hi}P\|\ge \frac{1-1/p}{2}.
\tag{1.6}
\]

The corresponding distance from identity on the full ambient high block is at least \(1\).

**Theorem 3 (Full-rank Poincaré spectrum and exact arithmetic detector).** With the adelic data of §4, set \(\Phi_b^\Delta=h_{b,v}\otimes i_p C(I_{\mathcal H_o}-T_o)a\otimes_{\ell\ne p,\infty}\mathbf1_{\mathbb Z_\ell^4}\) for each primitive residue \(b\bmod p^2\), using an integer lift. The positive-sign partial Fourier transform in \(y\) identifies its orthogonal root coefficient with the full-rank Poincaré series of \(f_b(g)=\widetilde{\Phi_b^\Delta}(\operatorname{diag}(1,-b)g)\) on \(\mathrm{SL}_2\). This series is smooth and rapidly decreasing at the cusps at fixed \(p,b\). Put \(\mathcal A_b(F)=\int_{\mathrm{SL}_2(\mathbb A)} f_b(g)\overline{F(g)}\,dg\) and let \(\mathcal W_N(F;g)\) be the \(N\)-Whittaker coefficient with the character in §4. Then

\[
\begin{aligned}
\Delta_p={}&p^2\sum_{b\bmod p^2}^{*}\lim_{L\to\infty}
\Bigg[
\sum_{\varphi\in\mathcal C(K_f)}
 \vartheta(d_\varphi/L)\mathcal A_b(\varphi)\mathcal W_N(\varphi;1)\\
&\hspace{3em}+\int_{\rm Eis}\sum_{k\in\mathbb Z}
\sum_{\iota=1}^{m(\lambda,k)}
 \vartheta(d_{E_{\lambda,k,\iota}}/L)
 \mathcal A_b(E_{\lambda,k,\iota})\mathcal W_N(E_{\lambda,k,\iota};1)\,d\mu(\lambda)
\Bigg]\\
&+E_p-N\mathfrak S(N).
\end{aligned}
\tag{1.7}
\]

Fix the finite level \(K_f=K_p(p^2)\prod_{\ell\ne p}\mathrm{SL}_2(\mathbb Z_\ell)\) throughout this limit. The cuspidal orthonormal basis \(\mathcal C(K_f)\) is chosen in joint Casimir and \(K_\infty=\mathrm{SO}(2)\) types. The Eisenstein vectors \(E_{\lambda,k,\iota}\) run over the \(K_\infty\)-type \(k\) in each Plancherel fiber, with \(\iota\) enumerating its full multiplicity at level \(K_f\). Here \(d\mu\) is the Eisenstein Plancherel measure and \(d_F\) is the eigenvalue of the positive elliptic operator \(\mathscr D\) formed from the Casimir and the \(K_\infty\) generator in §4.2. The fixed smooth compactly supported function \(\vartheta\) equals one near zero. Section 4 proves convergence with this cutoff and gives the Kuznetsov-type expansion with vanishing small cell. The untransformed period has the unconditional finite detector

\[
\langle v,a\rangle=\int_0^1 A(\alpha)^2e(-N\alpha)\,d\alpha
=\frac1{p-1}\sum_{\chi\bmod p}\chi(-1)|Q_\chi|^2,
\qquad
A(\alpha)=\sum_{M\in I}\Lambda(M)e(M\alpha),\quad
Q_\chi=\sum_{M\in I}\Lambda(M)\chi(M).
\tag{1.8}
\]

This detector also gives the exact pre-shift Mellin identity of Paper 10 for \(N=2p\) with \(E_p\) as the exceptional contribution. The post-shift threshold comparison is Theorem 4.

**Theorem 4 (Conditional scalar transfer and its threshold).** Fix \(0<\eta<1/16\) and assume Dirichlet GRH as in [Paper 10][P10]. Let \(\mathscr E_\eta(p)\) be its integrated parity-resolved ratios remainder, defined in §4. Then

\[
\Delta_p=\frac{p-2}{p-1}(2p)^{1+2\eta}\mathscr E_\eta(p)-W_p
+O_{\eta,\varepsilon}(p^{1/2+\eta+\varepsilon}).
\tag{1.9}
\]

For bounds valid for every \(\varepsilon>0\), the assertion \(\mathscr E_\eta(p)\ll p^{-2\eta-\delta+\varepsilon}\) is equivalent to \(\Delta_p\ll p^{1-\delta+\varepsilon}\) for \(0<\delta\le 1/2-\eta\). More generally, either a stronger hypothesis or a stronger conclusion can be transferred up to the cap \(\delta=1/2-\eta\). The bound supplied by Paper 10 is \(\mathscr E_\eta(p)\ll p^{-2\eta+\varepsilon}\). The theorem compares the two complete scalars and makes no termwise identification of the spectral decompositions.

Theorems 1–3 are unconditional. Theorem 4 uses the hypothesis and transfer of Paper 10. Section 5 reports computational checks and Appendix A specifies a future Lean certificate. The open arithmetic estimate is \(\Delta_p\ll p^{1-\delta+\varepsilon}\) for some fixed \(\delta>0\) along odd primes.

## 2. The short-support operator bound

Use the notation of §1. Write \(Q_i(x,y)=x_i y_i\), \(B_i\) for its polar form, and \(a(k)=\operatorname{diag}(k,k^{-1})\). Here \(a(k)\) is a torus element, while \(a\) without an argument is a slot vector.

### 2.1. Stationary phase and the digit blocks

Put \(g_k=a(k)w\) for \(k\in R^\times\) and define
\[
K_k(D)=\sum_{u\in R^\times}e_m(-k(u+D/u)).
\]
Direct summation gives
\[
A_{g_k}(M,M')=p^{-4} K_k(MM')\,K_k((N-M)(N-M')). \tag{2.1}
\]
Indeed, in the first plane parametrize the two slots by \((r,M/r)\) and \((s,M'/s)\). The corresponding bilinear term is \(u+MM'/u\) for \(u=M'r/s\). Each \(u\) arises \(\phi\) times. The same calculation in the second plane cancels the other \(\phi^{-1}\) from the normalized slot vectors.

For a unit \(D\), summing first over lifts \(u=u_0+pj\) gives zero unless \(u_0^2\equiv D\bmod p\). At each contributing residue the phase is constant across its \(p\) lifts, and the residue has a unique lift \(x\in R^\times\) with \(x^2=D\). Consequently,
\[
K_k(D)=p\sum_{x^2=D}e_m(-2kx).
\]
For \(x^2=MM'\), set \(y=x-N(M+M')/(2x)\). Since \(N^2=0\) in \(R\), we have \(y^2=(N-M)(N-M')\) and \(y\equiv x\bmod p\). Pairing the two roots of each square in (2.1) yields
\[
A_{g_k}(M,M')=p^{-2}\sum_{x^2=MM'}
\bigl(e_m(-2k(x+y))+e_m(-2k(x-y))\bigr). \tag{2.2}
\]
The sum is empty when \(MM'\) is a nonsquare modulo \(p\). Otherwise it has two root indices. In particular each entry has modulus at most \(4/p^2\).

With \(\nu=N/p\bmod p\), the second phase in (2.2) is \(e_p(-k_0\nu(M+M')/x_0)\), where a subscript \(0\) denotes reduction. It depends only on the two low digits and hence gives the zero-digit block. For the first phase, write \(M=A+pu\), \(M'=D+pv\), and keep a choice of \(x_0^2=AD\) fixed. The lift \(x\) varies by \(p(Du+Av)/(2x_0)\) relative to the lift for \(u=v=0\). The part of the same-sign phase that varies with \(u,v\) is thus
\[
e_p(-2k_0 D u/x_0-2k_0 A v/x_0).
\]
In the unitary digit Fourier basis with output frequency \(\alpha\) and input frequency \(\gamma\), this term contributes only at
\[
\alpha=-2k_0D/x_0,\qquad \gamma=2k_0A/x_0.
\]
Both frequencies are nonzero. For every output \((A,\alpha)\) with \(\alpha\ne0\), the unique possible input is \((D,\gamma)=(A\alpha^2/(4k_0^2),-4k_0^2/\alpha)\), with a unique \(x_0\) of the indicated sign. The correspondence is bijective, and the two frequency sums together with unitary normalization multiply the coefficient \(p^{-2}\) by \(p\). Thus the same-sign term is exactly the high block and is \(p^{-1}\) times a unitary monomial matrix on the full high space. These arguments also show there are no mixed digit blocks.

On the zero space, use the orthonormal basis of normalized constant vectors on each low fiber. The zero matrix for \(k=1\) between low residues \(A,D\) is
\[
p^{-1}\sum_{x_0^2=AD}e_p(-\nu(A+D)/x_0).
\]
On each square class let \(A=\kappa s^2,D=\kappa t^2\). The map from slot weights to even functions of \(s\in\mathbb F_p^\times\) divides by \(\sqrt 2\). In this model the zero block is convolution with \(p^{-1}e_p(-\nu(s+s^{-1}))\) on the multiplicative group, restricted to even functions. The twisted Kloosterman bound \(\big|\sum_{s\ne0}\chi(s)e_p(-\nu(s+s^{-1}))\big|\le 2\sqrt p\) is the rank-two case of [Katz, Theorem 4.1.1][Katz], with product \(\nu^2\) after setting the two variables equal to \(-\nu s\) and \(-\nu/s\). Thus \(\|T_0\|\le2p^{-1/2}\) on the ambient zero space. The odd short set \(I\) has exactly one lift per nonzero low residue. Consequently \(P\Pi_0P=p^{-1}I_{\mathcal H_o}\) and \(\|\Pi_0P\|=p^{-1/2}\). We obtain
\[
\|P T_0 P\|\le 2p^{-3/2}. \tag{2.3}
\]

### 2.2. The high block as a Fourier submatrix

Let \(r_M=(M-p)/2\in\mathbb Z\) for \(M\in I\), and let
\[
\mathcal J_p=\{r\in\mathbb Z:0<|r|\le(p-1)/2\}.
\]
The \(r_M\) run through \(\mathcal J_p\), which gives one integer representative for every nonzero residue modulo \(p\). Choose a unit representative \(\kappa\) for each of the two square classes modulo \(p\) and set
\[
S_\kappa=\{s\in R^\times:\kappa s^2\text{ in }R\text{ is represented by some }r\in\mathcal J_p\}.
\]
For every \(s_0\in\mathbb F_p^\times\), the unique \(r\in\mathcal J_p\) congruent to \(\kappa s_0^2\) has a unique root lift \(s\equiv s_0\) solving \(\kappa s^2=r\) in \(R\). In particular \(|S_\kappa|=p-1\). Every \(r\) in this square class corresponds to exactly two elements \(s,-s\) of \(S_\kappa\).

The same-sign root in (2.2) satisfies the exact relation
\[
(x+y)^2=(2M-N)(2M'-N)=16r_M r_{M'}\quad\text{in }R. \tag{2.4}
\]
Here the first equality follows by expanding \(2x-N(M+M')/(2x)\) and using \(N^2=0\). The second uses \(N=2p\). Also \(x+y\equiv2x\bmod p\), so the two choices of \(x\) are in bijection with the two choices of the root \(x+y\). There are no entries between different classes of \(r_M\), since \(MM'\bmod p=4r_Mr_{M'}\bmod p\). In a fixed class, \(r_M=\kappa s^2\) and \(r_{M'}=\kappa t^2\) give the two roots \(\pm4\kappa st\). Under the isometry \(f(M)\mapsto 2^{-1/2}f(M(s))\), where \(r_{M(s)}=\kappa s^2\), the high short block for \(k=1\) equals \(p^{-1}\) times the restriction to even functions of
\[
B_\kappa(s,t)=p^{-1}e_m(-8\kappa st),\qquad s,t\in S_\kappa. \tag{2.5}
\]
The normalization follows by summing over the two \(t\)-lifts of each slot, which accounts for the two phases in (2.2). The even subspace is preserved because replacing \(s\) by \(-s\) can be offset by \(t\mapsto-t\). In (2.5) one can also include \(k\) by replacing \(8\kappa\) with \(8\kappa k\), which remains a unit.

### 2.3. A uniform difference multiplicity bound

For \(d\in R\) set \(L_\kappa(d)=\#\{s\in S_\kappa:s+d\in S_\kappa\}\). If \(d\ne0\) and \(p\mid d\), then \(L_\kappa(d)=0\) by injectivity of reduction on \(S_\kappa\).
Suppose \(d\) is a unit. For a pair counted by \(L_\kappa(d)\), let \(r,r'\in\mathcal J_p\) represent \(\kappa s^2\) and \(\kappa(s+d)^2\), respectively. Define
\[
X=r'-r,\qquad Y=4r+2X,\qquad \lambda=\kappa d^2\in R^\times.
\]
We have \(X=2\kappa sd+\lambda\) in \(R\). Hence \(X\) determines \(s\) and
\[
X^2+\lambda^2=\lambda Y\quad\text{in }R.
\]
Both \(X\) and \(Y\) are \(O(p)\), with absolute constants. It suffices to count the integer solutions \((X,Y)\) of this congruence in the corresponding box.

**Lemma 2.1 (Quadratic congruence in this box).** For each fixed \(C_0>0\), every \(\lambda\in R^\times\), and every \(\epsilon>0\), the number \(J\) of integer pairs with \(|X|,|Y|\le C_0p\) and \(X^2+\lambda^2\equiv\lambda Y\bmod p^2\) satisfies \(J\ll_{\epsilon,C_0}p^{1/2+\epsilon}\).

**Proof.** Write \(\mathcal L=\{(u,v)\in\mathbb Z^2:u\equiv\lambda v\bmod p^2\}\), a lattice of determinant \(p^2\). Every pair of solutions gives a lattice point \((X_1^2-X_2^2,Y_1-Y_2)\) in a centrally symmetric rectangle \(\mathcal B\) with side lengths \(O_{C_0}(p^2)\) and \(O_{C_0}(p)\).

If \(\mathcal L\cap\mathcal B\) spans two dimensions, rescale the rectangle to \([-1,1]^2\). The new lattice has determinant \(\delta\asymp_{C_0}p^{-1}\). A shortest nonzero lattice vector has length \(l\le\sqrt2\) and is primitive, so it extends to a lattice basis. The parallel lattice lines in its direction have spacing \(\delta/l\). There is a vector in the square independent of the shortest vector, giving \(\delta/l\le\sqrt2\). The square meets \(O(1+l/\delta)\) of these lines, each with \(O(1+1/l)\) points. This gives \(O(\delta^{-1})=O_{C_0}(p)\) points in the rectangle.
For a fixed difference \((u,v)\) with \(u\ne0\), the relation \((X_1-X_2)(X_1+X_2)=u\) leaves \(O(\tau(|u|))\) possibilities for \((X_1,X_2)\). For each \(X_i\), the congruence fixes \(Y_i\bmod p^2\), so its box contains \(O_{C_0}(1)\) choices. Differences with \(u=0\) come from \(X_2=\pm X_1\) and contribute \(O_{C_0}(J)\) ordered pairs in total. The divisor bound, uniformly for \(|u|\ll_{C_0}p^2\), gives \(J^2\ll_{\epsilon,C_0}p^{1+2\epsilon}+J\), as required.

Otherwise all points \((X^2,Y)\) from solutions lie in one affine line or coincide. If they lie on an axis-parallel line, either \(X^2\) is fixed and \(Y\bmod p^2\) is fixed, or \(Y\) is fixed and \(X^2\bmod p^2\) is fixed in an interval of length \(O_{C_0}(p^2)\). Each case gives \(O_{C_0}(1)\) solutions. For a non-axial line take a primitive integer direction \((a,b)\) and one solution \((X_0,Y_0)\). All integer differences satisfy
\[
b(X^2-X_0^2)=a(Y-Y_0).
\]
In particular \(X^2\equiv X_0^2\bmod A\) for \(A=|a|>0\). The \(Y\)-range restricts \(X^2\) to an interval of length \(O_{C_0}(pA/|b|)\). Also \(A\ll_{C_0}p^2\) because a nonzero pair difference is an integer multiple of this primitive direction. If \(A\mid(X-X_0)(X+X_0)\), a prime-by-prime allocation of the factors of \(A\) gives a factorization \(A=A_1A_2\) with \(A_1\mid X-X_0\) and \(A_2\mid X+X_0\). For each factorization these congruences give either no solutions or one class with spacing \(\operatorname{lcm}(A_1,A_2)\ge\sqrt A\). Separating the signs of \(X\), each interval of possible \(X\) has length \(O_{C_0}(\sqrt{pA/|b|})\). Each factorization thus gives \(O_{C_0}(1+\sqrt{p/|b|})\) integers \(X\). Since \(\tau(A)\ll_{\epsilon,C_0}p^\epsilon\) and each \(X\) permits \(O_{C_0}(1)\) values of \(Y\), this proves the rank-one bound. \(\square\)

The lattice and difference-of-squares argument is adapted from [KSSZ, §3][KSSZ]. The preceding lemma includes the rank-one argument for the specific box and modulus here. We conclude uniformly that
\[
\max_{d\ne0}L_\kappa(d)\ll_\epsilon p^{1/2+\epsilon}. \tag{2.6}
\]

### 2.4. The fourth trace, Weyl pairing, and transport cost

For \(S=S_\kappa\), let \(\widehat{\mathbf1_S}(\xi)=\sum_{t\in S} e_m(-\xi t)\). Direct multiplication of (2.5) gives
\[
\begin{aligned}
\|B_\kappa\|^4
&\le \operatorname{tr}((B_\kappa B_\kappa^*)^2)\\
&=p^{-4}\sum_{d\in R} L_\kappa(d)|\widehat{\mathbf1_S}(8\kappa d)|^2.
\end{aligned}
\]
The \(d=0\) term is \(|S|^3/p^4\le p^{-1}\). Multiplication by \(8\kappa\) permutes \(R\), and Plancherel gives \(\sum_{\xi\in R}|\widehat{\mathbf1_S}(\xi)|^2=p^2|S|\). By (2.6) the remaining terms are \(O_\epsilon(p^{-1/2+\epsilon})\). Taking fourth roots and using the extra \(p^{-1}\) in (2.5) gives \(\|P T_{\mathrm{hi}}P\|\ll_\epsilon p^{-9/8+\epsilon}\), upon relabeling \(\epsilon\). Combining with (2.3) proves the asserted estimate for \(T_o\). The same proof applies to \(P A_{g_k}P\) uniformly in \(k\), because every multiplier \(8\kappa k\) is a unit and the zero-block estimate applies with \(k_0\nu\) in place of \(\nu\).

For the von Mangoldt weights, the elementary Chebyshev bound \(\sum_{n\le X}\Lambda(n)\ll X\) implies
\[
\|a\|_2^2,\ \|v\|_2^2\le\sum_{n\le2p}\Lambda(n)^2
\le \log(2p)\sum_{n\le2p}\Lambda(n)\ll p\log p .
\]
Therefore \(W_p\ll_\epsilon p^{-1/8+\epsilon}\), with the logarithm absorbed by starting with a smaller \(\epsilon\). Taking any \(0<\epsilon<1/8\) shows \(W_p\to0\).

In the arbitrary-weight transport problem, suppose \(I_{\mathcal H_o}-D=B_pL^*T_oR_1+\mathcal R\), where \(\operatorname{rank}(D)<\dim\mathcal H_o\) and \(\|\mathcal R\|\le\epsilon_0<1\). A unit vector in \(\ker D\) gives
\[
1-\epsilon_0\le |B_p|\,\|L\|\,\|R_1\|\,\|T_o\|.
\]
This yields the asserted lower bound \(|B_p|\|L\|\|R_1\|\gg_\epsilon(1-\epsilon_0)p^{9/8-\epsilon}\). If \(\|T_o\|=0\), the stated relation with \(\epsilon_0<1\) is impossible. On the ambient high space, §2.1 instead gives \(\|(T_{\mathrm{hi}})^{-1}\|=p\). For \(a,v\in\mathcal H_o\), let \(U_{\mathrm{hi}}=p T_{\mathrm{hi}}\) on that ambient space. Then
\[
\langle v,a\rangle=\frac{p}{1-1/p}
\big\langle U_{\mathrm{hi}}\Pi_{\mathrm{hi}}v,\ T_{\mathrm{hi}}\Pi_{\mathrm{hi}}a\big\rangle.
\]
Indeed \(U_{\mathrm{hi}}\) is unitary and \(P\Pi_{\mathrm{hi}}P=(1-1/p)I_{\mathcal H_o}\). This is precisely the order-\(p\) sharp construction of [P14] in the enlarged transport problem. The transported high vector need not lie in \(\mathcal H_o\).

## 3. Bruhat synthesis and high-digit obstructions

### 3.1. The sharp \(p^2\) order of coefficient mass

For \(g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\mathrm{SL}_2(R)\) with \(c\) a unit, let \(k=c^{-1}\). Direct multiplication gives \(g=n(a/c)a(k)w n(d/c)\). The two unipotents act at the input and output of \(A_g\) through the \(N\)-shell character, so
\[
A_g=e_m(N(a+d)/c)\,A_{g_k}.
\]
The entry bound from (2.2) applies to all these elements. If \(K=\sum_g c_g A_g\) uses only the big cell and \(\|I_{\mathcal H_o}-PKP\|\le\epsilon_0<1\), any \(M\in I\) gives
\[
1-\epsilon_0\le |K(M,M)|\le 4p^{-2}\sum_g|c_g|.
\]
This gives the universal bound \((1-\epsilon_0)p^2/4\) for short approximation.

For an explicit combination, let
\[
J_\nu=\{-\nu(z+z^{-1}):z\in\mathbb F_p^\times\}.
\]
The fibers of \(z\mapsto z+z^{-1}\) are the inversion orbits, so \(|J_\nu|=(p+1)/2\). The set is symmetric under sign. Choose \(r_0\notin J_\nu\) and for \(k\in R^\times\) define
\[
c_k=\cos\!\left(\frac{2\pi(2\nu)k}{p}\right)-\cos\!\left(\frac{2\pi r_0 k}{p}\right).
\]
Each coefficient depends only on \(k\bmod p\), and its expression is zero at the zero residue. In the same-sign term of (2.2), averaging over the \(p\) unit lifts of \(k_0\ne0\) gives zero because \(2(x+y)\) is a unit. In the opposite-sign term set \(j=-\nu(M+M')/x_0\). When \(x_0^2\equiv MM'\), putting \(z=M/x_0\bmod p\) shows \(j=-\nu(z+z^{-1})\in J_\nu\). Finite additive orthogonality gives
\[
\sum_{k\in R^\times}c_k e_p(kj)=
\frac{p^2}{2}\bigl(\mathbf1_{j=2\nu}+\mathbf1_{j=-2\nu}
-\mathbf1_{j=r_0}-\mathbf1_{j=-r_0}\bigr).
\]
The last two terms vanish on \(J_\nu\). The first two hold exactly for \(z=\mp1\), since equality forces the repeated roots of the polynomial \(z^2\pm 2z+1\). Equivalently \(M\equiv M'\bmod p\), and in that case both roots of \(MM'\) contribute \(p^2/2\). It follows that the exact ambient operator is
\[
\sum_{k\in R^\times}c_kA_{g_k}=p\Pi_0 .
\]
As \(P\Pi_0P=p^{-1}I_{\mathcal H_o}\), this proves exact short synthesis. The coefficient sum is at most \(2p(p-1)\). Together with (1.4), this gives the sharp \(p^2\) order of coefficient mass for each fixed \(\epsilon_0<1\).

For exact synthesis on \(\mathcal H\), apply \(\Pi_0\) on both sides of \(K=p\Pi_0\) and test any ambient coordinate diagonal. By (2.2) and §2.1, the zero block of each \(A_g\) has just the two opposite-sign phases in that diagonal entry, up to the shell scalar of modulus one. Thus \(|(\Pi_0A_g\Pi_0)(M,M)|\le 2p^{-2}\), whereas \((p\Pi_0)(M,M)=1\). It follows that \(\sum_{g\in\mathcal B}|c_g|\ge p^2/2\) for this full-space target.

### 3.2. Lower congruence shears

For \(s\in\mathbb F_p^\times\) let \(\bar n(ps)=\left(\begin{smallmatrix}1&0\\ps&1\end{smallmatrix}\right)=w n(-ps)w^{-1}\). The kernel of \(\rho(\bar n(ps))\) is
\[
p^{-8}\sum_{Y\in V_R}e_m\bigl(B(Y,z'-z)-psQ(Y)\bigr).
\]
Summing over high lifts of \(Y\) shows that this vanishes unless \(z'-z=pD\). For \(z'-z=pD\), completing the square modulo \(p\) and summing each split hyperbolic plane gives \(p^{-2}e_p(s^{-1}Q(D))\). In more detail, lifting contributes \(p^4\) and \(\sum_{Y_0\in\mathbb F_p^4}e_p(-sQ(Y_0))=p^2\).

Now fix \(z\) in slot \(M\). There is no contribution from slot \(M'\) unless \(M'\equiv M\bmod p\). When \(M'=M+pd\), the two tangent constraints are \(B_i(z,D)=d_i\) modulo \(p\) with \(d_1=d,d_2=-d\). Parametrize \(D_{x_i}=x_i u_i\), which leaves one allowed \(D_{y_i}\) for each \(u_i\). Then
\[
Q(D)=d(u_1-u_2)-M(u_1^2-u_2^2)
=(u_1-u_2)\bigl(d-M(u_1+u_2)\bigr)\quad\bmod p.
\]
The two factors form an affine bijective change of variables because \(2M\ne0\bmod p\). The phase sum is \(p\) by additive orthogonality. Each fixed \(z\) therefore gives \(p^{-1}\) after summing over \(z'\) in the congruent slot, and the normalized slot factors cancel the number \(\phi^2\) of choices for \(z\). This proves \(C^*\rho(\bar n(ps))C=\Pi_0\) on the full unit-slot space. A lower congruence shear is outside the big cell, so its scaled exact synthesis \(pP\Pi_0P=I_{\mathcal H_o}\) does not fall within the coefficient lower bound of §3.1. Upper shears act on the slots by the shell scalar \(e_m(uN)\).

### 3.3. Coefficient-independent high-digit separation

For a big-cell combination \(K=\sum_g c_g A_g\) write \(K_{\mathrm{hi}}=\Pi_{\mathrm{hi}}K\Pi_{\mathrm{hi}}\). In the full digit Fourier basis, equal input and output low residues force \(\gamma=-\alpha\) by §2.1. Since \(p\) is odd and both frequencies are nonzero, \(K_{\mathrm{hi}}\) has zero diagonal. Testing any high basis vector gives \(\|I_{\Pi_{\mathrm{hi}}\mathcal H}-K_{\mathrm{hi}}\|\ge1\), with no constraint on the coefficients.

The short-space lower bound uses (2.4). At the two ordered slot positions \((M,M')=(p+4,p+4)\) and \((p+2,p+8)\), all indices lie in \(I\) for \(p\ge11\). Both shifted products \((M-p)(M'-p)\) equal \(16\) as integers. Thus the root square in (2.4) equals \(64\) in both positions, and the two entries of every \(P(A_g)_{\mathrm{hi}}P\) agree by (2.2). This remains true for \(P K_{\mathrm{hi}}P\). The target \(P\Pi_{\mathrm{hi}}P=(1-1/p)I_{\mathcal H_o}\) has entries \(1-1/p\) and zero in the same positions. If \(z\) is the shared entry of \(P K_{\mathrm{hi}}P\), then
\[
\|P\Pi_{\mathrm{hi}}P-P K_{\mathrm{hi}}P\|
\ge\max\{|1-1/p-z|,\ |z|\}\ge (1-1/p)/2.
\]
The shift in the product is essential. The two unshifted products are different modulo \(p^2\), with \((p+4)^2-(p+2)(p+8)=-2p\).

For comparison, any big-cell combination satisfying \(\|I_{\mathcal H_o}-PKP\|\le\epsilon_0<1/2\) must have \(\|K_0\|\ge p(1-2\epsilon_0)/2\) on the ambient zero space. Indeed the difference between the same two short entries of \(PKP\) has modulus at least \(1-2\epsilon_0\), and the equal high entries cancel. Each zero entry has modulus at most \(\|K_0\|/p\) because \(\|\Pi_0\delta_M\|=p^{-1/2}\). This is an ambient zero-block norm bound, separate from the coefficient sum bound.

### 3.4. Global insertion of the local terms

For each term \(A_g\), replace the \(p\)-factor in the [P14] double Fourier detector by \(i_p(CP A_gP a)\) and keep the real and other finite factors fixed. The original extraction, which allows arbitrary short slot weights, then gives the corresponding pairing \(\langle v,PA_gP a\rangle\) after the same normalized primitive frequency sum. The local orbital factors thus remain available term by term. For the exact synthesis the resulting sum is the original weighted diagonal.

Hecke operators at auxiliary places commute with the finite \(p\)-factor. If the coefficients are operators \(H_g\) on a common auxiliary Hilbert space, the \(p\)-coordinate diagonal of \(\sum_g A_g\otimes H_g\) is bounded in norm by \(4p^{-2}\sum_g\|H_g\|\). The \(p\)-local identity and obstructions therefore persist in this tensor interpretation. An insertion that changes the auxiliary lattice tests requires a fresh analysis of the rational points in the detector. None of these finite statements assumes an auxiliary global cancellation estimate.

## 4. The global spectrum and its arithmetic scalar

### 4.1. Adelic detector

Use the standard character \(\psi\) on \(\mathbb Q\backslash\mathbb A\), with \(\psi_\infty(u)=e(-u)\) and with the positive fractional-part character at each finite place. Put \(\Psi(u)=\psi(p^{-2}u)\). We use additive measures self-dual for \(\Psi\) and product measures on vector spaces. Relative to Lebesgue measure and the finite measures that give \(\mathbb Z_\ell\) volume one, the factors are \(p^{-1}\) at infinity, \(p\) at \(p\), and one elsewhere. In particular \(\mathbb Q\backslash\mathbb A\) has volume one. Define the isometric cell lift

\[
i_p(F)(z)=p^2 F(z\bmod p^2)\mathbf1_{\mathbb Z_p^4}(z).
\]

The local Fourier transform with kernel \(\Psi_p(-B)\) preserves this cell and gives the matrix \(\mathcal F\) of §1. Indeed, \(\mathbb Z_p\) and \(p^2\mathbb Z_p\) are mutual annihilators and a four-dimensional residue class has self-dual volume \(p^{-4}\).

Put \(Jx=(x_2,-x_1)\), \(x_M=(M,N-M)\) and \(y_*=(1,1)\). Take real smooth compactly supported functions \(\rho_\infty\) on \(\mathbb R^2\) and \(\beta,\gamma\) on \(\mathbb R\), with \(\rho_\infty(0)=\beta(0)=1\), \(\int\gamma=1\), and \(\operatorname{supp}\rho_\infty\subset(-1/4,1/4)^2\). For \(x\ne0\) set

\[
\xi_0=x\cdot(y-y_*),\qquad \tau=\frac{Jx\cdot(y-y_*)}{|x|^2},\qquad
h_{b,v}(x,y)=\sum_{M\in I}\overline{v_M}\rho_\infty(x-x_M)\beta(\xi_0)\gamma(p^2\tau)e_m(b\tau).
\]

Extend by zero near \(x=0\). For \(a'\in\mathcal H_o\), put
\(\Phi_{b;a',v}=h_{b,v}\otimes i_p(Ca')\otimes_{\ell\ne p,\infty}\mathbf1_{\mathbb Z_\ell^4}\).
Choose an integer lift for each primitive residue \(b\) in every occurrence of the global frequency. Define, using \(h(r)(x,y)=(x,y+rJx)\),

\[
\theta_\Phi(g,r)=\sum_{z\in V(\mathbb Q)}(\omega(g)\Phi)(h(-r)z),\qquad
\mathscr B_{N,b}(\Phi)=
\int_{(\mathbb Q\backslash\mathbb A)^2}\theta_\Phi(n(u),r)\Psi(-Nu-br)\,du\,dr.
\tag{4.1}
\]

The upper and Weyl formulas for \(\omega\) agree with the split conventions of §1, with character \(\Psi\) and self-dual measures. [Paper 14][P14] · [Kudla][Kudla]

In (4.1), \(u\)-orthogonality imposes \(Q(x,y)=N\). For each rational \(x\ne0\), choose \(y_0(x)\) with \(x\cdot y_0(x)=N\) and write every rational solution as \(y=y_0(x)+sJx\), \(s\in\mathbb Q\). The substitution \(t=s-r\) unfolds the second quotient and leaves the factor \(\Psi(bt)\). The Schwartz sums converge normally on compact representatives for the quotient integrations. The finite support forces integral \(x\), and the real bumps then force \(x=x_M\), where we may take \(y_0=y_*\). The two entries of \(x_M\) are coprime since their common divisor divides \(2p\) and neither entry is even or divisible by \(p\). At \(\ell\ne p,\infty\) the orbital integral in \(t\) is over \(\mathbb Z_\ell\) and equals one. At infinity the real oscillation cancels \(\Psi_\infty(bt)\) and the integral equals \(p^{-3}\overline{v_M}\). At \(p\) put \(u_M=M(N-M)\in R^\times\). The first slot along the orbit is \(M+t u_M\bmod p^2\), and each residue class of integral \(t\) has measure \(p^{-1}\). Multiplying the local factors gives

\[
\mathscr B_{N,b}(\Phi_{b;a',v})=
\frac1{p^2\phi}\sum_{M,L\in I}\overline{v_M}a'_L
e_m\bigl(b(L-M)/u_M\bigr).
\tag{4.2}
\]

On summing over primitive \(b\), the Ramanujan sum is zero for \(L\ne M\) since \((L-M)/u_M\) is a unit, and it equals \(\phi\) for \(L=M\). It follows that \(p^2\sum_b^*\mathscr B_{N,b}(\Phi_{b;a',v})=\langle v,a'\rangle\). Both detectors use the upper unipotent. Paper 14 obtains the second detector by inverse real Fourier preprocessing, then the adelic Weyl operator and a short slot projection at \(p\). The net result replaces \(i_p(Ca)\) with \(i_p(CT_o a)\) and retains \(h_{b,v}\). Thus their difference is the test \(\Phi_b^\Delta=\Phi_{b;(I_{\mathcal H_o}-T_o)a,v}\).

### 4.2. Partial Fourier transform and the full-rank orbit

Use the positive-sign partial transform

\[
\widetilde\Phi(x,\xi)=\int_{\mathbb A^2}\Phi(x,y)\Psi(\xi\cdot y)\,dy,\qquad
X=[x,\xi].
\]

The upper unipotent replaces \(\xi\) by \(\xi+ux\). The split torus sends \((x,\xi)\) to \((tx,t^{-1}\xi)\), because the Weil scalar \(|t|_{\mathbb A}^{2}\) is canceled by the \(y\)-change of measure. Fourier inversion in \(y\) sends the Weyl action to \((x,\xi)\mapsto(\xi,-x)\). These are the right matrix actions \(X\mapsto Xg\). The orthogonal pullback \(h(-r)\) contributes \(\Psi(r\,\xi\cdot Jx)=\Psi(-r\det X)\). Partial Poisson summation in \(y\) and orthogonality in \(r\) consequently give

\[
\int_{\mathbb Q\backslash\mathbb A}\theta_\Phi(g,r)\Psi(-br)\,dr
   =\sum_{\substack{X\in M_2(\mathbb Q)\\\det X=-b}}\widetilde\Phi(Xg).
\tag{4.3}
\]

For \(b\ne0\), each matrix on this level set is uniquely \(X_b\delta\), with \(X_b=\operatorname{diag}(1,-b)\) and \(\delta\in G(\mathbb Q)\), where in this section \(G=\mathrm{SL}_2\) as a group. Thus the right side for \(\Phi=\Phi_b^\Delta\) is \(P_{f_b}(g)=\sum_{\delta\in G(\mathbb Q)}f_b(\delta g)\), with \(f_b(g)=\widetilde{\Phi_b^\Delta}(X_b g)\).

The seed is compactly supported at the finite places and Schwartz in the real matrix entries, together with all invariant derivatives. The finite local constancy and self-dual lattices give right invariance under \(K_p(p^2)\prod_{\ell\ne p}\mathrm{SL}_2(\mathbb Z_\ell)\). At \(p\) this follows because multiplication of an integral matrix by \(1\bmod p^2\) preserves its residue, while right multiplication by an integral invertible matrix preserves the integrality condition. The principal congruence index is \(|\mathrm{SL}_2(\mathbb Z/p^2\mathbb Z)|=p^4(p^2-1)\), since the kernel of reduction has \(p^3\) elements and the group over \(\mathbb F_p\) has \(p(p^2-1)\). The index gives a level at which the expansion can be taken.

At fixed \(p,b\), the finite support in a cusp coordinate restricts the rational matrices to a bounded-denominator lattice. After absorbing the fixed cusp representative into the lattice, write the real coordinate as \(n(u)\operatorname{diag}(t,t^{-1})k\), where \(u\) is bounded and \(t\ge1\). Before the compact factor, the two columns are \(t v\) and \(t^{-1}(w+uv)\), with \(v\ne0\) by full rank. A product Schwartz majorant of order \(A>2\) gives a sum over \(w\) of \(O_A(t^2)\), uniform in its shift, and a sum over nonzero \(v\) of \(O_A(t^{-A})\). Right derivatives preserve the Schwartz estimates. The same argument works at each cusp and on compact sets of finite representatives. This proves normal convergence and rapid decay of the series and its derivatives. These are fixed-\(p,b\) estimates.

Choose Haar measure on \(G(\mathbb A)\), its quotient measure on \([G]=G(\mathbb Q)\backslash G(\mathbb A)\), and the corresponding Eisenstein Plancherel measure \(d\mu\). In this normalization put

\[
\mathcal W_j(F;g)=\int_{\mathbb Q\backslash\mathbb A} F(n(u)g)\Psi(-ju)\,du,\qquad
\mathcal A_b(F)=\int_{G(\mathbb A)} f_b(g)\overline{F(g)}\,dg .
\]

Unfolding the automorphic inner product gives \(\langle F,P_{f_b}\rangle=\mathcal A_b(F)\). On the \(K_f\)-fixed subspace of \(L^2([G])\), use the rank-one cuspidal, Eisenstein and residual decomposition. The residual constants are annihilated by \(\mathcal W_N\) for \(N\ne0\). Choose an orthonormal cuspidal basis of joint Casimir and \(K_\infty\) eigenvectors. For the continuous part use normalized Eisenstein vectors \(E_{\lambda,k,\iota}\) from an orthonormal basis of the \(K_f\)-fixed, \(K_\infty\)-type \(k\) space in each inducing fiber. Here \(m(\lambda,k)\) is its dimension and the parameter space and \(d\mu(\lambda)\) use the usual Weyl identifications in the Plancherel decomposition.

For the infinitesimal right action \(D_Y\), fix
\[
H=\operatorname{diag}(1,-1),\qquad
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
Z=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
\Omega=H^2+X^2-Z^2 .
\]
The element \(\Omega\) is the quadratic Casimir in this normalization. Use the positive self-adjoint realization of the elliptic operator
\[
\mathscr D=1-D_\Omega-2D_Z^2
          =1-D_H^2-D_X^2-D_Z^2.
\]
On type \(F(g\exp(\theta Z))=e^{ik\theta}F(g)\) with \(D_\Omega F=\omega_F F\), the eigenvalue is \(d_F=1-\omega_F+2k^2\). Take \(\vartheta\in C_c^\infty(\mathbb R)\) equal to one near zero. The multiplier \(\vartheta(\mathscr D/L)\) gives exactly the weights in (1.7) on both parts of the spectrum. The cusp estimates above put \(P_{f_b}\) in the domain of every power of \(\mathscr D\). Dominated convergence for its spectral measure gives convergence of \(\vartheta(\mathscr D/L)P_{f_b}\) to \(P_{f_b}\) in these graph norms. Local elliptic Sobolev embedding on the compact unipotent orbit then permits application of \(\mathcal W_N(\,\cdot\,;1)\) to the limit. Equations (4.3) and (4.2) give (1.7) with this convention.

### 4.3. Kuznetsov-type unfolding

Let \(U\) be the upper unipotent and fix \(f=f_b\). For \(j\in\mathbb Q\), put

\[
f_j(g)=\int_{\mathbb A}f(n(v)g)\Psi(-jv)\,dv,\qquad
P_{f_j}(g)=\sum_{\delta\in U(\mathbb Q)\backslash G(\mathbb Q)} f_j(\delta g).
\]

Here \(f_j(n(v)g)=\Psi(jv) f_j(g)\). Poisson summation in the left unipotent gives \(P_f=\sum_{j\in\mathbb Q}P_{f_j}\). To justify this form, \(f\) has left invariance under \(n(v_f)\) for \(v_f\) in a fixed compact open subgroup of \(\mathbb A_f\), by local constancy and compact support of the finite matrix test. Hence the frequencies \(j\) with nonzero \(f_j\) belong to a fixed bounded-denominator lattice. Integration by parts in real \(v\) bounds \((1+|j|)^A |f_j(g)|\) by a finite sum of integrals of absolute values of left unipotent derivatives of \(f\), with constants depending on the fixed test. Summing these positive integrals over \(U(\mathbb Q)\backslash G(\mathbb Q)\) folds the \(v\)-integral into compact quotient representatives and the sums into \(G(\mathbb Q)\). The resulting majorants satisfy the Schwartz bounds of §4.2. This also works after right differentiation and proves convergence of the frequency sum in the required fixed-level Sobolev domains.

The left cosets of \(U(\mathbb Q)\) have representatives \(\operatorname{diag}(t,t^{-1})\), \(t\in\mathbb Q^\times\), and \(w_c n(r)\), \(c\in\mathbb Q^\times\), \(r\in\mathbb Q\), where \(w_c=\left(\begin{smallmatrix}0&-c^{-1}\\c&0\end{smallmatrix}\right)\). On the closed cell the conjugation of \(n(u)\) multiplies \(u\) by \(t^2\). On the open cell summing over \(r\) unfolds the Whittaker integral over \(u\), and the character is unchanged by rational translations. Thus

\[
\mathcal W_N(P_{f_j};1)
=\sum_{\substack{t\in\mathbb Q^\times\\jt^2=N}} f_j\bigl(\operatorname{diag}(t,t^{-1})\bigr)
+\sum_{c\in\mathbb Q^\times}\int_{\mathbb A^2} f(n(v)w_cn(u))\Psi(-jv-Nu)\,dv\,du.
\tag{4.4}
\]

For fixed \(j\), the open-cell integrals are absolutely summable in \(c\). Indeed, the corresponding sum of absolute majorants folds the two parameters into compact representatives for two copies of \(\mathbb Q\backslash\mathbb A\), with a rational open-cell matrix sum bounded by the full-rank Schwartz lattice sum.

**Summation order in (4.4).** First fix \(j\) and sum over \(c\in\mathbb Q^\times\) in that formula. Then sum the resulting \(j\)-components in \(P_f=\sum_j P_{f_j}\), equivalently by \(\lim_{J\to\infty}\sum_{|j|\le J}\mathcal W_N(P_{f_j};1)\) over the fixed denominator lattice above. This specifies the iterated sum in the geometric expansion.

The closed term vanishes for \(f_b\), since \(X_b n(v)\operatorname{diag}(t,t^{-1})\) has first column with second coordinate zero. The first-column support of \(\widetilde{\Phi_b^\Delta}\) is within \(1/4\) of one of the \(x_M\), which have second coordinate \(N-M\ge1\).

The spectral coefficient of \(P_{f_j}\) unfolds to

\[
\langle F,P_{f_j}\rangle=
\int_{U(\mathbb A)\backslash G(\mathbb A)}f_j(g)\overline{\mathcal W_j(F;g)}\,d\dot g
\tag{4.5}
\]

with the quotient measure compatible with \(dg\) and the chosen additive measure. For each fixed \(j\), multiplying by \(\mathcal W_N(F;1)\) and taking the cuspidal and Eisenstein expansion with the cutoff of §4.2 yields the two Whittaker factors of the Kuznetsov-type formula. The \(j=0\) cusp term vanishes by cuspidality. The identity uses the orbital transforms of the actual tests. The split \(\mathrm{SO}(2,2)\) description can be organized using the two spin factors. In the split similitude version the cuspidal Shimizu lift pairs a representation with its contragredient, and the root coefficient here yields the displayed linear spectral functional. Ichino's triple-product formula requires an additional trilinear period on a common diagonal quotient. The present expansion uses no such period. [Knightly–Li][KL] · [Yuan–Zhang–Zhang, §2][YZZ]

### 4.4. Exact circle and Dirichlet detectors

For the von Mangoldt weights take \(A(\alpha)\) and \(Q_\chi\) as in (1.8). Additive orthogonality gives

\[
\begin{aligned}
\langle v,a\rangle
&=\int_0^1 A(\alpha)^2e(-N\alpha)\,d\alpha
=\frac1{p^2}\sum_{u\bmod p^2}A(u/p^2)^2e_{p^2}(-Nu)\\
&=\frac1p\sum_{u\bmod p}A(u/p)^2
=\frac1{p-1}\sum_{\chi\bmod p}\chi(-1)|Q_\chi|^2 .
\end{aligned}
\tag{4.6}
\]

The mod-\(p^2\) sum imposes \(M+L=N\) because \(|M+L-N|<p^2\) on \(I\times I\). The mod-\(p\) sum imposes \(p\mid M+L\). The only even multiple of \(p\) strictly between \(0\) and \(4p\) is \(N\). The last equality uses multiplicative orthogonality for \(M\equiv -L\bmod p\). In particular the additive modulus \(p^2\) of the theta construction yields the same arithmetic scalar as the character detector of conductor at most \(p\).

For a direct link with Paper 10, take

\[
w_*(x)=e^{20(1-x)}
\left(\frac{\sin(\pi(x-1))}{\pi(x-1)}\right)^2,
\qquad
\mathcal M(s,t)=\int_{u,v>0}w_*(u+v)u^{s-1}v^{t-1}\,du\,dv,
\]

with the removable value \(w_*(1)=1\). The double transform is \(\Gamma(s)\Gamma(t)/\Gamma(s+t)\) times the Mellin transform of \(w_*\) at \(s+t\). For \(c>1\), use \(D_\chi(s)=-L'(s,\chi)/L(s,\chi)\) with the Euler factors of the actual character modulo \(N\). Double Mellin inversion gives

\[
\langle v,a\rangle=
\frac1{p-1}\sum_{\chi\bmod N}\frac{\chi(-1)}{(2\pi i)^2}
\int_{(c)}\int_{(c)}\mathcal M(s,t)N^{s+t} D_\chi(s)D_{\bar\chi}(t)\,dt\,ds.
\tag{4.7}
\]

The Dirichlet series are absolutely convergent on these lines and the double transform is integrable by the beta integral, Stirling's formula and the decay of the Mellin transform of \(w_*\). The finite character sum imposes \(N\mid m_1+m_2\) on units modulo \(N\). The weight \(w_*((m_1+m_2)/N)\) then selects \(m_1+m_2=N\), since \(w_*(k)=\mathbf1_{k=1}\) for positive integers \(k\). The removed Euler factors at \(2,p\) exclude precisely the nonunit contributions accounted for by \(E_p\) in (1.1). Reduction gives the isomorphism of unit groups modulo \(N\) and \(p\), so the primitive conductors in (4.7) are \(1\) and \(p\). Equations (4.6) and (4.7) are unconditional. [Paper 10, §4.1][P10] · [Gou–Wang–Xu, §3.5][GWX]

### 4.5. Conditional transfer and the two-way threshold

Assume the Dirichlet GRH hypothesis of Paper 10, fix \(0<\eta<1/16\), and put \(\sigma=1/2+\eta\). Let \(\mathcal X_j(p)\) be the primitive characters of parity \((-1)^j\). Their counts are \(n_0=(p-3)/2\), \(n_1=(p-1)/2\). Write \(R_j(u,v;s,t)\) for the sum over \(\mathcal X_j(p)\) of \(L(u,\chi)L(v,\bar\chi)/(L(s,\chi)L(t,\bar\chi))\), divided by \(p-2\). Define

\[
\begin{aligned}
X_{p,j}(u)&=(p/\pi)^{1/2-u}
\frac{\Gamma((1-u+j)/2)}{\Gamma((u+j)/2)},\\
\zeta_p(z)&=(1-p^{-z})\zeta(z),\\
Z_p(\alpha,\beta;s,t)&=\zeta_p(\alpha+\beta)
\prod_{\ell\ne p}\bigl(1-\ell^{-s-\beta}-\ell^{-t-\alpha}+\ell^{-s-t}\bigr),\\
M_j(u,v;s,t)&=\frac{n_j}{p-2}\left[
Z_p(u,v;s,t)+X_{p,j}(u)X_{p,j}(v)Z_p(1-v,1-u;s,t)\right],\qquad
E_j=R_j-M_j .
\end{aligned}
\]

The product is over primes and is continued from absolute convergence. At the direct and reflected points use the factor \(\zeta_p(\alpha+\beta)\zeta_p(s+t)/(\zeta_p(s+\beta)\zeta_p(t+\alpha))\) and the normally convergent residual product with factors \((1-x-y+z)(1-z)/((1-x)(1-y))\), where \(x=\ell^{-s-\beta},y=\ell^{-t-\alpha},z=\ell^{-s-t}\). The inverse zeta factors are read by continuation. With \(s,t\) fixed when differentiating, Paper 10 defines

\[
\mathscr E_\eta(p)=\frac1{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}
 \mathcal M(s,t)N^{s+t-2\sigma}
 \left.\partial_u\partial_v(E_0-E_1)(u,v;s,t)\right|_{u=s,\ v=t}\,dt\,ds.
\tag{4.8}
\]

For the shifted transfer we use Paper 10, Proposition 3, equation (41), under its stated Dirichlet GRH hypothesis. At \(N=2p\) it gives

\[
\mathcal R_p=\frac{p-2}{p-1}N^{1+2\eta}\mathscr E_\eta(p)
+O_{\eta,\varepsilon}(p^{1/2+\eta+\varepsilon}).
\]

This proposition is the analytic input to Theorem 4. Substitution of \(\mathcal R_p=\Delta_p+W_p\) proves (1.9). Theorem 1 bounds \(N^{-1-2\eta}W_p\) by \(O_{\eta,\varepsilon}(p^{-9/8-2\eta+\varepsilon})\). Paper 10's bound \(\mathscr E_\eta(p)\ll_{\eta,\varepsilon}p^{-2\eta+\varepsilon}\) therefore gives only the transferred exponent \(1+\varepsilon\). A bound with normalized exponent \(\omega>2\eta\) gives the counting saving \(\min(\omega-2\eta,1/2-\eta)\). Conversely, division of (1.9) by its leading prefactor shows that a counting saving \(\delta>0\) gives the normalized exponent \(2\eta+\min(\delta,1/2-\eta)\). This proves the two-way threshold statement with the precision cap of the imported transfer. The equivalence is for the integrated signed scalar. The existence of any such positive \(\delta\) for \(\Delta_p\) remains open here. [Paper 10, Proposition 3 and (52)–(53)][P10] · [Gou–Wang–Xu, (3.24)][GWX]

## 5. Numerical verification on 93 primes

This section reports an in-memory calculation at every prime \(5\le p\le499\). The integer certificates below verify finite identities over the indicated ranges. The real-valued statistics use floating-point evaluation and describe this sample.

### 5.1. Computation and independent checks

For each \(p\), set \(N=2p\) and \(m=p^2\). Generate \(\Lambda(n)\) for \(1\le n<N\) by filling each prime power \(q^j<N\) with \(\log q\), and all other indices with zero. Then compute the complete count \(G(N)=\sum_{1\le n<N}\Lambda(n)\Lambda(N-n)\) by direct convolution. Independently compute its odd-slot contribution and add
\[
E_p=(\log p)^2+2(\log 2)^2\mathbf1_{\{p-1\text{ is a power of two}\}}.
\]
The two evaluations agreed to within \(3.27\cdot10^{-13}\) in absolute error. Define \(\mathcal R_p=G(2p)-2p\mathfrak S(2p)\). The centering uses
\[
\mathfrak S(2p)=2\frac{p-1}{p-2}C_2,\qquad
C_2=\prod_{\ell>2\ {\rm prime}}\left(1-\frac{1}{(\ell-1)^2}\right)
=0.6601618158468695739278121100145557784326\ldots .
\]
For numerical evaluation, use
\[
C_2=\prod_{k\ge2}\bigl((1-2^{-k})\zeta(k)\bigr)^{-b_k},
\qquad b_k=\frac1k\sum_{d\mid k}\mu(d)2^{k/d}.
\]
Indeed, \(1-2z=\prod_{k\ge1}(1-z^k)^{b_k}\) by Möbius inversion of the logarithmic coefficients. The \(k=1\) factor cancels against the denominator in \((1-2/\ell)/(1-1/\ell)^2\). The integers \(b_k\) count primitive binary necklaces and satisfy \(0\le b_k\le2^k/k\). With \(K=240\), the logarithm of the omitted tail is bounded in absolute value by
\[
\sum_{k>K}\frac{(2/3)^k}{k}\left(1+\frac{3}{k-1}\right)
\le \frac{3(2/3)^{K+1}}{K+1}\left(1+\frac{3}{K}\right)
<4.60\cdot10^{-45}.
\]
Here \(\log((1-2^{-k})\zeta(k))\le\sum_{n\ge3}n^{-k}\) follows by expanding the Euler product into its nonnegative Dirichlet series and using \(\log(1+x)\le x\). The finite product used 180 decimal working digits.

To compute \(W_p\), tabulate one square root for each unit square modulo \(m\) by scanning the unit residues. For \(M,M'\in I_{\rm odd}\), if \(MM'\) has a root \(x\), set \(y=x-p(M+M')x^{-1}\bmod m\), using the inverse of \(x\bmod p\). The kernel has two independent evaluations,
\[
T_o(M,M')
=\frac{4}{m}\cos(4\pi x/m)\cos(4\pi y/m)
=\frac{2}{m}\cos(4\pi(x+y)/m)+\frac{2}{m}\cos(4\pi(x-y)/m).
\]
The terms on the last side give \(W_{p,\rm hi}\) and \(W_{p,0}\) after pairing, respectively. If no root exists, all three kernels are zero. The maximum absolute entrywise discrepancy between these evaluations was \(1.12\cdot10^{-16}\). The maximum absolute discrepancy between \(W_p\) and \(W_{p,\rm hi}+W_{p,0}\) was \(1.28\cdot10^{-15}\).

The exact and cross-checked parts of the run were as follows.

- On all \(6{,}992{,}004\) ordered short-slot pairs, test \(M+M'\equiv0\bmod p\) and \(M+M'\equiv N\bmod p^2\) against \(M+M'=N\). On the \(3{,}496{,}002\) pairs with a unit square root, test both square-root relations, the two phase branches, the shifted-product relation for \((x+y)^2\), and the zero-digit selector \(j=\pm4\) against equality of the low slots. The pairs with no root have zero kernel and do not contribute to the selector.
- For \(p=5,7,11,13,17,19,23\), compare the direct sum \(K_m(-1,-D)\) with its stationary expression at all \(1{,}448\) unit parameters \(D\bmod m\). Use integer coefficient vectors in \(X=e_m(1)\). For a vector of length \(m\), vanishing modulo \(\Phi_{p^2}(X)=\sum_{i=0}^{p-1}X^{ip}\) is equivalent to the coefficients being constant within each residue class of exponents modulo \(p\). This gives an exact test with no complex rounding.
- For \(p=5,7,11,13,17\), expand \(2p^2\bigl(\sum_k c_k A_{g_k}(M,M')-\mathbf1_{\{M=M'\}}\bigr)\) into integer cyclotomic coefficients. The factor \(2\) clears the halves in the cosines. All \(552\) short entries vanish by the same test.
- For the 396 lower-shear tests, an independent exact rerun used \(p\in\{5,7,11,13,17,31,97,251,499\}\). For each \(p\), take the first \(\min(p-1,21)\) slots \(M\) in increasing order in \(I\), and use \((s,d)=(1,0),(2,1),(-1,-1)\) modulo \(p\), where the shear is \(\bar n(ps)\) and the target slot is \(M+pd\bmod p^2\). Start at \(z=((M,N-M),(1,1))\). For each \((h_1,h_2)\in\mathbb F_p^2\), set \(D_x=(h_1,h_2)\) and
  \[
  D_y=\left(\frac{d-h_1}{M},\frac{-d-h_2}{N-M}\right)\in\mathbb F_p^2 .
  \]
  Lift the coordinates of \(D=(D_x,D_y)\) by their least nonnegative representatives. Check that \(z+pD\) lies in the target slot and count the phase residue \(s^{-1}Q(D)\bmod p\). Every histogram had \(2p-1\) occurrences at zero and \(p-1\) at each nonzero phase. The case counts by prime are \(12,18,30,36,48,63,63,63,63\), totaling 396 histograms over \(20{,}334{,}204\) tangent vectors.
- At \(p=5,11,31,101,199,211,241,251,307,401,499\) in both square classes, enumerate \(S_\kappa\) and its ordered differences. Verify the short-box congruence over the integers modulo \(p^2\) and evaluate the fourth trace both as the squared Frobenius norm of the Gram matrix and from the overlap counts and an FFT. The largest absolute discrepancy was \(1.67\cdot10^{-16}\).

| \(p\) | Maximum \(L(d)\) for \(d\ne0\), by square class | \(\operatorname{tr}((BB^*)^2)\), by square class |
|---:|---:|---:|
| 101 | \(12,\ 13\) | \(0.02057653,\ 0.02217869\) |
| 241 | \(18,\ 20\) | \(0.00830170,\ 0.00871100\) |
| 401 | \(26,\ 36\) | \(0.00501972,\ 0.00510265\) |
| 499 | \(28,\ 28\) | \(0.00398805,\ 0.00398805\) |

For reproduction, the basic computation is the following pseudocode. The exact cyclotomic check can use the same length-\(m\) coefficient array, with exponents always reduced modulo \(m\).

```text
for each prime p in [5, 499]:
    m, N = p*p, 2*p
    I = [M for M in range(1, N, 2) if M != p]
    root = {s*s % m: s for s in range(1, m) if s % p != 0}
    W_hi, W_0 = 0, 0
    for M, M' in I x I:
        x = root.get(M*M' % m)
        if x is absent:
            continue
        y = (x - p*(M+M')*inverse_mod(x % p, p)) % m
        weight = Lambda(N-M)*Lambda(M')
        W_hi += weight*(2/m)*cos(4*pi*((x+y) % m)/m)
        W_0  += weight*(2/m)*cos(4*pi*((x-y) % m)/m)
    W = W_hi + W_0
    R = sum(Lambda(n)*Lambda(N-n) for n in range(1,N))
    residual = R - 4*p*(p-1)*C2/(p-2)
    record p, W, residual, W/residual, W_hi, W_0
```

### 5.2. Summary statistics and representative rows

The correlations use signed \(W_p,\mathcal R_p\). The ratio column uses the median of \(|W_p/\mathcal R_p|\). The two main sampling windows split at 250.

| Prime range | Count | Mean \(\lvert W_p\rvert\) | Median \(\lvert W_p\rvert\) | RMS \(W_p\) | Maximum \(\lvert W_p\rvert\) at \(p\) | Median absolute ratio |
|---|---:|---:|---:|---:|---:|---:|
| 5–250 | 51 | 0.540129 | 0.393693 | 0.709538 | 1.982123 at 37 | 0.020007 |
| 251–499 | 42 | 0.210160 | 0.180071 | 0.261611 | 0.512520 at 257 | 0.003597 |
| 5–499 | 93 | 0.391111 | 0.276084 | 0.554068 | 1.982123 at 37 | 0.009048 |

| Prime range | Pearson | Spearman | Positive \(W_p\) | Positive \(\mathcal R_p\) | Both positive | Same sign | Fixed-margin same-sign baseline |
|---|---:|---:|---:|---:|---:|---:|---:|
| 5–250 | 0.061968 | 0.057919 | 45 | 26 | 25 | 30 | 25.88 |
| 251–499 | 0.337078 | 0.395025 | 30 | 25 | 20 | 27 | 22.71 |
| 5–499 | 0.084698 | 0.177688 | 75 | 51 | 45 | 57 | 49.26 |

The fixed-margin baseline is the expected count under random pairing with the observed sign totals held fixed. The sign-indicator correlations are \(0.250640,\ 0.230089,\ 0.211702\), respectively. The RMS pairs \((W_{p,\rm hi},W_{p,0})\) are \((0.475954,0.400050)\), \((0.146427,0.190810)\), and \((0.365938,0.322810)\), respectively. Ordinary least-squares slopes of \(\log|W_p|\) against \(\log p\) are \(-0.5893\) in 5–250, \(-0.2622\) in 251–499, \(-0.5875\) in the full sample, \(-0.3658\) in 101–499, and \(-0.0850\) in 307–499. The slopes and signed correlations vary with the window. These are descriptive measurements. The uniform decay in Theorem 1 comes from the proof, and the centered difference \(\Delta_p\) still requires a separate arithmetic estimate.

| \(p\) | \(W_p\) | \(\mathcal R_p\) | \(W_p/\mathcal R_p\) |
|---:|---:|---:|---:|
| 5 | 0.385388 | -9.777517 | -0.039416 |
| 7 | -1.079701 | -9.589860 | 0.112588 |
| 11 | -0.714886 | -5.299551 | 0.134896 |
| 23 | 1.133954 | -0.093846 | -12.083177 |
| 37 | 1.982123 | -0.083314 | -23.790961 |
| 97 | 0.677389 | 0.739802 | 0.915635 |
| 101 | 1.101627 | 13.528823 | 0.081428 |
| 199 | 0.028137 | -47.931872 | -0.000587 |
| 211 | 0.326846 | 40.046586 | 0.008162 |
| 241 | 0.393693 | 37.499894 | 0.010499 |
| 251 | 0.511141 | 61.970632 | 0.008248 |
| 257 | 0.512520 | 57.668723 | 0.008887 |
| 307 | -0.056501 | 19.848412 | -0.002847 |
| 401 | 0.249383 | -76.068948 | -0.003278 |
| 491 | 0.061747 | -226.560507 | -0.000273 |
| 499 | 0.235817 | 7.961701 | 0.029619 |

The large absolute ratios at \(p=23\) and \(p=37\) reflect the small denominators shown in the table.

## Appendix A. Lean 4.36.0 certificate blueprint

The intended pins are Lean \(\texttt{leanprover/lean4:v4.36.0}\) and Mathlib \(\texttt{v4.36.0}\). Mathlib's tagged toolchain file records that compiler version. The declarations below specify theorem interfaces and a proof order. This appendix is a blueprint for a future checked Lean implementation. [Lean release][Lean] · [Mathlib toolchain][Mathlib]

### A.1. Finite objects and normalization

Use \(\texttt{ZMod (p ^ 2)}\) and \(\texttt{ZMod p}\), with \(\texttt{Fact (Nat.Prime p)}\) and a separate oddness hypothesis. Model \(I\) by a subtype of \(\texttt{Fin (2 * p)}\) with predicates for positivity, oddness and nondivisibility by \(p\). Keep its integer representative until the map to \(\texttt{ZMod (p ^ 2)}\) is required. Use \(\texttt{EuclideanSpace}\) over \(\mathbb C\) for counting-measure \(\ell^2\) and continuous linear maps or finite matrices for operators. Give \(\Pi_0\) a matrix definition by \(\Pi_0(M,L)=p^{-1}\mathbf1_{\bar M=\bar L}\), and prove idempotence and self-adjointness before using the orthogonal decomposition. Use a short inclusion \(J_o:\mathcal H_o\to\mathcal H\) and write \(\operatorname{comp}_o(A)=J_o^*AJ_o\). This fixes the types of statements involving the short and ambient identity operators.

Use the canonical additive character \(e_d\) or an abstract primitive \(d\)-th root of unity with the geometric-sum lemma. The orbit fiber calculation, \(p^{-4}\) Fourier normalization and stationary phase are the preceding finite certificate inputs from [Paper 14][P14], Appendix A. They can also be carried as named lemmas and checked independently. An integer certificate for concrete primes can clear denominators and reduce powers in \(\mathbb Z[X]/(\Phi_{p^2}(X))\).

### A.2. Bruhat, shear, and high-block interfaces

These mathematical signatures use Lean-oriented notation. The big-cell subtype consists exactly of matrices with \(g_{21}\in R^\times\), and its elements are coerced to \(\mathrm{SL}_2(R)\) when applying \(A_g\). Norm inequalities are real-valued.

~~~text
BruhatBigCell p := {g : SL₂ R // IsUnit (lowerLeft g)}
gₖ : Rˣ → BruhatBigCell p
bigCellCombination (c : BruhatBigCell p → ℂ) :=
  ∑ g : BruhatBigCell p, c g • A_g
shortResidueEquiv : Short p ≃ (ZMod p)ˣ
shortComp_zero : comp_o Π₀ = (1 / p) • 1
bigCellPhase : ∀ g : BruhatBigCell p, ∃ k : Rˣ, ∃ z : ℂ,
  ‖z‖ = 1 ∧ A_g = z • A_(gₖ k)
bigCellEntryNorm : ∀ g : BruhatBigCell p, ∀ M L, ‖A_g M L‖ ≤ 4 / p^2
bigCellCoefficientMass : ∀ c : BruhatBigCell p → ℂ, ∀ ε₀ : ℝ,
  0 ≤ ε₀ → ε₀ < 1 → ‖1 - comp_o (bigCellCombination c)‖ ≤ ε₀ →
  (1 - ε₀) * p^2 / 4 ≤ ∑ g : BruhatBigCell p, ‖c g‖
bigCellSynthesis : ∀ r₀ : ZMod p, r₀ ∉ lowPhaseImage ν →
  ∑ k : Rˣ, cosineCoeff ν r₀ k • A_(gₖ k) = p • Π₀
lowerCongruenceShear : ∀ s : (ZMod p)ˣ, A_(bar_n (p * lift s)) = Π₀
bigCellHighDiag : ∀ g : BruhatBigCell p,
  diagonal (digitFourier * (Π_hi * A_g * Π_hi) * digitFourier*) = 0
shiftedHighWitness : p ≥ 11 → ((p+4)-p)^2 = ((p+2)-p)*((p+8)-p)
shortHighDistance : ∀ c : BruhatBigCell p → ℂ, p ≥ 11 →
  (1 - 1/p)/2 ≤ ‖comp_o (Π_hi - Π_hi * bigCellCombination c * Π_hi)‖
~~~

The map \(g_k\) lands in the subtype because its lower-left entry is \(k^{-1}\). The universal quantifier in **bigCellHighDiag** is over this subtype.

For **bigCellPhase**, compute the matrix decomposition with a unit lower-left entry and use the common shell norm \(N\) at each end. For **bigCellEntryNorm**, the stationary root sets have cardinality zero or two. Test a coordinate unit vector to prove **bigCellCoefficientMass**.

For **bigCellSynthesis**, define the cosine coefficients through \((e_p(t)+e_p(-t))/2\). The image of \(z\mapsto-\nu(z+z^{-1})\) has size \((p+1)/2\) by the inversion orbits. Sum first over the \(p\) lifts of \(k\bmod p\). The lift sum vanishes on the unit branch. On the \(pR\) branch use finite Fourier orthogonality and \(j=\pm2\nu\) if and only if \(\bar M=\bar L\). This gives the whole matrix \(p\Pi_0\). For **lowerCongruenceShear**, the Fourier-conjugated kernel is supported on a common residue modulo \(p\). The tangent variables turn the remaining phase into a split product, so a one-dimensional geometric sum for each fixed value of the other variable gives \(p\).

The high witness uses the **shifted** products. The relevant phase-root squares are

\[
(2(p+4)-N)^2=(2(p+2)-N)(2(p+8)-N)=64.
\]

The unshifted products differ by \(2p\) in absolute value and are incongruent modulo \(p^2\) for the primes in this witness. Certify membership of all four slot occurrences in \(I\), equality of the two high kernel entries for every unit phase scale, and the value \(1-1/p\) of the diagonal of \(\operatorname{comp}_o(\Pi_{\rm hi})\). Two matrix-entry norm inequalities and the triangle inequality then give **shortHighDistance**.

### A.3. Fourth trace and the inverse budget

Define the balanced set of nonzero integers and its injection into \(\texttt{ZMod (p ^ 2)}\). For each square class use the subtype of units \(S_\kappa\) whose \(\kappa s^2\) belongs to the image. Certify the equivalence \(S_\kappa\to\mathbb F_p^\times\) by simple-root lifting. The map from each short square class to even functions on \(S_\kappa\) uses the factor \(2^{-1/2}\). Write \(B_\kappa(s,t)=p^{-1}e_m(-8\kappa st)\), \(L_\kappa(d)=|S_\kappa\cap(S_\kappa-d)|\), and \(F_\kappa(u)=\sum_{s\in S_\kappa}e_m(us)\).

~~~text
balancedRootsCard : |S_κ| = p - 1
balancedRootsNoNonzeroLowZeroDiff : d ≠ 0 → d mod p = 0 → L_κ(d) = 0
shortHighModel :
  ∃ U : H_o ≃ₗᵢ[ℂ] (⊕ κ, Evenℓ²(S_κ)),
    ∀ f : H_o, U (shortHighBlock f) = (⊕ κ, (1/p) • B_κ.restrictEven) (U f)
fourthTraceRe : Re (tr ((B_κ * B_κ*)^2)) =
  p⁻⁴ * ∑ d, L_κ(d) * ‖F_κ(8*κ*d)‖^2
finitePlancherel : ∑ u, ‖F_κ(u)‖^2 = p^2 * |S_κ|
shortHighFourth : (∀ κ, ∀ d ≠ 0, L_κ(d) ≤ D) →
  ‖comp_o (Π_hi * T * Π_hi)‖^4 ≤ ((p-1)^3 + p^2*(p-1)*D) / p^8
shortInverseBudget : rank D₀ < dim H_o →
  1 - D₀ = B_scalar • (L₁* * T_o * L₂) + E → ‖E‖ ≤ ε₀ →
  1 - ε₀ ≤ ‖B_scalar‖ * ‖L₁‖ * ‖T_o‖ * ‖L₂‖
~~~

The map \(U\) in **shortHighModel** is a surjective \(\mathbb C\)-linear isometry, hence a unitary equivalence that intertwines the indicated operators. For **fourthTraceRe**, put \(H=B_\kappa B_\kappa^*\). Hermitian symmetry gives \(\operatorname{tr}(H^2)=\sum_{s,t}H_{s,t}H_{t,s}=\sum_{s,t}|H_{s,t}|^2\), with the real sum embedded in \(\mathbb C\). Thus the real-valued estimate used in the certificate is
\[
\|B_\kappa\|_{\rm op}^4=\|H\|_{\rm op}^2
\le \sum_{s,t}|H_{s,t}|^2
=\operatorname{Re}\operatorname{tr}\bigl((B_\kappa B_\kappa^*)^2\bigr)\ge0.
\]
Grouping the squared entries by \(s-t\) gives **fourthTraceRe**. The \(d=0\) contribution uses \(L_\kappa(0)=p-1\) and \(F_\kappa(0)=p-1\). The inverse budget uses a unit vector in \(\ker D_0\).

The uniform operator-bound interface has two named inputs.

- **ShortBoxLatticeInput** is the uniform assertion that, for each real \(C_0,\rho>0\), the number of integer \((X,Y)\) with \(|X|,|Y|\le C_0p\) and \(X^2+\lambda^2\equiv\lambda Y\bmod p^2\) is \(O_{C_0,\rho}(p^{1/2+\rho})\), for all odd primes \(p\) and all \(\lambda\in(\mathbb Z/p^2\mathbb Z)^\times\). Lemma 2.1 proves this input in §2.3 using the [KSSZ][KSSZ] lattice method. The finite reduction \(s\mapsto(X,Y)\) then gives the overlap bound for \(L_\kappa(d)\).
- **KatzTwistedKloostermanInput** is the uniform inequality \(\big|\sum_{s\in\mathbb F_p^\times}\chi(s)e_p(-\nu(s+s^{-1}))\big|\le 2\sqrt p\), for odd primes \(p\), \(\nu\in\mathbb F_p^\times\), and even characters \(\chi\) of \(\mathbb F_p^\times\). This is the external [Katz Theorem 4.1.1][Katz] input used in §2.1. Finite convolution diagonalization and the short projection give \(\|P\Pi_0T\Pi_0P\|\le2p^{-3/2}\).

~~~text
ShortBoxLatticeInput : Prop :=
  ∀ (ρ C₀ : ℝ), 0 < ρ → 0 < C₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) (hp : OddPrime p) (λ : (ZMod (p^2))ˣ),
      (shortBoxCount p C₀ λ : ℝ) ≤ C * (p : ℝ) ^ (1/2 + ρ)
KatzTwistedKloostermanInput : Prop :=
  ∀ (p : ℕ) (hp : OddPrime p) (ν : (ZMod p)ˣ)
    (χ : (ZMod p)ˣ →* ℂˣ), χ (-1) = 1 →
    ‖∑ s : (ZMod p)ˣ, (χ s : ℂ) * e_p(-ν * (s + s⁻¹))‖ ≤ 2 * √p
shortOperatorBound (hBox : ShortBoxLatticeInput)
    (hKatz : KatzTwistedKloostermanInput) :
  ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) (hp : OddPrime p), ‖T_o(p)‖ ≤ C * (p : ℝ) ^ (-9/8 + ε)
~~~

Fourth roots and the triangle inequality give **shortOperatorBound**, and **shortInverseBudget** yields the \(p^{9/8-\varepsilon}\) recovery lower bound. The Mangoldt second-moment estimate for the arithmetic application to \(W_p\) is a separate input to that application.

### A.4. Finite additive and multiplicative detectors

Keep both integer addition and the residue comparison visible. Prove for \(M,L\in I\) that \(M+L=N\), \(M+L\equiv N\bmod p^2\), and \(M+L\equiv0\bmod p\) are equivalent. This uses evenness, \(0<M+L<4p\), and \(|M+L-N|<p^2\). For complex functions \(a_1,a_2\) on \(I\), the coefficient \(\sum_{M+L=N}a_1(M)a_2(L)\) is each of the following finite expressions:

\[
\begin{aligned}
&\frac1{p^2}\sum_{j\bmod p^2}e_{p^2}(-Nj)
\left(\sum_{M\in I} a_1(M)e_{p^2}(jM)\right)
\left(\sum_{L\in I} a_2(L)e_{p^2}(jL)\right),\\
&\frac1p\sum_{j\bmod p}
\left(\sum_{M\in I} a_1(M)e_p(jM)\right)
\left(\sum_{L\in I} a_2(L)e_p(jL)\right),\\
&\frac1{p-1}\sum_{\chi\bmod p}\chi(-1)
\left(\sum_{M\in I}a_1(M)\chi(M)\right)
\left(\sum_{L\in I}a_2(L)\overline{\chi(L)}\right).
\end{aligned}
\]

These goals reduce to the additive geometric sum and character orthogonality on \(\mathbb F_p^\times\). The third specializes to a squared modulus when the two weights are the same real function. The continuous integral on \([0,1]\) is a separate finite linearity argument using the integral of \(e(k\alpha)\).

### A.5. Analytic boundary

The finite interfaces stop at the finite Fourier and norm statements with the two named inputs in §A.3. The global proof uses self-dual measures, partial Poisson summation, the rank-one automorphic spectral theorem, cusp and Sobolev estimates for the actual seed, and orbital unfolding. The adelic spectral expansion and the Dirichlet GRH contour shift in §4 are outside the finite module. The shifted comparison uses the transfer of [Paper 10][P10]. The 93-prime calculations in §5 are reproducible checks of specific finite instances. The uniform theorems rely on the proofs in §§2–4.

## References

- **[P14]** *Paper 14. Short-Support Seesaw Compression Modulo \(p^2\)*, companion proof draft, §§2–5 and Appendix A. [Companion draft][P14]
- **[P10]** *Hyperbolic Truncation and Parity-Resolved Ratios of Dirichlet \(L\)-Functions at Prime Conductors under GRH*, Paper 10, companion proof draft, §4 and Proposition 3. [Companion draft][P10]
- **[Katz]** Nicholas M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Annals of Mathematics Studies 116, Princeton University Press, 1988, Theorem 4.1.1. [Author's copy][Katz]
- **[KSSZ]** Bryce Kerr, Ilya D. Shkredov, Igor E. Shparlinski, and Alexandru Zaharescu, *Energy bounds for modular roots and their applications*, Journal of the Institute of Mathematics of Jussieu 24 (2025), 1765–1806, §3. [Published paper][KSSZ]
- **[Kudla]** Stephen S. Kudla, *Notes on the Local Theta Correspondence*, 1996. [Author's notes][Kudla]
- **[KL]** Andrew Knightly and Charles Li, *Kuznetsov's trace formula and the Hecke eigenvalues of Maass forms*, Memoirs of the American Mathematical Society 224 (2013), no. 1055. [Preprint][KL]
- **[YZZ]** Xinyi Yuan, Shou-Wu Zhang, and Wei Zhang, *Triple product \(L\)-series and Gross–Kudla–Schoen cycles*, §2. [Authors' manuscript][YZZ]
- **[GWX]** Haozhe Gou, Victor Y. Wang, and Max Wenqiang Xu, *Landau's problems through ratios of \(L\)-functions*, arXiv:2611.18825v1, §3. [Preprint][GWX]

[P14]: PAPER14_MOD_P2_SEESAW_CONTRACTION_DRAFT.md
[P10]: PAPER10_DIRICHLET_RATIOS_HYPERBOLIC_DRAFT.md
[Katz]: https://web.math.princeton.edu/~nmk/Katz-GKM.pdf#page=29
[KSSZ]: https://doi.org/10.1017/S1474748023000397
[Kudla]: https://www.math.toronto.edu/~skudla/castle.pdf
[KL]: https://arxiv.org/abs/1202.0189
[YZZ]: https://web.math.princeton.edu/~shouwu/publications/triple2020.pdf
[GWX]: https://arxiv.org/html/2611.18825v1#S3
[Lean]: https://github.com/leanprover/lean4/releases/tag/v4.36.0
[Mathlib]: https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.36.0/lean-toolchain
