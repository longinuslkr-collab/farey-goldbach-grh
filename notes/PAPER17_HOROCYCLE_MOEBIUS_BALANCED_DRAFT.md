# Fixed-twist Möbius cancellation and bilinear estimates for a balanced exponential kernel

**Paper 17 · English proof draft for independent review**

## Abstract

Let \(q\) be an odd prime, let \(M=\sqrt q\), and let \(K(t)=\sum_{m,y}W_1(m/M)W_2(y/M)e(tmy/q)\), with fixed smooth weights supported on \([1,2]\). We prove \(\left|\sum_{d\asymp q}\mu(d)K(d)\right|\ll q^{3/2}/\log q\) unconditionally at the fixed twist \(h=1\), with the same bound for the major-arc-stripped kernel. The proof stratifies the sum by its highest occupied prime block and retains the same Selberg square in both factors of Cauchy–Schwarz. For arbitrary bounded bilinear coefficients we give a power saving when the short factor has size \(q^\gamma\) with \(0<\gamma<25/167\), using Kuznetsov at a level fixed within each modulus sum. The maximal saving is \(25/462\) before the arbitrary \(\varepsilon\)-loss. We also give a long smooth-factor comparison, quantitative horocycle sampling against bounded multiplicative functions with a moving twist, and unconditional one-prime and two-prime upper bounds for the absolute kernel. A power saving for the full Möbius sum and a pointwise lower bound of order \(q/(\log q)^2\) for the number of prime pairs summing to \(2q\) remain open.

## 1. Introduction and main results

Write \(e(x)=\exp(2\pi i x)\), \(e_q(x)=e(x/q)\), and \(\widehat W(\xi)=\int W(v)e(-v\xi)\,dv\). Throughout \(q\) is an odd prime tending to infinity, \(M=\sqrt q\), and \(W_1,W_2\in C_c^\infty(\mathbb R)\) have support in \([1,2]\). The weights may be complex. Fix \(I_q=[c_1q,c_2q]\) with \(0<c_1<c_2\). We take integer points in interval sums. Constants may depend on fixed profiles and interval endpoints. A bound with \(q^\varepsilon\) holds for every \(\varepsilon>0\), with a corresponding constant. Define
$$
K(t)=\sum_{m,y\ge1}W_1(m/M)W_2(y/M)e_q(tmy),\qquad
S_\mu(q)=\sum_{d\in I_q}\mu(d)K(d).
$$
Fix \(0<\vartheta<1/2\), set \(D_{\rm maj}=q^{1/2-\vartheta}\), and choose a fixed smooth \(0\le\omega_{\rm maj}\le1\) equal to one on \([0,1]\) and zero on \([5/4,\infty)\). Put
$$
\begin{aligned}
F_{\rm maj}(v)&=\iint W_1(x)W_2(y)e(vxy)\,dx\,dy,\\
K_{\rm maj}(t)&=q\sum_{r\ge1}\frac{\omega_{\rm maj}(r/D_{\rm maj})}{r}
  \sum_{\substack{j\in\mathbb Z\\(j,r)=1}}F_{\rm maj}(t-qj/r),\\
J(t)&=K(t)-K_{\rm maj}(t).
\end{aligned}
$$
This is the rational zero-mode subtraction in Paper 16, *Major-arc stripping and averaged Schatten bounds for a balanced exponential kernel*, §1 and §§2.4–2.5. The repository draft and version consulted are identified below. The parameter \(D_{\rm maj}\) is separate from the dyadic lengths in the bilinear proof.

**Theorem 1 (full fixed-twist Möbius sum).** Unconditionally,
$$
|S_\mu(q)|\ll \frac{q^{3/2}}{\log q},\qquad
\left|\sum_{d\in I_q}\mu(d)J(d)\right|\ll\frac{q^{3/2}}{\log q}.
\tag{1.1}
$$

**Theorem 2 (fixed-twist bilinear ranges).** Suppose \(AB\asymp q\), \(B=q^\gamma\), and \(\alpha_a,\beta_b\) are bounded sequences supported on fixed positive proportional intervals at scales \(A,B\). Let \(S_{\rm II}(A,B)=\sum_{a,b}\alpha_a\beta_bK(ab)\). For \(0<\gamma<25/167\), put \(\theta=7/64\). Then
$$
|S_{\rm II}(A,B)|
\ll_\varepsilon \|\alpha\|_\infty\|\beta\|_\infty q^\varepsilon
 \left(q^{3/2}B^{-1/2}
 +q^{5/4+\theta/2}B^{5/4+\theta/2}
 +q^{5/4}B^{5/4}+q^{5/4}B\right).
\tag{1.2}
$$
The saving before the \(\varepsilon\)-loss is
$$
\Delta(\gamma)=\min\{\gamma/2,(25-167\gamma)/128\}.
\tag{1.3}
$$
Its maximum is \(25/462\), attained at \(\gamma=25/231\). At \(\gamma=1/8\) the saving is \(33/1024\). The short-factor estimate also holds with a sharp proportional cutoff on \(ab\), with an arbitrarily small additional exponent loss. Replacing \(K\) by \(J\) adds \(O_\varepsilon(\|\alpha\|_\infty\|\beta\|_\infty q^{3/2-\vartheta+\varepsilon})\).

If \(1/2<\gamma\le1\) and the entire long-factor weight is \(\beta_b=U(b/B)\) for a fixed smooth compactly supported \(U\), then
$$
|S_{\rm II}(A,B)|\ll_{\varepsilon,U}\|\alpha\|_\infty q^{2-\gamma+\varepsilon}.
\tag{1.4}
$$
The bound (1.4) holds for either kernel. Its smoothness hypothesis is on the entire \(b\)-weight.

**Theorem 3 (moving horocycles and absolute prime weights).** Let \(X=\mathrm{SL}_2(\mathbb R)/\mathrm{SL}_2(\mathbb Z)\), let \(\mathcal S\phi\) be the Siegel transform, and let \(g_{t,q}=\left(\begin{smallmatrix}M^{-1}&0\\tM^{-1}&M\end{smallmatrix}\right)\).

(a) There is an absolute \(\xi>0\) such that for each fixed \(\phi\in\mathcal S(\mathbb R^2)\) and each multiplicative \(f\) with \(|f|\le1\), allowed to depend on \(q\),
$$
\sup_{\substack{h\in\mathbb Z\\1\le h\le q^\xi}}
\left|\sum_{d\in I_q}f(d)
 \left(\mathcal S\phi(g_{hd,q}\Gamma)-\int_{\mathbb R^2}\phi\right)\right|
 \ll_{\phi,c_1,c_2}\frac q{\log q}.
\tag{1.5}
$$
For either \(\epsilon=\pm1\), the sum of \(\mathcal S\phi\) over \(d\in I_q\) with \(\lambda_{\rm L}(d)=\epsilon\), where \(\lambda_{\rm L}\) is Liouville's function, equals the cardinality of that class times \(\int\phi\), with error \(O_{\phi,c_1,c_2}(q/\log q)\) uniformly in the same \(h\)-range.

(b) With \(\Lambda\) the von Mangoldt function,
$$
\sum_{d\in I_q}\Lambda(d)|K(d)|\ll q^{3/2},\qquad
\sum_{0<d<2q}\Lambda(d)\Lambda(2q-d)|K(d)|\ll q^{3/2}.
\tag{1.6}
$$
Section 2 establishes the lattice and sampling estimates. Section 3 proves Theorem 1 and Theorem 3(a). Section 4 proves the bilinear estimates and gives the Heath–Brown and smooth-part consequences. Section 5 gives the GRH comparison, the exact local \(2/1\) correspondence and the remaining open problems. Section 6 proves (1.6). Appendix A specifies the finite Lean 4.36.0 certificate interfaces.

## 2. Lattices, Hecke correspondences and short-arc sampling

### 2.1. Siegel transform and compactly supported centering

Let \(G=\mathrm{SL}_2(\mathbb R)\), \(\Gamma=\mathrm{SL}_2(\mathbb Z)\), and \(X=G/\Gamma\), with Haar probability \(\mu_X\). We identify \(x\Gamma\) with \(x\mathbb Z^2\). For a Schwartz function \(\phi\) set
$$
\mathcal S\phi(\mathcal L)=\sum_{v\in\mathcal L\setminus\{0\}}\phi(v),\qquad
g_{t,q}=\begin{pmatrix}M^{-1}&0\\tM^{-1}&M\end{pmatrix},\qquad
F=\mathcal S\bigl((u,v)\mapsto W_2(u)\widehat W_1(-v)\bigr).
$$
For each \(y\), Poisson summation in \(m\) gives
$$
\sum_m W_1(m/M)e_q(tmy)
  =M\sum_{\ell\in\mathbb Z}\widehat W_1\!\left(M(\ell-ty/q)\right).
$$
With \(r=ty-q\ell\) the Fourier argument is \(-r/M\), and the lattice points of \(g_{t,q}\mathbb Z^2\) are \((y,ty+qj)/M\). The \(y\)-weight omits the origin and all nonpositive \(y\). Thus
$$
K(t)=M F(g_{t,q}\Gamma).
\tag{2.1}
$$

Siegel's mean value theorem for Haar probability gives
$$
\int_X F\,d\mu_X
=\iint_{\mathbb R^2}W_2(u)\widehat W_1(-v)\,du\,dv
=\left(\int W_2\right)W_1(0)=0.
\tag{2.2}
$$
The theorem applies to the Schwartz test by absolute integrability and approximation. It also gives \(\mu_X\{\lambda\le u\}\ll u^2\) for the shortest nonzero Euclidean vector length \(\lambda\), by applying it to a ball and bounding the indicator of a hit by the lattice count. The complete discrete sum of \(F(g_{t,q}\Gamma)\) vanishes for \(q\ge5\) by additive orthogonality, since \(0<m,y<q\) on the support. Equation (2.2) establishes the Haar mean separately. [Siegel, *A Mean Value Theorem in Geometry of Numbers*](https://www.jstor.org/stable/1969027)

Put \(\lambda_t=\lambda(g_{t,q}\mathbb Z^2)\). Every nonzero lattice point has length at least \(M^{-1}\). If \(M^{-1}\le u\le1\) and \(\lambda_t\le u\), the corresponding integer pair \((y,r)\) satisfies \(|y|,|r|\le Mu\), and \(y=0\) is impossible since then a nonzero \(r\) has \(|r|\ge q\). The remaining \(y\)'s are invertible modulo \(q\), and the pair determines \(t\) by \(r\equiv ty\bmod q\). The number of such pairs is \(O(qu^2)\). Thus
$$
\#\{t\bmod q:\lambda_t\le u\}\ll qu^2,\qquad M^{-1}\le u\le1.
\tag{2.3}
$$

A shortest primitive vector of a unimodular lattice extends to a lattice basis. The parallel lines of lattice points in its direction are spaced by \(\lambda^{-1}\), and points on each line are spaced by \(\lambda\). There are \(O((1+R\lambda)(1+R/\lambda))\) lattice points in a ball of radius \(R\). For \(R\ge1\), \(\lambda\ll1\) by Minkowski's theorem. Dyadic summation against Schwartz decay therefore bounds \(|F|\) by \(O(1+\lambda^{-1})\). We use Lie derivatives \(\partial_Z f(x)=(d/dt)_{t=0}f(\exp(tZ)x)\), for a fixed real basis \(Z\). Each derivative of a Siegel transform is the transform of a derivative obtained by differentiating the vector argument. These are Schwartz tests and obey the same bound, with constants depending on derivative order. The argument also justifies smoothness by locally uniform convergence.

Choose a nonnegative radial \(\phi_0\in C_c^\infty(\mathbb R^2)\) equal to one on the unit ball. The smooth height \(\mathcal H=1+\mathcal S\phi_0\) satisfies \(\mathcal H\asymp 1+\lambda^{-1}\). For the lower bound, count the multiples of a shortest vector in the unit ball. Fix a smooth cutoff \(\chi\) with values in \([0,1]\), equal to one on \([0,1]\) and zero on \([2,\infty)\), and set \(\chi_T=\chi(\mathcal H/T)\). Mahler compactness implies compact support for \(\chi_T\). Fix a nonnegative \(\psi\in C_c^\infty(X)\) of integral one, and put
$$
c_T=\int_X \chi_T F\,d\mu_X,\qquad G_T=\chi_T F-c_T\psi .
$$
For \(T\) larger than a fixed constant, (2.2) and the Haar tail imply \(|c_T|\ll T^{-1}\) by integrating the tail of \(1+\lambda^{-1}\) above a constant multiple of \(T\). Applying (2.3) to the discrete tail gives
$$
\int_X G_T\,d\mu_X=0,\qquad G_T\in C_c^\infty(X),\qquad
\|G_T\|_\infty\ll T,\qquad
\sum_{t\bmod q}|F(g_{t,q}\Gamma)-G_T(g_{t,q}\Gamma)|\ll q/T .
\tag{2.4}
$$
Indeed the tail estimate is \(O(q/u^2)\) for heights exceeding \(u\gg1\), and it vanishes for \(u\) above a constant times \(M\). The centering term contributes \(O(q/T)\). Also \(\|G_T\|_1\ll1\) by the integrable Haar tail. All fixed-order sup derivative norms of \(G_T\) are polynomial in \(T\). For example, each derivative of \(\mathcal H\) is \(O(\mathcal H)\) and differentiating \(\chi(\mathcal H/T)\) restricts its nonconstant factors to \(\mathcal H\asymp T\).

### 2.2. The common cover and the Haar pairing

For \(b>0\), set \(D_b=\operatorname{diag}(b^{-1/2},b^{1/2})\). Direct multiplication gives \(D_b g_{t,q}D_b^{-1}=g_{bt,q}\). For distinct primes \(p,r\), put \(N=pr\) and
$$
\Lambda=\Gamma^0(N)=\{\gamma\in\Gamma:\ N\mid\gamma_{12}\}.
$$
The common condition \(D_p\gamma D_p^{-1}\in\Gamma\), \(D_r\gamma D_r^{-1}\in\Gamma\) is exactly \(\gamma\in\Lambda\), since the upper-right entry is divided by \(p\) or \(r\), respectively. Also \(g_{t+q,q}=g_{t,q}u_1^-\), where \(u_1^-=\begin{pmatrix}1&0\\1&1\end{pmatrix}\in\Lambda\). Thus the observable
$$
\mathcal F_{p,r}(x\Lambda)
=G_T(D_pxD_p^{-1}\Gamma)\overline{G_T(D_rxD_r^{-1}\Gamma)}
$$
is well defined and is \(q\)-periodic on the sampled orbit.

Set \(a=D_pD_r^{-1}=(pr)^{-1/2}\operatorname{diag}(r,p)\) and change variables to \(z=D_pxD_p^{-1}\). The resulting subgroup and second argument are
$$
\Lambda'=D_p\Lambda D_p^{-1}
=\{\gamma\in\Gamma:r\mid\gamma_{12},\ p\mid\gamma_{21}\}
=\Gamma\cap a\Gamma a^{-1},\qquad
D_rxD_r^{-1}=a^{-1}za .
$$
Haar probability is preserved under this change. The fiber over \(z\Gamma\) of the cover \(G/\Lambda'\to X\) consists of \(z\gamma\Lambda'\), \(\gamma\Lambda'\in\Gamma/\Lambda'\). Hence the probability Haar integral of \(\mathcal F_{p,r}\) is exactly
$$
\int_X G_T(z\Gamma)
    \overline{T_{pr}(G_T\circ L_{a^{-1}})(z\Gamma)}\,d\mu_X(z\Gamma),
\qquad
T_{pr}f(z\Gamma)=\frac{1}{[\Gamma:\Lambda']}
        \sum_{\gamma\Lambda'\in\Gamma/\Lambda'} f(z\gamma a\Gamma).
\tag{2.5}
$$
The left translation \(L_{a^{-1}}\) preserves Haar, the mean and the \(L^2\) norm. The primitive integer representative \(\operatorname{diag}(r,p)\) has determinant \(pr\) and Smith invariants \((1,pr)\). The index is \((p+1)(r+1)\), since modulo each prime the subgroup fixes a line and the reduction map onto the product is surjective. This is the averaging normalization of the Hecke correspondence.

For this normalization Kim–Sarnak gives
$$
\|T_{pr}\|_{L^2_0(X)\to L^2_0(X)}\ll (pr)^{-1/2+7/64}.
\tag{2.6}
$$
In the automorphic spectral decomposition, at each prime \(\ell\) the spherical averaging operator for the primitive determinant-\(\ell\) class has eigenvalue \(\sqrt\ell(\alpha_\ell+\beta_\ell)/(\ell+1)\), where \(\alpha_\ell,\beta_\ell\) are the normalized Satake parameters. On the cuspidal spectrum these parameters have modulus at most \(\ell^{7/64}\). On the continuous spectrum they have modulus one, and the residual constant is removed by \(L^2_0\). Multiplication of the two local eigenvalues gives (2.6). The spherical qualification is imposed at the finite places. The same scalar acts on all real \(K\)-types of each representation. The weaker \(O((pr)^{-1/4})\) also follows from the rank-one argument of Clozel–Oh–Ullmo, using the \(\mathrm{GL}_2\) extension in §4.7 because the determinant class \(pr\) is nonsquare. The local spherical function at a distance-one step is \(2\sqrt\ell/(\ell+1)\), to which the rank-one bound applies the square root. Equations (2.4)–(2.6) in particular give
$$
\left|\int_{G/\Lambda}\mathcal F_{p,r}\right|\ll T^2(pr)^{-1/4}.
\tag{2.7}
$$
[Kim–Sarnak, Appendix 2, Proposition 2](https://doi.org/10.1090/S0894-0347-02-00410-1) · [Clozel–Oh–Ullmo, Theorem 1.1, Theorem 3.4 and §4.7](https://ullmo.ihes.fr/publications/COU-Invent.pdf)

### 2.3. Sampling on sharp intervals with growing level

Write \(u_v=\begin{pmatrix}1&v\\0&1\end{pmatrix}\), \(\mathsf a(t)=\operatorname{diag}(\sqrt t,1/\sqrt t)\), and \(P_0=\begin{pmatrix}0&1\\1&0\end{pmatrix}\). Conjugation by \(P_0\) sends \(g_{m,q}\) to \(\mathsf a(q)u_{m/q}\), and \(\Gamma^0(N)\) to \(\Gamma_0(N)\). On the positive component we identify \(G/\{\pm I\}\) with \(\mathrm{PGL}_2(\mathbb R)^+\). We use the projective principal congruence cover \(Y_N\) of Khalil–Luethi, Proposition 7.1. For squarefree odd \(N=pr\), the positive congruence subgroup has representatives in \(\Gamma\) that are scalar modulo \(p\) and modulo \(r\), hence it is contained projectively in \(\Gamma_0(N)\). Its index is \(O(N^3)\), by reduction into \(\mathrm{PGL}_2(\mathbb F_p)\times\mathrm{PGL}_2(\mathbb F_r)\). Pullback preserves the probability Haar mean on the positive component and the sup norms of Lie derivatives.

In dimension one, the proposition supplies constants \(\sigma>0\), \(c\ge1\) and an integer \(j_0\), independent of \(N\), such that for any positive integer \(L\) and suitable smooth \(\varphi\),
$$
\frac1L\sum_{j=0}^{L-1}\varphi(\mathsf a(L)u_{j/L}x)
=\int\varphi\,d\mu_{Y_N,x}
+O\!\left([\Gamma(1):\Gamma(N)]^{1/2}
 \|\varphi\|_{C^{j_0}}\max\{1,\operatorname{inj}(x)^{-c}\}L^{-\sigma}\right).
\tag{2.8}
$$
Here \(\mu_{Y_N,x}\) is Haar probability on the component of \(x\). Extend a test by zero on the other components when necessary. The proposition allows integer denominators \(L\) by taking its parameters \(p=L,m=1\). For comparison, Einsiedler–Lüthi–Shah, Proposition 5.3, treats sharp subintervals on a principal cover, with samples \(\mathsf a(n)u_{bk/n}\) for \(k\in[nv_0/b,nv_1/b]\cap\mathbb Z\), \(0\le v_0<v_1<N\) and \(v_1-v_0<1\). Its average error is written with the factor \(b^{c_1}n^{-\kappa_1}/(v_1-v_0)\) times a Sobolev norm. We use (2.8) for its explicit growing-level factor. [Khalil–Luethi, Proposition 7.1](https://arxiv.org/pdf/2101.05797#page=35) · [Einsiedler–Lüthi–Shah, Proposition 5.3](https://arxiv.org/pdf/1901.03078#page=22)

We use the following progression consequence of (2.8). Work on \(X\), or on the conjugated cover \(G/\Gamma_0(N)\) with \(N=pr\), with a test \(\Phi\) on that intermediate quotient. The unit translation \(u_1\) belongs to its lattice. Sample \(m=m_0+\ell j\), \(0\le j<J\le q\), and put \(b=h\ell\ge1\). We may first reduce \(hm_0/q\) to its representative \(t_0\in[0,1)\) on the intermediate quotient, since the change is right multiplication by an integer unipotent. Lift the resulting representatives to the projective principal cover and take
$$
x=\mathsf a(q/(bJ))u_{t_0}\Gamma(N),\qquad
\mathsf a(b)\mathsf a(J)u_{j/J}x
=\mathsf a(q)u_{t_0+bj/q}\Gamma(N).
\tag{2.9}
$$
For \(h=\ell=1\) we may also use \(x=\mathsf a(q/J)u_{m_0/q}\Gamma(N)\) when \(m_0/q\) is bounded. The representative in (2.9) and its inverse have norm product \(\ll\max(q/(bJ),bJ/q)\). A nonidentity projective integral stabilizer differs from each of \(\pm I\) by a matrix of norm \(\gg1\). Conjugating this difference and using the local product law gives \(\operatorname{inj}(x)\gg\min(q/(bJ),bJ/q)\). The translated test \(\Phi\circ L_{\mathsf a(b)}\) has the same Haar integral. Since \(\operatorname{Ad}(\mathsf a(b))\) has norm \(O(b)\) on the fixed Lie algebra basis, the order-\(j_0\) sup norm grows by at most \(O(b^{j_0})\).

If \(J\ge q^{1-\eta}\), the factor \(\max(1,\operatorname{inj}(x)^{-c})J^{-\sigma}\) is \(\ll b^c q^{-\sigma+\eta(\sigma+c)}\). For \(J<q^{1-\eta}\), bound the unnormalized discrepancy by \(2J\|\Phi\|_\infty\). Choose \(0<\eta<\sigma/(2(1+c+\sigma))\). Equation (2.8) gives, for some absolute \(0<\kappa\le1/2\) and fixed \(C\),
$$
\sum_{j=0}^{J-1}\Phi(\mathsf a(q)u_{(hm_0+bj)/q})
=J\int\Phi+O\bigl(q^{1-\kappa}b^C N^{3/2}\|\Phi\|_{C^{j_0}}\bigr).
\tag{2.10}
$$
The quotient is implicit and \(N=1\) on the base. Split any interval of length \(O(q)\) into \(O(1)\) intervals if necessary. With a single residue class modulo \(\ell\), replacing \(J\) by real interval length divided by \(\ell\) costs \(O(\|\Phi\|_\infty)\). This convention also bounds empty progressions.

For \(\mathcal F_{p,r}\) formed with height \(U\), differentiation through \(D_p,D_r\) costs only powers of \(p,r\). Support is compact on the finite cover. In ELS's weighted norm, the inclusion \(D_p^{-1}\mathbb Z^2\supset\sqrt p\,\mathbb Z^2\) gives \(\lambda(D_pxD_p^{-1}\mathbb Z^2)\le p\lambda(x\mathbb Z^2)\), hence \(\lambda(x\mathbb Z^2)\gg(pU)^{-1}\) on the support. A reduced basis bounds the adjoint height by \(O(\lambda^{-2})\), which again gives a polynomial loss. Enlarge \(C\) to absorb all these powers and \(N^{3/2}\) for \(p,r\asymp R\). Thus for distinct \(p,r\asymp R\), a sharp interval \(I\) of length \(O(q)\), and one residue class,
$$
\begin{aligned}
&\sum_{\substack{m\in I\\m\equiv m_0\bmod\ell}}
 G_U(g_{hpm,q}\Gamma)\overline{G_U(g_{hrm,q}\Gamma)}\\
&\qquad =\frac{|I|_{\mathbb R}}{\ell}\,\mathcal C_{p,r}(U)
 +O\!\left(q^{1-\kappa}h^C\ell^C(RU)^C+U^2\right),
 \qquad |\mathcal C_{p,r}(U)|\ll U^2(pr)^{-1/4}.
\end{aligned}
\tag{2.11}
$$
Here \(\mathcal C_{p,r}(U)\) is exactly the Haar pairing (2.5) with \(G_U\). Equation (2.10) applies to any fixed-order test on the base and (2.11) uses a common main Haar pairing for every step and offset.

## 3. The stratified sieve and the Möbius estimate

### 3.1. Selberg squares with specified density

We use a finite square on a set \(\mathscr L\) of odd primes \(p\le P\). At each such prime let \(\mathcal A_p\) be a set of \(k\) forbidden residues, where \(k=1\) or \(2\). For \(v\) squarefree and supported on these primes let \(\mathcal A_v\) be the corresponding simultaneous residue conditions, with \(\mathcal A_1\) unrestricted. Set \(g(v)=\prod_{p\mid v}k/p\), \(w(v)=\prod_{p\mid v}g(p)/(1-g(p))\), with both values one at \(v=1\). For \(Q\ge1\) let \(\mathcal V\) be the corresponding squarefree \(v\le Q\), let \(\mathfrak G=\sum_{u\in\mathcal V}w(u)\), and set
$$
y_u=\mu(u)w(u)/\mathfrak G,\qquad
\lambda_v=g(v)^{-1}\sum_{\substack{u\in\mathcal V\\v\mid u}}\mu(u/v)y_u
\quad(v\in\mathcal V),\qquad
s(n)=\left(\sum_{v\in\mathcal V}\lambda_v\mathbf1_{\mathcal A_v}(n)\right)^2.
$$
Inversion gives \(y_u=\sum_{u\mid v}g(v)\lambda_v\) and \(\lambda_1=1\). Each \(n\) avoiding all forbidden residues has \(s(n)=1\). The form has mean density
$$
\delta:=\sum_{v,w'\in\mathcal V}\lambda_v\lambda_{w'}g([v,w'])
=\sum_{u\in\mathcal V}\frac{y_u^2}{w(u)}
=\mathfrak G^{-1}.
\tag{3.1}
$$
Indeed \(g([v,w'])=g(v)g(w')/g(\gcd(v,w'))\) and \(1/g(d)=\sum_{u\mid d}1/w(u)\). Also \(|\lambda_v|\le1\). By inversion its absolute value is \(w(v)/(g(v)\mathfrak G)\) times \(\sum_{j\le Q/v,\ (j,v)=1}w(j)\) over the permitted \(j\). Multiplying each such \(j\) by all divisors of \(v\) selects distinct terms of \(\mathfrak G\), since \((j,v)=1\). The factor gained is \(\sum_{e\mid v}w(e)=w(v)/g(v)\).

Set \(P=q^\beta\), \(Q=q^\rho\). In the full weight \(\prod_{p\in\mathscr L}(1-g(p))^{-1}\), normalized as a probability distribution on products of these primes, prime \(p\) occurs with probability \(g(p)\). Fix an absolute \(C_0>0\) such that \(\sum_{p\le P}(\log p)/p\le C_0\log P\) for every \(P\ge2\). Then \(\mathbb E\log u\le kC_0\log P\). With \(4C_0\beta<\rho\), Markov's inequality bounds the discarded probability by \(kC_0\beta/\rho<1/2\) for \(k=1,2\). This holds uniformly over the prime sets below. If \(k=1\) and \(\mathscr L=\{p:2R\le p\le P\}\), Mertens' theorem gives
$$
\delta_R\ll L_R,\qquad L_R=\min(1,\log(2R)/\log P).
\tag{3.2}
$$
An empty prime set has square and density one. For \(\mathscr L=\{p:3\le p\le P\}\) and \(k=1,2\), one has \(\delta\ll_k(\log P)^{-k}\), since \(\prod(1-k/p)\asymp_k\prod(1-1/p)^k\) over odd primes. The constant-factor comparison for \(k=2\) follows by summing \(O(p^{-2})\) logarithmic differences.

### 3.2. Height switch and Ramaré decomposition on an occupied block

We prove (1.5) first. Set \(F_0=\mathcal S\phi-\int\phi\). Apply the compact centering of §2.1 to \(F_0\), whose Haar mean is zero by Siegel's formula. Subtracting the constant preserves the same growth and derivative bounds, so (2.4) applies with \(F_0\). Choose a fixed \(T_0\) large enough for the cutoff estimates and the support of \(\psi\), and put
$$
T=T_0(2P)^{1/8},\qquad U_R=T_0R^{1/8}.
$$
Choose the absolute parameters \(\rho,\beta>0\), with \(4C_0\beta<\rho\) as in §3.1, so that \(C\ge2\) in (2.10)–(2.11) and
$$
 (9C/8+2)\beta+(2C+2)\rho<\kappa/2.
\tag{3.3}
$$
The order of derivative bounds and all exponents here are independent of \(\phi\), and its seminorms enter the implied constants. Take \(0<\xi<\min(1,\kappa/(4C))\). As \(t=hd\bmod q\) permutes residues for each permitted \(h\), replacement of \(F_0(g_{hd,q}\Gamma)\) by \(G_T(g_{hd,q}\Gamma)\) in the full sum costs \(O(q/T)\).

Use dyadic \(R=2,4,8,\ldots\) with \(R\le P\). Define \(\mathcal P_R=[R,2R)\cap[3,P]\cap\{\text{primes}\}\), \(\Pi_R=\prod_{2R\le p\le P}p\), and \(\omega_R(d)=\#\{p\in\mathcal P_R:p\mid d\}\). The stratum for \(R\) is \(\omega_R(d)>0\) and \((d,\Pi_R)=1\). The remaining integers avoid all odd primes up to \(P\). For the stratum use the \(k=1\) Selberg square \(s_R\) of §3.1 on the upper primes, with forbidden residue \(0\).

In the exact stratum insert \(1=\sum_{p\in\mathcal P_R,\ p\mid d}1/\omega_R(d)\). At this stage every \(d=pm\) contributes with coefficient \(f(pm)/\omega_R(pm)\), including \(p\mid m\). We first change from \(G_T\) to \(G_{U_R}\). A smooth nonnegative envelope for the difference is a cutoff supported where \(U_R/2\le\mathcal H\le4T\), equal to one on \(U_R\le\mathcal H\le2T\), times \(\sqrt{1+|F_0|^2}\), plus \(O(U_R^{-1})\psi\) with a sufficiently large positive coefficient. Indeed the first part dominates the difference of the height cutoffs, and the second dominates the difference of the centering constants. Haar integration of the cusp tail gives \(O(U_R^{-1})\), and each required derivative is \(O(T^C)\) after increasing the fixed exponent before choosing the parameters. Because the weights \(1/\omega_R(d)\) sum to one, the total cost is bounded by the envelope summed on \((d,\Pi_R)=1\). Majorize that condition by \(s_R(d)\), expand the square, and apply (2.10) with step \(h[v,w']\). By (3.1)–(3.2) the cost is
$$
O\!\left(qL_R/U_R+q^{1-\kappa}h^C T^C Q^{2C+2}\right).
\tag{3.4}
$$

For \(p\nmid m\), the new coefficient is \(f(p)f(m)/(1+\omega_R(m))\) by multiplicativity. Removing the old \(p\mid m\) terms and extending the new coefficient over those same terms costs at most
$$
\ll U_R\sum_{p\in\mathcal P_R}
      \sum_{\substack{pm\in I_q\\p\mid m}}s_R(m)
\ll U_R\bigl(qL_R/R+RQ^2\bigr).
\tag{3.5}
$$
In fact \(p\) is coprime to each \([v,w']\) in the square. The modulus is \(p[v,w']\) and counting multiples in \(I_q/p\) gives main term \(|I_q|_{\mathbb R}\delta_R/p^2\) and error \(O(Q^2)\) per prime. Summing \(\sum_{p\in\mathcal P_R}p^{-2}\ll1/R\) proves (3.5). For general \(f\), the coefficient with \(p\mid m\) in the exact decomposition can be nonzero, which is why (3.4) precedes (3.5). For Möbius the coefficient of the separated sum is \(-\mu(m)/(1+\omega_R(m))\) when \(p\nmid m\).

### 3.3. The common square in the two factors

Let \(\mathfrak B_R\) be the separated sum after (3.4)–(3.5). The outside coefficient is \(f(m)/(1+\omega_R(m))\), the inside coefficients are \(f(p)\), and \(m\) is restricted by \((m,\Pi_R)=1\). On this restriction \(s_R(m)=1\). After Cauchy–Schwarz the two nonnegative sums can both be enlarged with the **same** square.
$$
|\mathfrak B_R|^2\le
\left(\sum_{m\in I_R}s_R(m)\right)
\left(\sum_m s_R(m)
 \left|\sum_{\substack{p\in\mathcal P_R\\pm\in I_q}}
           f(p)G_{U_R}(g_{hpm,q}\Gamma)\right|^2\right),
\tag{3.6}
$$
where \(I_R\) is a fixed interval covering all \(m\) in the block, of length \(O(q/R)\). Its square mass is \(O(qL_R/R+Q^2)\) by counting multiples and (3.1). The diagonal part of the second factor is \(O(q L_R U_R^2+RQ^2U_R^2)\). For \(p\ne r\), expand \(s_R\) and apply (2.11) to \(I_q/p\cap I_q/r\) with \(\ell=[v,w']\). The Haar pairing is independent of \(\ell\). Thus summing the main terms over \(v,w'\) gives exactly the factor \(\delta_R=\sum\lambda_v\lambda_{w'}/[v,w']\), before taking absolute values of the resulting pair contributions. Over all pairs, the Haar terms are
$$
O(R^2\,(q/R)\,L_R U_R^2 R^{-1/2})=O(qL_R U_R^2 R^{1/2}).
$$
The error in this second factor is \(O(q^{1-\kappa}h^C Q^{2C+2} R^{C+2}U_R^C)\), including the rounding term from (2.11). This is where keeping the same square on both sides supplies one full \(L_R\) after taking square roots.

By (3.3), \(Q^2\ll qL_R/R\) for large \(q\), since \(L_R\gg1/\log P\) and \(2\rho+\beta<1\). This absorbs the counting error in the first factor and the analogous diagonal error. The second-factor sampling error is \(O(q^{1-\kappa/4})\), using \(U_R\asymp R^{1/8}\), \(R\le P\) and \(h^C\le q^{C\xi}\). Equations (3.3)–(3.6) give
$$
|\mathfrak B_R|\ll qL_R R^{-1/8}
       +q^{1-\kappa/8}\sqrt{L_R/R}.
\tag{3.7}
$$
The other power errors in (3.4)–(3.5) are also \(O(q^{1-\kappa/4})\) per block. The main costs in (3.4), (3.5), (3.7) are respectively \(O(qL_R R^{-1/8})\), \(O(qL_R R^{-7/8})\) and \(O(qL_R R^{-1/8})\). For any fixed \(a>0\), \(\sum_R L_RR^{-a}\ll_a1/\log P\), by bounding \(L_R\) by \(\log(2R)/\log P\) and summing on the dyadic sequence. All power errors remain negligible after summing \(O(\log q)\) blocks.

For the remaining integers, let \(H_T=\chi(\mathcal H/(2T))\sqrt{1+|G_T|^2}\). It is smooth, nonnegative, compactly supported, majorizes \(|G_T|\), and has Haar integral \(O(1)\) by the integrable cusp tail. Its fixed-order norms are \(O(T^C)\). Use the \(k=1\) square on all odd primes up to \(P\) and (2.10) on each modulus \([v,w']\). Its density is \(O(1/\log P)\), so the remaining contribution is \(O(q/\log P+q^{1-\kappa}h^C T^C Q^{2C+2})\). This set includes powers of two and primes above \(P\). The discarded \(O(q/T)\) and the sampling error are \(O(q/\log q)\). Together these estimates prove (1.5), uniformly in the entire stated family. Applying it to \(1\) and \(\lambda_{\rm L}\) and using \(\mathbf1_{\lambda_{\rm L}=\pm1}=(1\pm\lambda_{\rm L})/2\) gives the Liouville assertion. Taking \(h=1\), \(f=\mu\), and \(\phi(u,v)=W_2(u)\widehat W_1(-v)\) in (2.1)–(2.2) proves the first estimate of (1.1).

### 3.4. Unconditional transfer to the stripped kernel

To transfer, \(F_{\rm maj}\) is Schwartz by differentiating under the integral and integrating by parts in a coordinate in which the phase derivative is bounded below by a constant multiple of \(|v|\). For each \(r\), split \(j=j_0+rk\) with \(j_0\bmod r\) reduced. As \(t\) runs through representatives modulo \(q\) and \(k\) runs through the integers, \(t-qk\) runs once through \(\mathbb Z\). For each \(j_0\),
$$
\sum_{t\bmod q}\sum_{k\in\mathbb Z}|F_{\rm maj}(t-qj_0/r-qk)|
 =\sum_{n\in\mathbb Z}|F_{\rm maj}(n-qj_0/r)|\ll1
$$
uniformly in the shift. Therefore
$$
\sum_{t\bmod q}|K_{\rm maj}(t)|
\ll q\sum_{r\le5D_{\rm maj}/4}\frac{\varphi(r)}r\ll qD_{\rm maj} .
\tag{3.8}
$$
Each residue occurs \(O(1)\) times in \(I_q\). Hence the Möbius transfer error is \(O(qD_{\rm maj})=O(q^{3/2-\vartheta})\), including the zero residue. For bilinear coefficients, the product \(ab\) lies in a fixed proportional interval at scale \(q\), and for each integer product its multiplicity is at most its divisor count \(O_\varepsilon(q^\varepsilon)\). Thus the bilinear transfer error is \(O_\varepsilon(\|\alpha\|_\infty\|\beta\|_\infty q^\varepsilon qD_{\rm maj})\). This proves the asserted short-factor transfer and the second part of (1.1).

For the long smooth factor we will use the exact additive expansion of \(J\). Set
$$
\rho_0(v)=\int W_1(x)W_2(v/x)\,\frac{dx}{x}.
$$
It is smooth and supported on \([1,4]\), and \(F_{\rm maj}(t)=\int\rho_0(v)e(tv)\,dv\). The Fourier coefficient at frequency \(n/q\) of \(\sum_{k\in\mathbb Z}F_{\rm maj}(t-qj_0/r-qk)\) is \(q^{-1}\rho_0(n/q)e(-nj_0/r)\), by unfolding the period integral. If \(c_r(n)=\sum_{j_0\bmod r,\ (j_0,r)=1}e(nj_0/r)\), summing over reduced residues gives the same value for either sign. It follows that \(K_{\rm maj}\) has the finite expansion
$$
K_{\rm maj}(t)=\sum_{q\le n\le4q}\rho_0(n/q)
  \left(\sum_{r\ge1}\frac{\omega_{\rm maj}(r/D_{\rm maj})c_r(n)}r\right)e_q(tn).
\tag{3.9}
$$
The identity \(c_r(n)=\sum_{u\mid(r,n)}u\mu(r/u)\) follows by inserting \(\sum_{d\mid(j_0,r)}\mu(d)\) into the defining sum. The absolute size of the parenthesis in (3.9) is consequently at most
\(\sum_{u\mid n}\sum_{v\le 5D_{\rm maj}/(4u)}v^{-1}\ll\tau(n)\log(2D_{\rm maj})\).
The coefficient of \(K\) at the same integer \(n\) is \(\sum_{my=n}W_1(m/M)W_2(y/M)\). Both are \(O_\varepsilon(q^\varepsilon)\). Thus each of \(K,J\) has an expansion
$$
L(t)=\sum_{q\le n\le4q} f_L(n)e_q(tn),\qquad |f_L(n)|\ll_\varepsilon q^\varepsilon .
\tag{3.10}
$$
The interval in (3.10) indexes integer frequencies prior to reduction modulo \(q\).

## 4. Short-factor bilinear cancellation and the long smooth comparison

### 4.1. Cauchy–Schwarz and two Poisson summations

By homogeneity we may normalize \(\|\beta\|_\infty\le1\). Take a fixed \(\chi_a\ge0\) smooth and compactly supported in the positive reals, with \(\chi_a\ge1\) on the rescaled \(a\)-interval. Extend the \(a\)-sum after Cauchy–Schwarz to obtain
$$
|S_{\rm II}|^2\ll A\|\alpha\|_\infty^2\mathcal E,\qquad
\mathcal E=\sum_a\chi_a(a/A)\left|\sum_b\beta_b K(ab)\right|^2.
\tag{4.1}
$$
Write \(H=BM\), \(N_i=b_i m_i\), so \(N_i\asymp H\), and let \(s=N_1y_1-N_2y_2\). In the expansion of \(\mathcal E\) the \(a\)-weight is
$$
\sum_a\chi_a(a/A)e_q(as)
=A\sum_{k\in\mathbb Z}\widehat\chi_a\!\left(A(k-s/q)\right).
\tag{4.2}
$$
For fixed \(N_1,N_2,s\), let \(g=(N_1,N_2)\), \(U=N_1/g\), \(V=N_2/g\). The equation \(N_1y_1-N_2y_2=s\) is possible only if \(g\mid s\). Write \(j=s/g\). Then \(y_1\equiv j\bar U\bmod V\) and \(y_2=(Uy_1-j)/V\). When \(V=1\) all inverse-residue phases are interpreted as \(1\). Poisson on that residue class gives the exact \(y\)-sum
$$
\frac{M}{V}\sum_{\nu\in\mathbb Z}e_V(\nu j\bar U) I_\nu(j;U,V),
\qquad
I_\nu(j;U,V)=
\int W_2(u)\overline{W_2\!\left((U/V)u-j/(VM)\right)}
       e(-\nu Mu/V)\,du .
\tag{4.3}
$$
Thus \(M/V\asymp g/B\) and \(V/M\asymp B/g\). Repeated integration by parts in \(u\), with \(U/V\asymp1\), gives \(|I_\nu|\ll_n(1+|\nu|M/V)^{-n}\) uniformly in the shift. The same bound holds for any fixed number of derivatives in the ratio \(U/V\).

We first treat the *full* \(s=0\) and \(\nu=0\) contributions using (4.2) without truncation, then subtract their intersection. On the remaining terms truncate as follows. For any fixed small \(\zeta>0\), the first Poisson sum can be restricted to
$$
s=kq+r,\qquad |k|\ll B,\qquad |r|\ll Bq^\zeta .
$$
Indeed \(|s|\ll Bq\), \(A/q\asymp B^{-1}\), and in the discarded terms the argument of \(\widehat\chi_a\) is \(\gg q^\zeta\). The sum of inverse squares of \(1+|A(k-s/q)|\) is bounded, and any additional power can be drawn from the Schwartz decay. For the second Poisson sum restrict to \(0<|\nu|\ll Bq^\zeta/g\). The excluded \(\nu\)'s have \(|\nu|M/V\gg q^\zeta\), and \(\sum_{\nu}(1+|\nu|M/V)^{-2}\ll1+V/M\). All other counts and factors are bounded by fixed powers of \(q\). Thus each tail is \(O(q^{-C})\) for any desired fixed \(C\) after taking sufficiently many derivatives. The same truncations hold if either tail is estimated before the other. In the power estimates below, \(\zeta\) and the exponents in divisor bounds are taken as sufficiently small fractions of the final \(\varepsilon\).

### 4.2. The full equality term and the frequency zero

For \(s=0\), the original equation is \(b_1m_1y_1=b_2m_2y_2\). There are \(O(BM^2)=O(Bq)\) choices for the first triple. For each first triple the number of second triples is at most \(\tau_3(b_1m_1y_1)\ll_\varepsilon q^\varepsilon\). Here \(\tau_k(n)\) is the number of representations of \(n\) as a product of \(k\) positive integers, and the divisor estimate holds for each fixed \(k\) and integers of polynomial size in \(q\). The \(a\)-sum is \(O(A)\), giving \(O_\varepsilon(q^{2+\varepsilon})\). The intersection \(s=0,\nu=0\) in (4.3) also costs at most
$$
\ll_\varepsilon Aq^\varepsilon\sum_{g\ll H}
            (H/g)^2\,g/B\ll_\varepsilon q^{2+\varepsilon}.
\tag{4.4}
$$
Indeed there are \(O((H/g)^2)\) choices for \(U,V\) and \(O_\varepsilon(q^\varepsilon)\) choices for the two factorizations of the \(N_i\)'s. The \(I_0\) integrals are bounded. This accounts for the overlap exactly once when the two contributions are combined.

For \(\nu=0\), undo (4.2) and Poisson sum in \(j\). As a function of a real variable \(z\), set \(I(z)=I_0(z;U,V)\). The change of variable \(z=M(Uu-Vv)\) gives
$$
\widehat I(\zeta)=VM\,\widehat W_2(UM\zeta)\,
                       \widehat{\overline{W_2}}(-VM\zeta).
$$
The factor \(e_q(agj)\) in the restored \(a\)-sum then gives
$$
\frac MV\sum_{j\in\mathbb Z}I(j)e_q(agj)
=q\sum_{k\in\mathbb Z}
 \widehat W_2(UM(k-ag/q))\,
 \widehat{\overline{W_2}}(-VM(k-ag/q)).
\tag{4.5}
$$
In particular the absolute kernel is bounded by
$$
\ll_n q\sum_k(1+(B/g)|ag-kq|)^{-n},
\tag{4.6}
$$
because \(UM,VM\asymp Bq/g\). The multiplier \(q\) in (4.5) is \((M/V)(VM)\). The restored \(a\)-sum still has length \(O(A)\).

Partition \(g\ll H\) into dyadic blocks \(g\asymp G_0\). We may restrict (4.6) to \(|r_0|=|ag-kq|\ll q^\zeta G_0/B\) with negligible error. A direct tail check uses the spacing \(Bq/g\gg\sqrt q\) between successive scaled \(k\)-arguments, so their inverse-square sum is uniformly bounded and an extra factor \(q^{-C}\) is available from decay. For large \(q\), the positive \(a,g\) satisfy \(a,g<q\), because \(A\asymp q/B\) and \(H=BM=o(q)\). Thus \(r_0\ne0\) by primality. A nonempty close band must have \(G_0\gg Bq^{-\zeta}\). In the band the number of possible \(k\)'s is \(O(1+G_0/B)\), since \(ag\ll qG_0/B\) and \(q^\zeta G_0/B\ll q\) for small \(\zeta\). The number of possible \(r_0\)'s is \(O(q^\zeta G_0/B)\). Their product is \(O(q^{2\zeta}(G_0/B)^2)\), using the lower bound on \(G_0\). For each \((k,r_0)\) the positive integer \(kq+r_0\) has \(O_\varepsilon(q^\varepsilon)\) ordered factorizations \(ag\). For each such \(g\) the two numerator products contribute at most \(O_\varepsilon(q^\varepsilon(H/G_0)^2)\) choices including their decompositions as \(b_i m_i\). The block cost is therefore at most
$$
\ll_\varepsilon q^{1+\varepsilon}(G_0/B)^2(H/G_0)^2
   =q^{2+\varepsilon}.
$$
The dyadic sum is absorbed by adjusting \(\varepsilon\). This proves the zero-frequency bound, with the small values of \(g/B\) included.

### 4.3. Completion and the fixed-level Kuznetsov sum

We retain \(s\nu\ne0\) in (4.3). Write \(g_i=(g,b_i)\), \(r=b_1/g_1\), \(v=b_2/g_2\), and
$$
m_1=(g/g_1)x_1,\qquad m_2=(g/g_2)x_2,\qquad
U=rx_1,\qquad V=vx_2,\qquad j=s/g .
$$
Set \(X_1=Mg_1/g\), \(V_0=BM/g\). We have \(rX_1\asymp V_0\), \(V\asymp V_0\), \(M/V_0\asymp g/B\), and \(V_0/X_1\asymp r\). Only \((r,V)=1\) can contribute, and then \((r,v)=1\). For fixed \(g,s,\nu,b_1,b_2,V\), complete \(x_1\) modulo \(V\), as in (4.3), by ordinary Poisson on each unit class. With
$$
w(x)=W_1(x/X_1)\int W_2(u)\overline{W_2((rx/V)u-j/(VM))}\,
                       e(-\nu Mu/V)\,du
$$
the result for the \(x_1\)-sum is
$$
\frac1V\sum_{\ell\in\mathbb Z}\widehat w(\ell/V)
                    S(\ell,j\nu\bar r;V),\qquad
S(a,b;c)=\sum_{x\bmod c}^{*}e_c(ax+b\bar x).
\tag{4.7}
$$
All derivatives in \(x/X_1\) on the support of \(w\) are bounded at each fixed order. In addition, integration by parts in \(u\) gives arbitrary decay in \(|\nu|M/V\), with the same derivative control. Therefore
$$
|\widehat w(\ell/V)|\ll_n X_1(1+X_1|\ell|/V)^{-n},\qquad
|\ell|\ll r q^\zeta,\quad |\nu|\ll (B/g)q^\zeta
\tag{4.8}
$$
after truncating at the indicated lengths, with an arbitrarily small fixed \(\zeta>0\). Here and below one may enlarge \(\zeta\) by a fixed factor to absorb absolute constants in the cutoffs. The discarded \(\ell\) sum is negligible using \(|S|\le V\) and a sufficiently high derivative order. For comparison, the composite-modulus Weil bound \(\lvert S(m,n;c)\rvert\le\tau(c)\sqrt c\,(m,n,c)^{1/2}\), together with (4.8), gives the elementary bound \(O_\varepsilon(q^\varepsilon\sqrt V(\nu j,V)^{1/2})\) for (4.7). Its Fourier cost is \(V^{-1}\sum_\ell |\widehat w(\ell/V)|\ll1+X_1/V\ll1\), even for \(X_1\ll V\). The ranges for \(\nu\) and the shifts are those of §4.1. [Composite-modulus Weil bound, (1.4)](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70291) We use a smooth dyadic partition on nonzero \(\ell,\nu\), with signs fixed on each block. The dyadic lengths \(D,N\ge 1/2\) satisfy \(D\ll r q^\zeta\), \(N\ll (B/g)q^\zeta\ll vq^\zeta\).

For \(\ell=0\), \(S(0,j\nu\bar r;V)\) is the Ramanujan sum \(c_V(j\nu)\). The divisor bound \(|c_V(n)|\le\sum_{d\mid(V,n)}d\) gives \(\sum_{V\asymp V_0}|c_V(j\nu)|\ll_\varepsilon V_0q^\varepsilon\) for \(j\nu\ne0\), even if we drop \(v\mid V\) and \((V,r)=1\) for this upper bound. The scalar before this sum is \(O(A M X_1/V_0^2)\), from (4.2), (4.3), (4.7) and \(\widehat w(0)\ll X_1\). After summing \(\nu\) it gives \(O_\varepsilon(q^\varepsilon A M g_1/g)\). For each \(g\) there are \(O(B^2q^\zeta/g)\) retained shifts \((k,s)\), as \(|k|\ll B\) and \(s\) lies in one class modulo \(g\) in a length \(O(Bq^\zeta)\) interval. This count uses \(g\ll Bq^\zeta\), forced by \(\nu\ne0\). Summing over \(O(B^2)\) pairs \((b_1,b_2)\), using \(g_1\le g\), and then summing \(g^{-1}\), gives the bound
$$
\mathcal E_{\ell=0}\ll_\varepsilon q^\varepsilon A M B^4\ll q^{3/2+\varepsilon}B^3.
\tag{4.9}
$$

For \(\ell\ne0\), fix \(g,b_1,b_2,s,k\) and put \(L=rv\). The \(V\)-sum runs over \(v\mid V\), \((V,r)=1\), so it has a fixed level \(L\) even though the level may vary with the fixed parameters. The cusp \(1/v\) on \(\Gamma_0(L)\) admits an Atkin–Lehner scaling. Choose integers \(b_0,d_0\) with \(r d_0-v b_0=1\) and let
$$
\sigma_{1/v}=r^{-1/2}\begin{pmatrix}r&b_0\\rv&r d_0\end{pmatrix}.
$$
The matrices of \(\Gamma_0(L)\sigma_{1/v}\) with positive lower-left entry have the form \(\left(\begin{smallmatrix}A_0\sqrt r&B_0/\sqrt r\\V\sqrt r&D_0\sqrt r\end{smallmatrix}\right)\) with \(v\mid V\) and \(r A_0D_0-B_0V=1\). Conversely such a matrix multiplied on the right by \(\sigma_{1/v}^{-1}\) is integral of determinant one with lower-left entry \(r(Vd_0-vD_0)\) divisible by \(L\). The allowed moduli are therefore \(V\sqrt r\) with \(v\mid V\), \((V,r)=1\). Width-one translations on the two sides reduce \(A_0,D_0\) modulo \(V\), with \(D_0\equiv\bar r\,\overline{A_0}\bmod V\). This proves the exact identity
$$
S_{\infty,1/v}(\ell,j\nu;V\sqrt r)
=S(\ell,j\nu\bar r;V)=S(\bar r\,\ell,j\nu;V).
\tag{4.10}
$$
The inverse on \(r\) is required by the determinant relation. The integral matrix defining the scaling has determinant \(r\) and the prescribed Atkin–Lehner divisibilities, so slash by this scaling is unitary on each eigenspace and identifies Fourier expansions at \(1/v\) and infinity. The formula also covers \(r=1\) or \(v=1\). [Kıral–Young, §2.3 and (2.21)](https://arxiv.org/html/1710.00914#S2.SS3)

Let \(C_{\rm mod}=V_0\sqrt r\), \(Y=\sqrt{DN|j|}/C_{\rm mod}\). The bounds \(|j|\ll Bq/g\) and \(C_{\rm mod}^2\asymp (rB/g)(Bq/g)\) show
$$
q^{-O(1)}\ll Y\ll q^{O(\zeta)} .
$$
Convert \(AM/V^2\) times the completed Fourier weight, with \(\widehat w(\ell/V)=X_1\) times a rescaled integral, to the Kuznetsov coefficient \(1/(V\sqrt r)\). The outside factor is \(A M X_1\sqrt r/V_0\asymp A M/\sqrt r\). After writing \(x=X_1 t\), the remaining smooth weight is a product of \(V_0/V\), the conjugate \(m_2\)-weight evaluated at \(m_2/M=gV/(b_2M)\), and an integral with phase \(e(-\nu Mu/V-\ell X_1t/V)\). The first Poisson factor divided by \(A\), and the fixed \(b_i\) coefficients, can be left outside the spectral sum. They are bounded. The ratio \(rX_1/V\) in the remaining \(y\)-weight stays bounded and \(|j|/(VM)=O(1)\). On a sign-fixed dyadic block the smooth weight, in \(u_1=|\ell|/D\), \(u_2=|\nu|/N\), \(z=V/V_0\), is compactly supported in a fixed positive box and has fixed-order derivatives \(O(q^{O(\zeta)})\). This follows from \(DX_1/V\ll q^{O(\zeta)}\), \(NM/V\ll q^{O(\zeta)}\) and the two compact profiles in the integral.

Put \(y=4\pi\sqrt{|\ell\nu j|}/(V\sqrt r)\), so \(z=4\pi\sqrt{u_1u_2}/(y/Y)\). With this substitution the weight has support \(y\asymp Y\). Fourier inversion in \(u_1,u_2\), at fixed \(y\), expresses it as the integral of \(e(\alpha u_1+\beta' u_2)\Phi_{\alpha,\beta'}(y)\). Integration by parts in these variables gives, for any fixed number of \(y\)-derivatives and any fixed \(M_0\),
$$
\partial_y^i\Phi_{\alpha,\beta'}(y)
 \ll_{i,M_0}q^{O_{i,M_0}(\zeta)}Y^{-i}(1+|\alpha|+|\beta'|)^{-M_0}.
\tag{4.11}
$$
In particular the frequency coefficients on the \(\ell,\nu\) sides have modulus at most one and the Fourier integral is absolutely summable after the spectral estimate. This separation preserves the two Bessel scales when \(j\) or either dyadic length is small.

Use the geometric-to-spectral Kuznetsov formula at the two cusps with the test (4.11). When \(\ell<0\), the substitution \(x\mapsto-x\) in the classical sum in (4.10) reverses both parameters. The test argument depends on the absolute product, so this reduces to a positive first parameter and the resulting sign of the second parameter. In this form there are Maass and Eisenstein terms for both signs and holomorphic terms for the same sign, with no separate diagonal, also when the cusps are equivalent. The usual Bessel-transform bounds for \(y\asymp Y\) give \(O(q^{O(\zeta)}(1+|\log Y|))\) at bounded real spectral parameter, and \(O(q^{O(\zeta)}(1+|\log Y|)\max(1,Y^{-2\theta}))\) for exceptional parameters \(|\Im t|\le\theta\). For dyadic large real parameters and holomorphic weights the bound \(O(q^{O(\zeta)}(1+Y)(1+|t|)^{-5/2})\), with weight in place of \(t\) in the holomorphic case, suffices. These bounds are linear in a fixed set of scaled seminorms and carry the Fourier decay of (4.11). The small-\(y\) exceptional bound also follows from the \(J_{\pm 2it}\) series and the \(K_{2it}\) integral, allowing the indicated logarithm uniformly as \(t\) tends to zero. Kim–Sarnak gives \(|\Im t|\le 7/64\) on congruence groups. The logarithm is harmless since \(Y\) is polynomially bounded above and below. [Deshouillers–Iwaniec, geometric-to-spectral formula and spectral large sieve](https://doi.org/10.1007/BF01390728) · [Pascadi, Lemma D, Proposition E and Lemma H](https://arxiv.org/pdf/2404.04239)

### 4.4. The oldform large sieve and the continuous spectrum

Use harmonic Fourier coefficients \(\rho_{F,\mathfrak a}(n)\) in Kuznetsov normalization, so \(\sqrt{|n|}\) is absorbed in Whittaker coefficients and the standard \(\cosh(\pi t_F)^{-1}\) or Petersson weight is included in the squared coefficients. Equivalently this weight may be kept in the starred spectral sum. We use the following shifted estimate, at either \(\mathfrak a=\infty\) or \(\mathfrak a=1/v\), for \(j\ne0\), \(|c_\nu|\le1\):
$$
\sum_{|t_F|\le T}^{*}
\left|\sum_{\nu\asymp N}c_\nu\rho_{F,\mathfrak a}(j\nu)\right|^2
\ll_\varepsilon
 (L|j|N(1+T))^\varepsilon |j|^{2\theta}(j,L)N
       \bigl((1+T)^2+N/L\bigr).
\tag{4.12}
$$
Here \((j,L)\) means \((|j|,L)\). For the holomorphic sector, the cutoff is on the weight and the sum uses the Petersson normalization. The assertion at negative \(j\nu\) is used for the Maass sector, with either sign accounted for by parity. The corresponding unshifted inequalities, with analytic lengths \(N\ge1/2\), are the Deshouillers–Iwaniec spectral large sieve. In the Maass version a bounded spectral window includes the exceptional parameters.

Take a primitive form at level \(L_0\mid L\). The oldform basis is obtained from the stretches \(F(dz)\), \(d\mid L/L_0\), by a triangular orthogonalization. The coefficients of this change of basis are \(O_\varepsilon(L^\varepsilon)\) in level-normalized stretches by the explicit Blomer–Milićević formula. Rescaling an \(L_0\)-unit form at level \(L\) contributes an index factor \(O_\varepsilon(L^\varepsilon\sqrt{L_0/L})\) in the Fourier expansion. This follows from the index \([\Gamma_0(L_0):\Gamma_0(L)]\) and its Euler factors, with unitary weight slash in the holomorphic case. In the harmonic normalization a stretch contributes \(\sqrt d\,\rho_F(n/d)\mathbf1_{d\mid n}\). For instance in the Maass Whittaker expansion the argument \(n/d\) becomes \(n\) after stretching, and the normalized factor \(\sqrt{|n|}\) is then \(\sqrt d\) times its original value. In weight \(k\), the factor \(d^{k/2}\) in slash and the power \(n^{-(k-1)/2}\) have the same effect. Divisor Cauchy–Schwarz and the divisor count reduce the square sum to the sum of the corresponding primitive square sums with factors \(O_\varepsilon(L^\varepsilon (L_0/L)d)\).

Fix such a stretch. Set \(a=(d,|j|)\), \(d'=d/a\), \(j'=|j|/a\), so \(d\mid j\nu\) is equivalent to \(d'\mid\nu\). Write \(\nu=d'n\). With the normalization \(\rho_F(k)=\rho_F(1)\lambda_F(k)\) at positive indices, Hecke inversion gives
$$
\lambda_F(j'n)=
\sum_{\substack{e\mid(j',n)\\(e,L_0)=1}}
       \mu(e)\lambda_F(j'/e)\lambda_F(n/e).
\tag{4.13}
$$
This is the divisor inverse of the Hecke multiplication relation. At primes dividing \(L_0\) the unramified second summand in the Hecke relation is absent, as encoded by \((e,L_0)=1\). Applying Cauchy–Schwarz over \(e\) and \(|\lambda_F(j'/e)|\ll_\varepsilon |j|^{\theta+\varepsilon}\), we may apply the ordinary level-\(L_0\) sieve to the coefficients on \(n/e\asymp N/(d'e)\). The squared norm of that sequence is \(O(N/(d'e))\) if the interval is nonempty. The resulting bound for each \(d,e\), apart from divisor and \(\varepsilon\) losses, is
$$
|j|^{2\theta}\frac{L_0}{L}d\frac{N}{d'e}
       \left((1+T)^2+\frac{N}{d'eL_0}\right)
\le |j|^{2\theta}(j,L)N\left((1+T)^2+\frac NL\right).
$$
For the inequality use \(d/d'=a\le(j,L)\) and \(d',e\ge1\). The density term uses \(L_0/L\) from the norm ratio. All \(d,e,L_0\) and oldform-basis choices cost at most a divisor power. The holomorphic Hecke bound allows \(\theta=0\) there, and using the common \(\theta\) is sufficient. At \(1/v\), the Atkin–Lehner slash is unitary within each spectral window. It preserves the sum of squared linear forms after changing bases, so the same bound applies. This proves (4.12). [Blomer–Milićević, (2.5), (5.6) and Lemmas 2 and 4](https://arxiv.org/pdf/1404.7845) · [Deshouillers–Iwaniec](https://doi.org/10.1007/BF01390728)

In the present application \(D\ll rq^\zeta\), \(N\ll vq^\zeta\), and \(L=rv\), so both \(D/L\) and \(N/L\) are \(O(q^\zeta)\). After separation in §4.3, use the unshifted sieve on \(\ell\) and (4.12) on \(\nu\). The product of the two square roots on a real or holomorphic window is at most \(q^{O(\zeta)+\varepsilon}\sqrt{DN}\,|j|^\theta(j,L)^{1/2}(1+T)^2\), up to the arbitrarily small spectral-parameter power in the sieve. The large-\(T\) Bessel bound makes the dyadic \(T\)-sum converge. The exceptional contribution has the same estimate with \((1+T)^2=O(1)\), times \(\max(1,Y^{-2\theta})\). Since \(Y\ll q^{O(\zeta)}\), the full cuspidal estimate after Fourier integration is
$$
\ll_\varepsilon q^{O(\zeta)+\varepsilon}
  \sqrt{DN}\,|j|^\theta(j,L)^{1/2}Y^{-2\theta}
=q^{O(\zeta)+\varepsilon}(DN)^{1/2-\theta}C_{\rm mod}^{2\theta}(j,L)^{1/2}.
\tag{4.14}
$$

Young's orthogonal Eisenstein basis lets us sum the continuous coefficients with their exact spectral norms. In trivial nebentypus, a primitive inducing character has conductor \(w\), with \(w^2\mid L\). Put \(E_0=L/w^2\). The oldclass attached to this primitive datum has basis vectors indexed by \(d_0\mid E_0\), with denominator \(f_0=w d_0\). By Young's (7.2) and the orthogonality calculation in the proof of Theorem 8.1, using (8.1)–(8.2), their squared norm is \(4\pi\varphi(G_0)\), where \(G_0=(f_0,L/f_0)\), in the continuous inner product in which the cusp Eisenstein series have squared norm \(4\pi\). The scalar \(4\pi\) is part of the spectral measure and causes no level loss.

Here are the coefficient bounds in this basis. In Young's (7.5) or (9.5) the vector is a sum over \(a_1\mid d_0\), \(b_1'\mid E_0/d_0\), of the primitive Eisenstein series stretched by \(d_1=b_1'd_0/a_1\). The modulus of each scalar coefficient is at most \((G_0/L)^{1/2}(a_1b_1')^{-1/2}\) times the ratio of the primitive and imprimitive Euler factors. Proposition 4.1 gives the normalized primitive Fourier coefficient of size \(\ll_\varepsilon (L|n|(2+|t|))^\varepsilon/w\). The divisor sum in that formula is bounded by \(\tau(|n|)\) on \(\Re s=1/2\). The conductor and Gauss factors together give \(w\), and the gamma factor cancels the harmonic \(\cosh\) factor. More explicitly, after including the ratio from (7.5), the reciprocal Euler factor is that of the principal character with level Euler factors removed. It is bounded by \((L(2+|t|))^\varepsilon\) on the line \(\Re(2s)=1\) by the classical bound for \(1/\zeta(1+2it)\) and the finite Euler product. At \(t=0\) use the limiting value. Dividing by the norm from Theorem 8.1 gives, for each stretch,
$$
\ll_\varepsilon (L|n|(2+|t|))^\varepsilon
 \frac{\sqrt{d_1}}{w\sqrt{L}\sqrt{a_1b_1'}}\mathbf1_{d_1\mid n}.
$$
Here \(G_0/\varphi(G_0)\) was absorbed in the small power. If \(d_1\mid n\), then \(d_0/a_1\mid n\) and \(\sqrt{d_1/(a_1b_1')}\le\sqrt{(d_0,n)}\). There are only divisor-many \(a_1,b_1'\). Since there are at most \(w\) primitive characters of conductor \(w\) and divisor-many \(d_0\) for each \(w\), the sum of squared normalized coefficients over the orthogonal basis, at fixed real \(t\), is
$$
\ll_\varepsilon (L|n|(2+|t|))^\varepsilon\,\frac{(n,L)}L .
\tag{4.15}
$$
Young's Proposition 9.1 shows that Atkin–Lehner permutes these normalized vectors up to phases, so the estimate holds at \(1/v\) as well. [Young, Proposition 4.1, Theorem 8.1, (7.5), (9.5) and Proposition 9.1](https://arxiv.org/pdf/1710.03624)

For the shifted \(\nu\)-sequence, Cauchy–Schwarz and (4.15) give a sum of squared linear forms at fixed \(t\) of size \(\ll_\varepsilon (L|j|N(2+|t|))^\varepsilon N^2(j,L)/L\). Indeed \((j\nu,L)=(j,L)(\nu,L/(j,L))\) and the mean of the latter gcd for \(\nu\asymp N\) is \(\ll\tau(L)\) by counting multiples. Similarly the unshifted \(\ell\)-sequence gives \(D^2/L\), up to the same small powers. Hence the continuous part of the separated block is
$$
\ll_\varepsilon q^{O(\zeta)+\varepsilon}\frac{DN}{L}(j,L)^{1/2}
\ll_\varepsilon q^{O(\zeta)+\varepsilon}\sqrt{DN}(j,L)^{1/2}.
\tag{4.16}
$$
The first bound follows by integrating the fixed-\(t\) estimate against the real Bessel bound and then integrating the decaying Fourier coefficients of (4.11). The second uses \(DN\ll L q^{O(\zeta)}\). This part carries no exceptional \(Y^{-2\theta}\) factor.

### 4.5. Spectral aggregation and the short-factor exponents

Because \(1/2-\theta>0\), the right side of (4.14) is increasing in \(DN\) with \(C_{\rm mod}\) fixed. Using \(DN\ll r Bq^{O(\zeta)}/g\) and \(C_{\rm mod}^2\asymp(r B/g)(Bq/g)\), (4.14) is bounded by
$$
q^{O(\zeta)+\varepsilon}\sqrt{rB/g}\,(Bq/g)^\theta(j,L)^{1/2}.
$$
The outside scalar \(O(AM/\sqrt r)\) from §4.3 yields \(O(q^{O(\zeta)+\varepsilon}AM\sqrt{B/g}\,(Bq/g)^\theta(j,L)^{1/2})\) per fixed \(g,s,k,b_1,b_2\). By (4.16) the continuous spectrum has the same bound with \(\theta=0\).

For fixed \(g,j\) one has
$$
\sum_{b_1,b_2\asymp B}(j,L)^{1/2}
\ll B^2\sum_{d\mid j}\tau(d)d^{-1/2}\ll_\varepsilon B^2q^\varepsilon .
\tag{4.17}
$$
In fact \(L=rv\) divides \(b_1b_2\). Expand by \(d\mid(j,L)\) with weight \(\sqrt d\) and allocate the divisibility \(d\mid b_1b_2\) among \(d_1\mid b_1,d_2\mid b_2\), \(d_1d_2=d\). For each allocation there are \(O(B^2/d)\) pairs, by counting multiples, with empty terms when a factor exceeds the support. Now sum the \(O(B^2q^\zeta/g)\) shifts at each \(g\) and then the \(g\)'s. The sum of \(g^{-3/2-\theta}\) converges. The dyadic sums and all fixed powers of \(q^\zeta\) are absorbed in \(q^\varepsilon\) by taking \(\zeta\) sufficiently small. Thus
$$
\mathcal E_{\rm cusp}\ll_\varepsilon q^{3/2+\theta+\varepsilon}B^{7/2+\theta},
\qquad
\mathcal E_{\rm cont}\ll_\varepsilon q^{3/2+\varepsilon}B^{7/2}.
\tag{4.18}
$$
Combining (4.18) with (4.9) and the \(O_\varepsilon(q^{2+\varepsilon})\) estimates of §4.2 proves (1.2) by (4.1). The exponent from the cusp forms is \(5/4+\theta/2+(5/4+\theta/2)\gamma\) and dominates the last two terms in (1.2). It lies strictly below \(3/2\) when \(\gamma<(1-2\theta)/(5+2\theta)=25/167\). Its intersection with \(3/2-\gamma/2\) occurs at \((1-2\theta)/(7+2\theta)=25/231\). The saving is (1.3), with maximum \(25/462\) and value \(33/1024\) at \(1/8\).

### 4.6. A long smooth factor

Use (3.10) for \(L=K\) or \(L=J\). For fixed \(a,n\), Poisson in \(b\) gives
$$
\sum_b U(b/B)e_q(abn)
  =B\sum_{\substack{r\in\mathbb Z\\r\equiv an\bmod q}}
                   \widehat U(-Br/q).
$$
For each integer \(r\), there are \(O(1+A)=O(A)\) positive integers \(v=an\ll Aq\) in its residue class modulo \(q\), since a nonempty fixed positive proportional \(a\)-interval has \(A\gg1\). Each \(v\) has at most \(\tau(v)\ll_\varepsilon q^\varepsilon\) representations as \(an\). By (3.10) the weighted cost per \(r\) is \(O_\varepsilon(\|\alpha\|_\infty Aq^\varepsilon)\) before the Poisson factor. Summing absolute Fourier weights over all integers \(r\), including zero, costs \(O_U(1+q/B)=O_U(q/B)\) for \(B\le q\). The result is \(O_{\varepsilon,U}(\|\alpha\|_\infty B A(q/B)q^\varepsilon)=O_{\varepsilon,U}(\|\alpha\|_\infty q^{2-\gamma+\varepsilon})\). This proves (1.4) for both kernels. The assumption is on the entire \(b\)-weight, including its support. A fixed exponent \(\gamma>1\) gives an eventually empty positive \(a\)-interval when \(AB\asymp q\).


### 4.7. Heath–Brown scales and smooth components

The short estimate is uniform when the exponent \(\gamma=\log B/\log q\) varies in a closed subinterval of \((0,25/167)\), as is clear from the quantified bounds in §§4.1–4.5. A sharp proportional cutoff on \(ab\) is harmless for this estimate. For products of size \(q\), use truncated Perron on a line \(\Re z=1/\log q\) for either half-integer threshold \(x\asymp q\), with height \(q^6\). The integral uses the separated multiplier \(x^z a^{-z}b^{-z}\), of bounded modulus on the supports, and the total variation of \(dz/z\) is \(O(\log q)\). Since \(|x-ab|\ge1/2\), the pointwise cutoff error is \(O(q^{-5})\). There are \(O(q)\) terms and \(|K(t)|\ll q\), so the cutoff error is negligible. Alternatively one can Fourier separate a smoothed step in \(\log(ab/q)\) with a transition between consecutive integer products.

For the \(k=3\) Heath–Brown decomposition of \(\mu\), take \(z\asymp q^{1/3}\) with \(z^3\ge c_2q\), set \(m_z(n)=\mu(n)\mathbf1_{n\le z}\), and let \(\boldsymbol 1(n)=1\) denote the constant arithmetic function. With Dirichlet convolution denoted by \(*\), for \(n\le z^3\) the exact identity is
$$
\mu(n)=3m_z(n)-3(\boldsymbol 1*m_z^{*2})(n)
                +(\boldsymbol 1^{*2}*m_z^{*3})(n).
\tag{4.19}
$$
Indeed \(\delta_1-\boldsymbol 1*m_z\) is supported on \(n>z\), so its third convolution power vanishes below \(z^3\). Convolve the identity after expanding the cube by \(\mu\). After dyadic localization a block has at most three truncated factors with exponents at most \(1/3+O(1/\log q)\), up to two unrestricted slots with smooth profiles, and total exponent \(1+O(1/\log q)\). Grouping any subset of the slots gives separated coefficients of divisor size. A grouped exponent in a compact subinterval of \((0,25/167)\) gives a power saving by (1.2), including a sharp cutoff on the final product. An individual unrestricted smooth slot above \(1/2\) gives (1.4) when the long weight is smooth, including smooth tests on the full product by Mellin separation. In this last case the Mellin coefficients decay rapidly and absorb the fixed-order derivative growth of the long profile. Two smooth slots each of scale at least \(q^{1/2-\delta_0}\) leave a complementary exponent at most \(2\delta_0+O(1/\log q)\). If that exponent also has a fixed positive lower bound and \(2\delta_0<25/167\), (1.2) applies on the complementary side. A block with three slots of scale \(q^{1/3}\) illustrates a configuration left outside both mechanisms. [Heath–Brown, *Sieve identities and gaps between primes*, Lemma 1](https://www.numdam.org/item/AST_1982__94__61_0.pdf)

There is also an arithmetic smooth-part consequence. Fix \(0<2\delta_0<25/167\) and any threshold \(y\). Write \(d=b a\) with \(b\) the product of the full prime powers in \(d\) at primes \(\le y\), and \(a\) supported on primes \(>y\). The portion with \(q^{\delta_0}\le b\le q^{2\delta_0}\) has a power saving in its Möbius kernel sum. The decomposition is unique, \(\mu(d)=\mu(b)\mu(a)\), and the restrictions on the two factors separate apart from the sharp product cutoff just treated. Dyadic localization of \(b\) loses a logarithm, and the saving is any fixed exponent below
$$
\min\left(\delta_0/2,(25-334\delta_0)/128\right)
$$
after allowing the small exponent losses. The same assertion holds for the entire \(q^{\delta_0}\)-friable Möbius sector. For squarefree \(d\) in this sector, order its prime factors increasingly and let \(b\) be the first prefix product that is at least \(q^{\delta_0}\). It is at most \(q^{2\delta_0}\) and satisfies \(b/P^+(b)<q^{\delta_0}\) and \(P^+(b)<P^-(a)\). These conditions characterize the unique split, with both factors nonempty for large \(q\). The last ordering constraint can be separated at a further \(O(\log q)\) cost. Put a compactly supported smooth step in \((P^-(a)-P^+(b))/q\) with transition strictly between \(0\) and \(1/q\), and a fixed multiplier equal to one on the sampled range. Its Fourier transform has \(L^1\) norm \(O(\log q)\), by the bounds \(O(1)\) for the \(L^1\) norm and total variation and \(O(q^2)\) for the \(L^1\) norm of the second derivative. Fourier inversion separates the \(a,b\) phases. The squarefree restrictions are already enforced by the Möbius factors and the ordering. Thus the same dyadic short estimate applies. These consequences cover the stated ranges for smooth components and leave the other Heath–Brown scales open.

## 5. Character phases, the local \(2/1\) block and open estimates

### 5.1. The Gauss-modulus estimate under Dirichlet GRH

For characters modulo \(q\) extended by zero at zero, put \(\tau(\chi)=\sum_{u\bmod q}\chi(u)e_q(u)\). Finite character orthogonality gives, for \(z\in\mathbb F_q^\times\),
$$
e_q(z)=\frac1{q-1}\sum_{\chi\bmod q}\tau(\bar\chi)\chi(z).
$$
Write \(D_\chi=\sum_{d\in I_q}\mu(d)\chi(d)\) and \(A_i(\chi)=\sum_{n\ge1}W_i(n/M)\chi(n)\). For sufficiently large \(q\) the \(W_i\) variables are units. The \(O(1)\) multiples of \(q\) in \(I_q\) contribute \(O(q)\), so
$$
S_\mu(q)=\frac1{q-1}\sum_\chi\tau(\bar\chi)D_\chi A_1(\chi)A_2(\chi)+O(q).
\tag{5.1}
$$
The principal term is \(O(q)\) by \(\tau(\chi_0)=-1\), \(|D_{\chi_0}|\ll q\), and \(|A_i(\chi_0)|\ll M\).

For a nonprincipal character, Dirichlet GRH supplies \(|D_\chi|\ll_\varepsilon q^{1/2+\varepsilon}\) uniformly. For clarity, on \(\Re s>1\) the Dirichlet series is \(1/L(s,\chi)\). Fix \(0<\delta<1/4\). Gao–Zhao gives \(\lvert 1/L(s,\chi)\rvert\ll_\delta(q(2+|\Im s|))^\delta\) on \(\Re s=1/2+\delta\), and the reciprocal Euler product gives a uniform bound on \(\Re s=2\). The reciprocal is holomorphic under GRH in this strip and has polynomial growth there. For that growth, use the holomorphic logarithm on \(\Re s>1/2\), normalized by its Euler series at \(2+i\Im s\), and apply Borel–Carathéodory to discs centered there that reach \(\Re s=1/2+\delta\) and stay in \(\Re s\ge1/2+\delta/2\), where partial summation gives a polynomial upper bound for \(L\). Strip Phragmén–Lindelöf applied to \((s+2)^{-\delta}/L(s,\chi)\) then gives the same reciprocal bound uniformly for \(1/2+\delta\le\Re s\le2\), including the horizontal sides of the Perron contour. Apply truncated Perron at half-integer endpoints \(x\asymp q\), with height \(q^3\) and initial line \(1+1/\log x\). Since the coefficients have modulus at most one, the truncation error is \(O(x\log(2x)/q^3)\). To bound the portion with \(n\asymp x\), use \(1/|\log(x/n)|\ll x/|x-n|\), and outside this range use the absolute Dirichlet series on the initial line. Shift to \(1/2+\delta\) without residues. The vertical integral is \(O_\delta(q^{1/2+5\delta}\log q)\), and the horizontal integrals are \(O_\delta(q^{-2+4\delta})\). Difference of the two endpoint estimates and sufficiently small \(\delta\) give the assertion. [Gao–Zhao, reciprocal bound under GRH, Lemma 2.6](https://arxiv.org/pdf/2212.09241#page=3)

Finite orthogonality also gives
$$
\frac1{q-1}\sum_\chi |A_i(\chi)|^2
   =\sum_n |W_i(n/M)|^2\ll M,
$$
since the integers in each support represent distinct units. Cauchy–Schwarz bounds the mean of \(|A_1A_2|\) by \(O(M)\). Taking absolute values in (5.1) and using \(|\tau(\bar\chi)|=\sqrt q\) for every nonprincipal \(\chi\) therefore yields
$$
\sqrt q\,q^{1/2+\varepsilon}M=q^{3/2+\varepsilon}.
\tag{5.2}
$$
This is the exponent of the direct Gauss-modulus estimate. The calculation leaves open arguments that use additional cancellations in the character family.

There is an exact Poisson check on the balanced normalization. For nonprincipal \(\chi\), define
$$
B_2(\bar\chi)=\sum_{n\in\mathbb Z}\widehat W_2(-n/M)\bar\chi(n).
$$
Residue-class Poisson gives \(A_2(\chi)=(M/q)\tau(\chi)\sum_n\widehat W_2(n/M)\bar\chi(n)\). Multiply by \(\tau(\bar\chi)\) and use \(\tau(\bar\chi)\tau(\chi)=\chi(-1)q\). Replacing \(n\) by \(-n\) gives the exact identity \(\tau(\bar\chi)A_2(\chi)=MB_2(\bar\chi)\). The negative Fourier argument absorbs the parity sign. The principal term has already been estimated separately.

### 5.2. Exact localization of the \(2/1\) congruence

The \(2/1\) family in Paper 10, *Hyperbolic Truncation and Parity-Resolved Ratios of Dirichlet \(L\)-Functions at Prime Conductors under GRH*, uses two numerator series and one reciprocal coefficient. A term carries \(\chi(dm)\bar\chi(n)\) and \(\mu(d)\). In the approximate functional equation, the numerator exponents \((a_*,b_*)\) are \((a,b)\) on the direct branch and \((1-b,1-a)\) on the reflected branch. The joint profile \(V_j(a_*,b_*;mn)\) is separated on each dyadic box by the Mellin representation. At a fixed Mellin argument \(w\), the factor \((q/\pi)^w M^{-2w}=\pi^{-w}\) leaves the two rescaled powers \((m/M)^{-w}(n/M)^{-w}\). The gamma ratio and the direct or reflected scalar multiplier remain outside the sums. See Paper 10, §2, equations (8), (10), (11), and (15), in the repository revision identified below.

For units \(u,n\) and \(j\in\{0,1\}\), write \(\mathcal X_j\) for the nonprincipal characters of parity \(j\). Directly,
$$
\Pi_j(u,n):=\frac1{q-2}\sum_{\chi\in\mathcal X_j}\chi(u)\bar\chi(n)
=\frac{q-1}{2(q-2)}
  \bigl(\mathbf1_{u\equiv n}+(-1)^j\mathbf1_{u\equiv -n}\bigr)
  -\frac{\mathbf1_{j=0}}{q-2}.
\tag{5.3}
$$
Indeed the parity projection is \((1+(-1)^j\chi(-1))/2\), and the even principal character is then deleted. All congruences in this subsection are modulo \(q\).

Let \(U\) be a fixed smooth profile compactly supported in the positive reals, \(N_0\) the scale of \(n\), and \(a_0\) a bounded weight on \(I_q\). For a sign \(\epsilon_0=\pm1\), additive orthogonality and Poisson in \(n\) give the exact identity
$$
\begin{aligned}
&\sum_{\substack{d\in I_q,\ m,n\ge1\\(dm,q)=1}}
  \mu(d)a_0(d)W_1(m/M)U(n/N_0)\,
                      \mathbf1_{dm\equiv\epsilon_0 n}\\
&\qquad=\frac{N_0}{q}\sum_{\substack{d\in I_q,\ m\ge1\\(dm,q)=1}}
 \sum_{y\in\mathbb Z}\mu(d)a_0(d)W_1(m/M)
          \widehat U(\epsilon_0 N_0 y/q)e_q(dmy).
\end{aligned}
\tag{5.4}
$$
In detail, insert \(q^{-1}\sum_{h\bmod q}e_q(hdm-\epsilon_0 hn)\). Poisson in \(n\) produces arguments \(N_0 k+\epsilon_0 N_0h/q\). Set \(y=h+\epsilon_0 qk\). This ranges once over the integers, and \(e_q(hdm)=e_q(ydm)\). The original congruence with \(dm\) a unit already requires \(n\) to be a unit.

At \(N_0=M\), retain a positive balanced dual tile with a fixed smooth cutoff \(\zeta(y/M)\) supported in \([1,2]\). Its second weight is precisely \(W_2(v)=\zeta(v)\widehat U(\epsilon_0 v)\). With \(a_0=1\), the tile is \(M/q\) times the unit part of \(S_\mu(q)\) with these profiles. Removing the restriction \(q\nmid d\) changes the unscaled sum by \(O(q)\). A fixed smooth proportional \(d\)-profile \(a_0(d)=U_0(d/q)\) is covered by partial summation. Theorem 1 and its proof are uniform over subintervals of \(I_q\). The tail and prime blocks are already uniform, and the estimates in §3 hold with the same constants on each subinterval of \(I_q\), since (2.10) bounds all such subintervals and the counting and floor errors used only the fixed containing interval. The tile has the explicit prefactor \(M/q\) and the fixed kernel phase \(e_q(dmy)\).

The same correspondence can be read directly on characters. For \(\chi\in\mathcal X_j\), residue-class Poisson gives
$$
\sum_n U(n/M)\bar\chi(n)
 =\frac Mq\,\tau(\bar\chi)\sum_{y\in\mathbb Z}\widehat U(y/M)\chi(y),
$$
and for a unit \(z=dmy\),
$$
\frac1{q-2}\sum_{\chi\in\mathcal X_j}\tau(\bar\chi)\chi(z)
=\frac{q-1}{2(q-2)}\bigl(e_q(z)+(-1)^j e_q(-z)\bigr)
  +\frac{\mathbf1_{j=0}}{q-2}.
\tag{5.5}
$$
Equation (5.5) follows either from (5.3) by the finite additive transform in \(n\) or from character orthogonality in the Gauss expansion. This accounts for the principal correction with its sign. The negative phase is covered by complex conjugation with conjugated test functions. For fixed shifts with \(\Re a=\Re b=1/2\) and \(\Re s=1/2+\eta_0\), both branches have \(\Re a_*=\Re b_*=1/2\), and the reflected functional-equation multiplier has modulus one. After extracting \(q^{-s}M^{-a_*-b_*}\) and using \((q/\pi)^wM^{-2w}=\pi^{-w}\), a fixed Mellin mode contributes \(O(q^{-\eta_0}/\log q)\), since \(q^{-1/2-\eta_0}M^{-1}(M/q)q^{3/2}=q^{-\eta_0}\). The assertion is for the separated tile with its selected fixed profiles. The zero mode, the other tiles, diagonal and principal bookkeeping in the full ratio, and uniform control of any Mellin superposition are additional parts of that calculation.

### 5.3. What remains open

For the full Möbius interval the decomposition in §3 leaves a sifted set. It contains every prime in \(I_q\) for sufficiently large \(q\), and hence has cardinality \(\gg q/\log q\). The positive weighted sieve reaches the same logarithmic scale, while a power estimate for the full signed sum requires cancellation on the rough set or a decomposition that handles its remaining almost-prime configurations. This is the rough-set and parity issue in the argument. The short-coefficient theorem and the long smooth theorem also leave \(25/167\le\gamma\le1/2\) untreated by these power estimates. The algebraic identity in §4.7 alone does not move every block out of that interval.

For every prime \(q\), \(2q=q+q\) already contributes one ordered prime pair and a Mangoldt weight of \((\log q)^2\). The open pointwise goal is a lower bound \(\gg q/(\log q)^2\) for the number of prime pairs summing to \(2q\), or the corresponding Mangoldt correlation lower bound \(\gg q\). A pointwise Hardy–Littlewood asymptotic would give this order of magnitude. Proper prime-power terms have total Mangoldt weight \(O(\sqrt q\,(\log q)^3)=o(q)\). In the other direction, at most \(O(\sqrt q)\) ordered pairs have a coordinate \(\le\sqrt q\), so an order-\(q/(\log q)^2\) prime-pair lower bound implies an order-\(q\) weighted lower bound.

Paper 10, Proposition 3, (40)–(41) and §4.4, expresses its conditional transfer in terms of an integrated scalar \(\mathscr E_{\eta_0}(q)\). For fixed \(0<\eta_0<1/16\), the scalar contains a mixed numerator derivative of the signed \(2/2\) ratios remainder, with both reciprocal slots. Equation (52) there proves \(\mathscr E_{\eta_0}(q)\ll_{\eta_0,\varepsilon}q^{-2\eta_0+\varepsilon}\) under Dirichlet GRH. The multiplier in (41) is \((q-2)(2q)^{1+2\eta_0}/(q-1)\). A power-saving discrepancy by this route requires a fixed \(\delta>0\) and a strict improvement to \(O_{\eta_0,\varepsilon}(q^{-2\eta_0-\delta+\varepsilon})\). This would give a discrepancy \(O_{\eta_0,\varepsilon}(q^{1-\min(\delta,1/2-\eta_0)+\varepsilon})\). The local \(2/1\) dual tile (5.4)–(5.5) and the absolute kernel upper bound in (1.6) leave that improvement open. The full Möbius power saving \(O(q^{3/2-\delta})\) in (1.1) also remains open. [Gou–Wang–Xu, conductor projection and weighted transfer](https://arxiv.org/html/2611.18825v1#S3)

### Internal draft references

- **Paper 10.** *Hyperbolic Truncation and Parity-Resolved Ratios of Dirichlet \(L\)-Functions at Prime Conductors under GRH*. Undated repository draft, SHA-256 `EB9A92CF7F3EB2ABD6BCB9B89F5E4597F7F47C7D6E238970E64AC0E1AFFD9C31`. See §2 (8), (10), (11), and (15), and §4, Proposition 3 (40)–(41) and §4.4 (52). [Paper 10 repository draft](PAPER10_DIRICHLET_RATIOS_HYPERBOLIC_DRAFT.md)
- **Paper 16.** *Major-arc stripping and averaged Schatten bounds for a balanced exponential kernel*. “Proof draft for independent review,” SHA-256 `38F2C76DC10FA76E63EED94E7D3D5DD0EEAF481D577C11FA5FF3EFFA0DB9F11E`. See §1 for \(K_{\rm maj}\) and \(J\), and §§2.4–2.5 for their estimates and expansion. [Paper 16 repository draft](PAPER16_MAJOR_ARC_STRIPPED_SCHATTEN4_DRAFT.md)

## 6. Absolute kernel bounds with prime weights

Use \(F\) from (2.1), whose mean is zero, and choose \(T=(\log q)^2\). As in §3.3, take \(H_T=\chi(\mathcal H/(2T))\sqrt{1+|G_T|^2}\). From (2.4) and the integrable cusp tail,
$$
H_T\ge |G_T|,\qquad \int_X H_T\ll1,\qquad
\|H_T\|_{C^{j_0}}\ll T^C.
$$
For the first assertion of (1.6) take \(\mathcal I=I_q\), \(k=1\), and forbid \(0\bmod p\) for all odd primes \(p\le P=q^\beta\). For the second take \(\mathcal I=(0,2q)\), \(k=2\), and forbid \(0,2q\bmod p\) for the same primes. The two residues are distinct because \(p\) is odd and \(P<q\). Thus these conditions sieve \(d\) and \(d(2q-d)\), respectively. Use the Selberg square of §3.1 with \(Q=q^\rho\). We may further shrink \(\rho,\beta\) so that \((2C+4)\rho<\kappa/2\) and the same support condition holds for dimension two.

Expand the square as in (3.1). For \(\ell=[v,w']\le Q^2\), its simultaneous forbidden condition has \(k^{\omega(\ell)}\le \ell\) residue classes by the Chinese remainder theorem. On each class use (2.10) at level one with \(h=1\). The sum of the main terms is \(|\mathcal I|_{\mathbb R}\delta\int H_T\), with \(\delta\ll(\log P)^{-k}\). The total error is \(O(q^{1-\kappa}Q^{2C+4}T^C)\), counting the \(O(Q^2)\) ordered pairs and their residue classes. Consequently
$$
\sum_{\substack{d\in\mathcal I\\d\ \mathrm{avoids\ the\ forbidden\ classes}}}
               H_T(g_{d,q}\Gamma)
 \ll \frac{q}{(\log P)^k}+q^{1-\kappa/2}T^C .
\tag{6.1}
$$

On the relevant \(\Lambda\)-support, any \(d\) outside the sifted set is a prime at most \(P\), or a prime power of exponent at least two, or the reflection \(2q-d\) of one of these in the two-prime case. There are \(O(P+\sqrt q\log q)\) such exceptional integers in intervals of length \(O(q)\). With \(|G_T|\ll T\), their contribution after multiplying by \((O(\log q))^k\) is \(o(q)\) for \(\beta<1\). The full truncation error in the Mangoldt-weighted sum of \(|F|\) is bounded by \(O(q(\log q)^k/T)\) by (2.4) and periodicity. This is \(O(q)\) for \(k\le2\). The regular contribution is \(O(q)\) by (6.1), since \(\log P=\beta\log q\). Multiplication by \(M\) in (2.1) proves both estimates of (1.6).

For the reflection, let \(R=\operatorname{diag}(1,-1)\). The identities \(Rg_{d,q}R=g_{-d,q}\) and \(g_{2q-d,q}=g_{-d,q}(u_1^-)^2\) give the reflected lattice in the quotient. Conjugation by \(R\) preserves the shortest vector length and replaces the Siegel test by \(\phi\circ R\). For real \(W_1,W_2\) the kernels at \(d\) and \(2q-d\) are complex conjugates. For complex weights the reflection still preserves the geometry used for the positive envelope. The two-prime assertion bounds a weighted nonnegative sum from above. The pair \((q,q)\) supplies one unweighted representation and Mangoldt weight \((\log q)^2\). A pointwise lower bound of order \(q/(\log q)^2\) for prime pairs, or of order \(q\) for the Mangoldt correlation without the kernel, requires a separate argument.

## Appendix A. Lean 4.36.0 finite certificate blueprint

The repository pins both Lean and Mathlib to version 4.36.0. The blocks below can be concatenated into one Lean input. The `Spec` declarations are typed propositions that state the finite proof obligations. The declarations ending in `_verified` and the rational theorems in A.2 give proofs for a subset of those obligations. The remaining finite proofs and the separate analytic interfaces in A.3 are implementation work.

### A.1. Finite algebra and reindexing

The root specialization uses \(q,p>0\) so that \(\sqrt q,\sqrt p\ne0\). The cleared Atkin–Lehner matrix contract makes \(u\ne0\) and \(u^2=r\) explicit. The shift \(t\) in the real specialization, and \(s,j,y_1,y_2\) in the fibre, are signed integers. Positive natural lengths and moduli are converted to \(\mathbb Z\) before division or divisibility with signed inputs. The fibre allows \(V=1\), with inverse witness \(z=0\) and the universal congruence. The Kloosterman index is \((\mathbb Z/V\mathbb Z)^\times\) for \(V\ne0\), so at \(V=1\) it is a singleton and the phase is \(1\) for the usual additive character.

The other finite indices are the displayed prime finsets, their dyadic filters, the divisor lattice, and explicit \(\mathrm{Finset.range}\) residue representatives. `HeckeInversionSpec` takes the finite Hecke product law as a premise. Group the divisor pairs in its expansion by their product and use \(\sum_{e\mid u}\mu(e)=\mathbf1_{u=1}\). The finite cover count \((p+1)(r+1)\) remains a counting obligation on pairs of projective lines over the residue fields. Haar disintegration belongs to A.3.

```lean
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace Paper17
abbrev Mat₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K
def g {K : Type*} [Field K] (M t : K) : Mat₂ K :=
  !![M⁻¹, 0; t * M⁻¹, M]
def diag {K : Type*} [Field K] (u : K) : Mat₂ K :=
  !![u⁻¹, 0; 0, u]
def lower (K : Type*) [Ring K] : Mat₂ K := !![1, 0; 1, 1]
def GammaUpper (N : ℕ) (A : Mat₂ ℤ) : Prop :=
  A.det = 1 ∧ (N : ℤ) ∣ A 0 1

def ConjGSpec : Prop :=
  ∀ (K : Type) [Field K] (M u t : K), M ≠ 0 → u ≠ 0 →
    diag u * g M t * diag (u⁻¹) = g M (u^2 * t)

def ConjRealSpec : Prop :=
  ∀ (q p : ℕ) (t : ℤ),
    0 < q → 0 < p →
    diag (Real.sqrt p) * g (Real.sqrt q) (t : ℝ) *
      diag ((Real.sqrt p)⁻¹) = g (Real.sqrt q) ((p : ℝ) * (t : ℝ))

def LowerSpec : Prop :=
  (∀ N, GammaUpper N (lower ℤ)) ∧
  ∀ (K : Type) [Field K] (M t : K), M ≠ 0 →
    g M (t + M^2) = g M t * lower K

def integralMatrix (A : Mat₂ ℚ) : Prop :=
  ∃ B : Mat₂ ℤ, A = B.map (Int.castRingHom ℚ)

def conjRat (p : ℕ) (A : Mat₂ ℤ) : Mat₂ ℚ :=
  !![(A 0 0 : ℚ), (A 0 1 : ℚ) / p; (p : ℚ) * (A 1 0 : ℚ), (A 1 1 : ℚ)]

def HeckeCoverSpec : Prop :=
  ∀ (p r : ℕ) (A : Mat₂ ℤ), Nat.Prime p → Nat.Prime r → p ≠ r → A.det = 1 →
    ((integralMatrix (conjRat p A) ∧ integralMatrix (conjRat r A)) ↔
      GammaUpper (p*r) A)

def HeckeIntersectionSpec : Prop :=
  ∀ (p r : ℕ) (B : Mat₂ ℤ), Nat.Prime p → Nat.Prime r → p ≠ r → B.det = 1 →
    ((∃ A : Mat₂ ℤ, GammaUpper (p*r) A ∧ conjRat p A = B.map (Int.castRingHom ℚ)) ↔
      (r : ℤ) ∣ B 0 1 ∧ (p : ℤ) ∣ B 1 0)

def CoverDegreeSpec : Prop :=
  ∀ (p r : ℕ) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
    Nat.Prime p → Nat.Prime r → p ≠ r →
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A ∈ H ↔
      (p : ℤ) ∣ (A : Mat₂ ℤ) 1 0 ∧ (r : ℤ) ∣ (A : Mat₂ ℤ) 0 1) →
    H.index = (p+1)*(r+1)

def upper (t : ℝ) : Mat₂ ℝ := !![1, t; 0, 1]
noncomputable def aDiag (x : ℝ) : Mat₂ ℝ :=
  !![Real.sqrt x, 0; 0, (Real.sqrt x)⁻¹]

def ProgressionRebaseSpec : Prop :=
  ∀ (q b J j : ℕ) (t : ℝ), 0 < q → 0 < b → 0 < J → j < J →
    aDiag b * aDiag J * upper ((j : ℝ) / J) *
        (aDiag ((q : ℝ) / ((b : ℝ) * J)) * upper t) =
      aDiag q * upper (t + (b : ℝ) * j / q)

def ReflectionSpec : Prop :=
  ∀ (K : Type) [Field K] (M t : K), M ≠ 0 →
    let R : Mat₂ K := !![1, 0; 0, -1]
    R * g M t * R = g M (-t)

def omega (P : Finset ℕ) (m : ℕ) : ℕ :=
  (P.filter (fun p => p ∣ m)).card

def RamareSpec : Prop :=
  ∀ (P : Finset ℕ) (p m : ℕ),
    (∀ r ∈ P, Nat.Prime r) → p ∈ P → 0 < m → ¬ p ∣ m →
    omega P (p*m) = 1 + omega P m ∧
    (ArithmeticFunction.moebius (p*m) : ℚ) / (omega P (p*m) : ℚ) =
      -(ArithmeticFunction.moebius m : ℚ) / (1 + (omega P m : ℚ))

def block (P : Finset ℕ) (e : ℕ) : Finset ℕ :=
  P.filter fun p => 2^e ≤ p ∧ p < 2^(e+1)

def OccupiedSpec : Prop :=
  ∀ (P : Finset ℕ) (m : ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) → (∃ p ∈ P, p ∣ m) →
    ∃! e : ℕ, (∃ p ∈ block P e, p ∣ m) ∧
      ∀ r ∈ P, 2^(e+1) ≤ r → ¬ r ∣ m

def UpperBlockSpec : Prop :=
  ∀ (P : Finset ℕ) (e p v w : ℕ),
    (∀ r ∈ P, Nat.Prime r) → p ∈ block P e →
    let high := ∏ r ∈ P.filter (fun r => 2^(e+1) ≤ r), r
    v ∣ high → w ∣ high →
    Nat.Coprime p (Nat.lcm v w) ∧ Nat.lcm p (Nat.lcm v w) = p * Nat.lcm v w

def PeriodClasses (a : ℕ → Finset ℕ) (s : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (Finset.range l).filter fun x => ∀ p ∈ s, x % p ∈ a p

def CRTCountSpec : Prop :=
  ∀ (s : Finset ℕ) (a : ℕ → Finset ℕ) (k : ℕ),
    (∀ p ∈ s, Nat.Prime p ∧ a p ⊆ Finset.range p ∧ (a p).card = k) →
    (PeriodClasses a s (∏ p ∈ s, p)).card = k ^ s.card

def SelbergFormSpec : Prop :=
  ∀ (P : Finset ℕ) (Q : ℕ) (g w : ℕ → ℚ) (lam : ℕ → ℚ),
    let V := (Finset.range (Q+1)).filter fun v => 0 < v ∧ v ∣ (∏ p ∈ P, p)
    ∀ (_hg : ∀ v ∈ V, g v ≠ 0) (_hw : ∀ u ∈ V, w u ≠ 0),
      (∀ v ∈ V, ∀ e ∈ V,
        g (Nat.lcm v e) =
          g v * g e * ∑ u ∈ V.filter (fun u => u ∣ Nat.gcd v e), (w u)⁻¹) →
      ∑ v ∈ V, ∑ e ∈ V, lam v * lam e * g (Nat.lcm v e) =
        ∑ u ∈ V, (∑ v ∈ V.filter (fun v => u ∣ v), g v * lam v)^2 / w u

def InvMod (V : ℕ) (a b : ℤ) : Prop := (V : ℤ) ∣ a*b - 1

def FiberSpec : Prop :=
  ∀ (U V : ℕ) (j z y₁ y₂ : ℤ), 0 < V → InvMod V (U : ℤ) z →
    ((U : ℤ)*y₁ - (V : ℤ)*y₂ = j ↔
      (V : ℤ) ∣ y₁ - j*z ∧ y₂ = ((U : ℤ)*y₁ - j) / (V : ℤ))

def GcdReduceSpec : Prop :=
  ∀ (N₁ N₂ : ℕ) (s j y₁ y₂ : ℤ), 0 < N₁ → 0 < N₂ →
    let g₀ := Nat.gcd N₁ N₂
    let U := N₁ / g₀
    let V := N₂ / g₀
    (N₁ : ℤ)*y₁ - (N₂ : ℤ)*y₂ = s →
      (g₀ : ℤ) ∣ s ∧
      (s = (g₀ : ℤ)*j → (U : ℤ)*y₁ - (V : ℤ)*y₂ = j)

def kl (V : ℕ) [NeZero V] (e : ZMod V → ℂ) (a b : ZMod V) : ℂ :=
  ∑ x : (ZMod V)ˣ, e (a * (x : ZMod V) + b * ((x⁻¹ : (ZMod V)ˣ) : ZMod V))

def KlScaleSpec : Prop :=
  ∀ (V : ℕ) [NeZero V] (e : ZMod V → ℂ) (a b : ZMod V) (r : (ZMod V)ˣ),
    kl V e a (b * ((r⁻¹ : (ZMod V)ˣ) : ZMod V)) =
      kl V e (((r⁻¹ : (ZMod V)ˣ) : ZMod V) * a) b

def KlOneSpec : Prop := ∀ e : ZMod 1 → ℂ, kl 1 e 0 0 = e 0

def AtkinPhaseSpec : Prop :=
  ∀ (r v V : ℕ) (a b d b₀ d₀ : ℤ), 0 < r → 0 < v → 0 < V →
    Nat.Coprime r v → v ∣ V →
    (r : ℤ)*d₀ - (v : ℤ)*b₀ = 1 →
    (r : ℤ)*a*d - b*(V : ℤ) = 1 →
      Nat.Coprime r V ∧
      ((r*v : ℕ) : ℤ) ∣ (r : ℤ)*((V : ℤ)*d₀ - (v : ℤ)*d) ∧
      InvMod V ((r : ℤ)*a) d

def AtkinMatrixSpec : Prop :=
  ∀ (r v V : ℕ) (a b d b₀ d₀ : ℤ) (u : ℝ),
    0 < r → 0 < v → 0 < V → u ≠ 0 → u^2 = (r : ℝ) →
    Nat.Coprime r v → v ∣ V →
    (r : ℤ)*d₀ - (v : ℤ)*b₀ = 1 → (r : ℤ)*a*d - b*(V : ℤ) = 1 →
    let h : Mat₂ ℤ :=
      !![(r:ℤ)*a*d₀ - b*(v:ℤ), b - a*b₀;
        (r:ℤ)*((V:ℤ)*d₀ - (v:ℤ)*d), (r:ℤ)*d - (V:ℤ)*b₀]
    let x : Mat₂ ℝ := !![(a:ℝ)*u, (b:ℝ)/u; (V:ℝ)*u, (d:ℝ)*u]
    let σinv : Mat₂ ℝ :=
      u⁻¹ • !![(r:ℝ)*(d₀:ℝ), -(b₀:ℝ); -(r:ℝ)*(v:ℝ), (r:ℝ)]
    h.det = 1 ∧ ((r*v:ℕ):ℤ) ∣ h 1 0 ∧ x * σinv = h.map (Int.castRingHom ℝ)

def badPrimeDivisors (m n L : ℕ) : Finset ℕ :=
  (Nat.gcd m n).divisors.filter fun e => Nat.Coprime e L

def HeckeInversionSpec : Prop :=
  ∀ (L : ℕ) (lam : ℕ → ℂ), 0 < L →
    (∀ m n : ℕ, 0 < m → 0 < n →
      lam m * lam n = ∑ d ∈ badPrimeDivisors m n L, lam (m*n / d^2)) →
    ∀ m n : ℕ, 0 < m → 0 < n →
      lam (m*n) = ∑ e ∈ badPrimeDivisors m n L,
        (ArithmeticFunction.moebius e : ℂ) * lam (m/e) * lam (n/e)

noncomputable def mobiusCut (z : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ z then ArithmeticFunction.moebius n else 0, by simp⟩

def oneSeq : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else 1, by simp⟩

def HB3Spec : Prop :=
  ∀ z n : ℕ, 0 < n → n ≤ z^3 →
    ArithmeticFunction.moebius n =
      3 * mobiusCut z n - 3 * (oneSeq * (mobiusCut z)^2) n +
      (oneSeq^2 * (mobiusCut z)^3) n

noncomputable def ParitySpec : Prop := by
  classical
  exact ∀ (q : ℕ) [NeZero q] (j : Bool) (X : Finset (DirichletCharacter ℂ q)),
    Nat.Prime q → 2 < q →
    (∀ χ, χ ∈ X ↔ χ ≠ 1 ∧ χ (-1) = (if j then -1 else 1)) →
    ∀ u n : (ZMod q)ˣ,
      (∑ χ ∈ X, χ (u : ZMod q) * star (χ (n : ZMod q))) / ((q : ℂ) - 2) =
        ((q : ℂ) - 1) / (2 * ((q : ℂ) - 2)) *
          ((if (u : ZMod q) = (n : ZMod q) then 1 else 0) +
           (if j then -1 else 1) * (if (u : ZMod q) = -(n : ZMod q) then 1 else 0)) -
        (if j then 0 else 1) / ((q : ℂ) - 2)

noncomputable def GaussParitySpec : Prop := by
  classical
  exact ∀ (q : ℕ) [NeZero q] (j : Bool) (X : Finset (DirichletCharacter ℂ q))
    (e : ZMod q → ℂ), Nat.Prime q → 2 < q → e 0 = 1 →
    (∀ x y, e (x + y) = e x * e y) → (∃ x, e x ≠ 1) →
    (∀ χ, χ ∈ X ↔ χ ≠ 1 ∧ χ (-1) = (if j then -1 else 1)) →
    ∀ z : (ZMod q)ˣ,
      (∑ χ ∈ X, (∑ x : ZMod q, star (χ x) * e x) * χ (z : ZMod q)) /
        ((q : ℂ) - 2) =
      ((q : ℂ) - 1) / (2 * ((q : ℂ) - 2)) *
        (e (z : ZMod q) + (if j then -1 else 1) * e (-(z : ZMod q))) +
      (if j then 0 else 1) / ((q : ℂ) - 2)

theorem conjG_verified : ConjGSpec := by
  intro K _ M u t hM hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, diag, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

theorem lower_mem_verified (N : ℕ) : GammaUpper N (lower ℤ) := by
  simp [GammaUpper, lower, Matrix.det_fin_two]

theorem klOne_verified : KlOneSpec := by
  intro e
  simp [kl]

theorem conjReal_verified : ConjRealSpec := by
  intro q p t hq hp
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa [Real.sq_sqrt (le_of_lt hp')] using
    conjG_verified ℝ (Real.sqrt q) (Real.sqrt p) (t : ℝ)
      (ne_of_gt (Real.sqrt_pos.2 hq')) (ne_of_gt (Real.sqrt_pos.2 hp'))

theorem lower_verified : LowerSpec := by
  refine ⟨lower_mem_verified, ?_⟩
  intro K _ M t hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, lower, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

theorem reflection_verified : ReflectionSpec := by
  intro K _ M t _
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]

theorem klScale_verified : KlScaleSpec := by
  intro V _ e a b r
  unfold kl
  refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ ?_
  intro x
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev]
  congr 1
  have hr : ((r⁻¹ : (ZMod V)ˣ) : ZMod V) * (r : ZMod V) = 1 := r.inv_mul
  linear_combination -(a * (x : ZMod V)) * hr

theorem fiber_verified : FiberSpec := by
  intro U V j z y₁ y₂ hV hinv
  have hV0 : (V : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hV)
  obtain ⟨c, hc⟩ := hinv
  constructor
  · intro hy
    refine ⟨⟨y₂*z-c*y₁, ?_⟩, ?_⟩
    · linear_combination z * hy - y₁ * hc
    · have he : ((U : ℤ) * y₁ - j) = (V : ℤ)*y₂ := by linarith
      rw [he, Int.mul_ediv_cancel_left _ hV0]
  · rintro ⟨⟨b, hb⟩, he⟩
    have hdvd : (V : ℤ) ∣ (U : ℤ)*y₁ - j := by
      refine ⟨j*c+(U : ℤ)*b, ?_⟩
      linear_combination (U : ℤ)*hb + j*hc
    have hrec := Int.ediv_mul_cancel hdvd
    rw [← he] at hrec
    linarith

theorem ramare_verified : RamareSpec := by
  intro P p m hPrime hp _ hpm
  have hpp : p.Prime := hPrime p hp
  have heq :
      P.filter (fun r => r ∣ p*m) = insert p (P.filter (fun r => r ∣ m)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hr, hd⟩
      have hrp := hPrime r hr
      rcases hrp.dvd_mul.mp hd with h | h
      · exact Or.inl ((hpp.dvd_iff_eq hrp.ne_one).mp h).symm
      · exact Or.inr ⟨hr, h⟩
    · rintro (rfl | ⟨hr, h⟩)
      · exact ⟨hp, dvd_mul_right _ _⟩
      · exact ⟨hr, dvd_mul_of_dvd_right h p⟩
  have hmem : p ∉ P.filter (fun r => r ∣ m) := by simpa [hp] using hpm
  have hcard : omega P (p*m) = 1 + omega P m := by
    unfold omega
    rw [heq, Finset.card_insert_of_notMem hmem, Nat.add_comm]
  refine ⟨hcard, ?_⟩
  rw [hcard, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hpp.coprime_iff_not_dvd.mpr hpm), ArithmeticFunction.moebius_apply_prime hpp]
  simp

end Paper17
```

### A.2. Exponents and elementary real estimates

1. **Sampling and stratification.** For \(\eta<\sigma/(2(1+c+\sigma))\), check \(-\sigma+\eta(c+\sigma)\le-\eta\). With \(U_R=T_0R^{1/8}\), \(R\le P=q^\beta\), \(Q=q^\rho\), the sampling error in the second factor of (3.6), divided by \(q\), has exponent bounded by
   \[
   -\kappa+C\xi+(9C/8+2)\beta+(2C+2)\rho.
   \]
   The parameter condition \((9C/8+2)\beta+(2C+2)\rho<\kappa/2\), together with \(C\xi<\kappa/4\), makes this less than \(-\kappa/4\). Establish \(Q^2\ll qL_R/R\) from the same strict inequality. Verify the exponents \(-1/8,-7/8,-1/8\) obtained from \(L_R/U_R\), \(U_RL_R/R\), and the square root in (3.6). On \(R=2^j\), \(\sum_R L_RR^{-a}\ll_a1/\log P\) follows from the geometric series and its first moment for \(a>0\). The exponent \(-\beta/8\) from \(1/T\) and the transfer exponent \(-\vartheta\) dominate \(1/\log q\) eventually.
2. **Weight on prime powers.** For \(k=1,2\) and \(T=(\log q)^2\), show \((\log q)^k/T\le1\). For \((2C+4)\rho<\kappa/2\) check \(-\kappa+(2C+4)\rho<-\kappa/2\). These are the two exponents for truncation and the two-residue sieve in §6.
3. **Kuznetsov bookkeeping.** Verify \(C_{\rm mod}^2\asymp(rB/g)(Bq/g)\), \(Y^{-2\theta}|j|^\theta\sqrt{DN}=C_{\rm mod}^{2\theta}(DN)^{1/2-\theta}\), and the exponents obtained from (4.18) after multiplication by \(A=q/B\) and a square root. In (4.12) the \(L_0/L\) factor changes \(N/(d'eL_0)\) to a term bounded by \(N/L\) after taking out \(aN\). These are elementary ordered inequalities and monomial identities once the spectral input is supplied.
4. **Rational saving.** With \(\theta=7/64\), verify
   \[
   \frac{1-2\theta}{5+2\theta}=\frac{25}{167},\qquad
   \frac{1-2\theta}{7+2\theta}=\frac{25}{231}.
   \]
   The functions \(\gamma/2\) and \((25-167\gamma)/128\) intersect at \(25/231\). Their minimum is positive exactly on \(0<\gamma<25/167\), reaches its maximum \(25/462\) at the intersection, and equals \(33/1024\) at \(1/8\). Verify the smooth-part margin \(\min(\delta_0/2,(25-334\delta_0)/128)>0\) for \(0<2\delta_0<25/167\). The Lean block below proves the rational statements. The same affine inequalities apply over the reals by the corresponding ordered-field proof. The \(q^\varepsilon\) convention then allows any strictly smaller positive fixed saving.

The following rational proofs use the imports from A.1.

```lean
namespace Paper17.Finite

def shortSaving (gamma : ℚ) : ℚ := min (gamma / 2) ((25 - 167 * gamma) / 128)

theorem shortSaving_pos (gamma : ℚ) :
    0 < shortSaving gamma ↔ 0 < gamma ∧ gamma < 25 / 167 := by
  rw [shortSaving, lt_min_iff]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem shortSaving_peak (gamma : ℚ) : shortSaving gamma ≤ 25 / 462 := by
  by_cases h : gamma ≤ 25 / 231
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem shortSaving_peak_iff (gamma : ℚ) :
    shortSaving gamma = 25 / 462 ↔ gamma = 25 / 231 := by
  constructor
  · intro h
    have h1 : shortSaving gamma ≤ gamma / 2 := min_le_left _ _
    have h2 : shortSaving gamma ≤ (25 - 167 * gamma) / 128 := min_le_right _ _
    linarith
  · rintro rfl
    norm_num [shortSaving]

theorem shortSaving_one_eighth : shortSaving (1 / 8) = 33 / 1024 := by
  norm_num [shortSaving]

theorem smoothSaving_pos (d : ℚ) (h0 : 0 < d) (h1 : 2 * d < 25 / 167) :
    0 < min (d / 2) ((25 - 334 * d) / 128) := by
  rw [lt_min_iff]
  constructor <;> linarith

theorem thetaThresholds :
    (1 - 2 * (7 / 64 : ℚ)) / (5 + 2 * (7 / 64 : ℚ)) = 25 / 167 ∧
    (1 - 2 * (7 / 64 : ℚ)) / (7 + 2 * (7 / 64 : ℚ)) = 25 / 231 := by
  norm_num

theorem samplingLedger (κ C ξ beta rho : ℚ)
    (h : (9 * C / 8 + 2) * beta + (2 * C + 2) * rho < κ / 2)
    (hx : C * ξ < κ / 4) :
    -κ + C * ξ + (9 * C / 8 + 2) * beta + (2 * C + 2) * rho < - κ / 4 := by
  linarith

theorem doubleResidueLedger (κ C rho : ℚ)
    (h : (2 * C + 4) * rho < κ / 2) :
    -κ + (2 * C + 4) * rho < - κ / 2 := by
  linarith

theorem markovLedger (k C₀ beta rho : ℚ) (hk : k ≤ 2)
    (hb : 0 ≤ C₀ * beta) (hr : 0 < rho) (h : 4 * C₀ * beta < rho) :
    k * C₀ * beta / rho < 1 / 2 := by
  apply (div_lt_iff₀ hr).2
  calc
    k * C₀ * beta = k * (C₀ * beta) := by ring
    _ ≤ 2 * (C₀ * beta) := mul_le_mul_of_nonneg_right hk hb
    _ < 1 / 2 * rho := by linarith

end Paper17.Finite
```

### A.3. Named analytic interfaces

The following are mathematical interface specifications for later instantiation. The Lean declarations in A.1 and proofs in A.2 concern the finite portion. Each estimate below is a separate analytic obligation. In the unconditional interfaces, all constants are uniform in the arithmetic, cover and spectral parameters in the stated ranges. Dependence on a profile is through the indicated fixed seminorms.

| Interface | Input and guarantee |
|---|---|
| `siegel_mean` | For a complex Schwartz function \(\phi\) on \(\mathbb R^2\) and probability Haar measure on \(X\), its Siegel transform is absolutely integrable and \(\int_X\mathcal S\phi=\int_{\mathbb R^2}\phi\). The same formula for a nonnegative ball majorant gives the Haar shortest-vector tail \(O(u^2)\) for \(0<u\le1\). |
| `cusp_cutoffs` | For an odd prime \(q\), the full sample \(t\bmod q\) has \(\#\{\lambda_t\le u\}\ll qu^2\) when \(q^{-1/2}\le u\le1\), and no such points below \(q^{-1/2}\). For centered \(F_0\) from a fixed Schwartz test and \(T\ge U\ge T_0\), the compactly supported \(G_T\) has mean zero, sup norm \(O_\phi(T)\), bounded \(L^1\) norm and full-residue \(L^1\) error \(O_\phi(q/T)\). The positive smooth envelopes of \(\lvert G_T\rvert\) and \(\lvert G_T-G_U\rvert\) have Haar means \(O_\phi(1)\) and \(O_\phi(U^{-1})\). Their order-\(j\) norms are \(O_{\phi,j}(T^{C_j})\) for each fixed \(j\), with the exponent independent of \(q,\phi,U,T\). |
| `hecke_pairing` | For distinct primes \(p,r\), probability Haar disintegration over the shared cover gives (2.5), with degree \((p+1)(r+1)\) and the stated unitary left translation. The normalized operator has \(L^2_0\) norm \(O((pr)^{-1/2+7/64})\) on the full real quotient, uniformly in \(p,r\). |
| `kl_sharp_progression` | For level one or the principal projective cover of odd squarefree level \(pr\), a smooth compact test has the average error (2.8) at every basepoint and every integer \(J\ge1\), with absolute \(\sigma,c,j_0\). For \(h,\ell\) positive integers, \(0\le J\le q\), and any integer starting point, (2.9) yields the unnormalized error \(O(q^{1-\kappa}(h\ell)^C N^{3/2}\|\Phi\|_{C^{j_0}})\) on the base or the stated intermediate cover. Integer offset reduction on that cover uses \(u_1\). The coprimality \((h,q)=1\) is needed for the full-residue permutation in the cutoff error. |
| `mertens_sieve_support` | For \(P\ge2\), take absolute \(C_0\) with \(\sum_{p\le P}(\log p)/p\le C_0\log P\) and \(\prod_{p\le P}(1-1/p)\asymp1/\log P\). For sieve dimension \(k=1,2\) on odd primes, \(P=q^\beta\), \(Q=q^\rho\), and \(4C_0\beta<\rho\), at least half the Euler weight remains below \(Q\). The arithmetic input is uniform in the lower end \(2R\) of the one-dimensional prime set. |
| `residue_poisson_and_tails` | For a Schwartz test \(\psi\), integer \(c\ge1\) and any residue \(b\bmod c\), \(\sum_{n\equiv b\bmod c}\psi(n)=c^{-1}\sum_{k\in\mathbb Z}\widehat\psi(k/c)e(kb/c)\). At scale \(X>0\), with bounded rescaled seminorms and fixed compact support, the Fourier tail is \(O_D(X(1+X\lvert\xi\rvert)^{-D})\) for every fixed \(D\). This includes the singleton residue for \(c=1\). |
| `signed_inverse_kuznetsov` | For \(r,v\ge1\) coprime, \(L=rv\), use \(\infty,1/v\) with the scaling of §4.3 and trivial nebentypus. For positive integer parameters \(m,n\), either sign of \(n\), and a smooth compact Bessel test on \((0,\infty)\), the \(S_{\infty,1/v}/c\) modulus sum is the Maass and continuous spectra, with the holomorphic spectrum added for the same sign. The geometric-to-spectral formula used here also holds for equivalent cusps. |
| `bessel_transforms` | For \(Y>0\) and support \(y\asymp Y\), the transformed norms are linear in finitely many fixed scaled seminorms. They are \(O(1+\lvert\log Y\rvert)\) at bounded real parameters, \(O((1+Y)(1+\lvert t\rvert)^{-5/2})\) at large real parameters or holomorphic weights, and \(O((1+\lvert\log Y\rvert)\max(1,Y^{-2\theta}))\) for \(\lvert\Im t\rvert\le\theta\). The Fourier decay in (4.11) is kept under these bounds. |
| `di_unshifted` | For \(L_0\ge1\), \(N\ge1/2\), \(T\ge1\), and finitely supported \(c_n\) on a positive dyadic interval of scale \(N\), the harmonic square sum is \(O_\varepsilon((L_0N(1+T))^\varepsilon((1+T)^2+N/L_0)\|c\|_2^2)\). Here the Maass window includes bounded exceptional parameters, and the holomorphic window uses weight and Petersson normalization. |
| `bm_stretch_atkin_lehner` | For \(L_0\mid L\) and \(d\mid L/L_0\), a primitive unit vector has embedding factor \(O_\varepsilon(L^\varepsilon\sqrt{L_0/L})\), stretch coefficient \(\sqrt d\,\rho_F(n/d)\mathbf1_{d\mid n}\) in harmonic normalization, and old-basis coefficients \(O_\varepsilon(L^\varepsilon)\). Atkin–Lehner slash is unitary on each whole spectral window. Combining this interface with `di_unshifted` and (4.13) gives (4.12), including \(N/L\). |
| `kim_sarnak_parameters` | For primitive Maass cusp forms of trivial nebentypus at any positive level, \(\lvert\Im t\rvert\le7/64\) and \(\lvert\lambda_F(n)\rvert\ll_\varepsilon n^{7/64+\varepsilon}\) for \(n\ge1\), including the ramified local factors. The holomorphic Hecke bound permits exponent zero apart from the divisor loss. |
| `young_eisenstein` | For level \(L\ge1\), trivial nebentypus, \(t\) real and \(n\ne0\), the continuous normalization uses the squared norm \(4\pi\varphi(G_0)\) of §4.4 with the measure convention stated there. The resulting harmonic square bound is (4.15) at infinity and at \(1/v\) when \(v\mid L\) and \((v,L/v)=1\). At \(t=0\) use limiting coefficients. The reciprocal principal Euler product on \(\Re s=1\) costs \(O_\varepsilon((L(2+\lvert t\rvert))^\varepsilon)\). |
| `divisor_ramanujan_weil` | For \(n\ge1\) and each fixed \(k\), \(\tau_k(n)\ll_{k,\varepsilon}n^\varepsilon\). For \(c\ge1\) and signed integers \(m,n\), the composite-modulus bound is \(\lvert S(m,n;c)\rvert\le\tau(c)\sqrt c\,(m,n,c)^{1/2}\), and the Ramanujan specialization satisfies \(\lvert c_c(n)\rvert\le\sum_{d\mid(c,n)}d\). Modulo one the phase is one. |
| `perron_and_conditional_comparison` | For products \(\asymp q\), half-integer endpoints, and sharp product cutoff as in §4.7, truncated Perron at height \(q^6\) has pointwise error \(O(q^{-5})\). The separate GRH comparison in §5.1 assumes Dirichlet GRH only there. For nonprincipal characters of prime conductor the Gao–Zhao left-line bound and the Euler-product right-line bound give the strip estimate uniform in \(q,t\) for fixed \(\delta\), followed by Perron at height \(q^3\). |
| `paper10_afe_and_scalar_transfer` | This comparison-only interface uses the fixed Mellin mode of Paper 10, (10)–(11), for primitive characters modulo an odd prime and critical-line numerator arguments. In the conditional \(2/2\) transfer with fixed \(0<\eta_0<1/16\), the scalar (40) has multiplier \((q-2)(2q)^{1+2\eta_0}/(q-1)\) and remainder \(O_{\eta_0,\varepsilon}(q^{1/2+\eta_0+\varepsilon})\) in (41). Its GRH estimate (52) is \(O_{\eta_0,\varepsilon}(q^{-2\eta_0+\varepsilon})\). The stricter exponent needed for a power-saving discrepancy is the open estimate in §5.3. |
