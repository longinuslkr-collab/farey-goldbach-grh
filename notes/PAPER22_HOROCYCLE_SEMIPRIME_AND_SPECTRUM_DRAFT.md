# Semiprime cancellation on expanding closed horocycles and spectral estimates for a balanced kernel

**Paper 22 · Independent proof draft**

## Abstract

For a prime modulus \(q\), consider the balanced kernel \(K(t)=\sum_{m,y}W_1(m/\sqrt q)W_2(y/\sqrt q)e(tmy/q)\). We prove cancellation of order \(o(q^{3/2}/\log q)\) on semiprimes in a sharp proportional interval whose smaller factor has exponent in \([25/167,3/19]\). The upper endpoint follows from a weighted rough-number estimate, which also bounds the absolute kernel sum on a fixed-ratio semiprime band by \(O(q^{3/2}/(\log q)^{3/2})\). In the bilinear Kuznetsov calculation, retaining the level in the continuous term and the modulus divisibility in the zero completed frequency gives separate thresholds \(1/3\) and \(1/2\). We also prove a Type I bound for sharp intervals that vary with the other factor. An incomplete Eisenstein representation makes it possible to estimate the continuous and old cuspidal terms of the semiprime pairing separately. Its product retains a full main term of cuspidal \(L^2\) mass, and the continuous projection itself can have norm of order at least \(R^{-1/2}\) when the two primes have size \(R\). We give quantitative sufficient conditions for crossing \(1/6\) and isolate the fixed-twist rough sums that suffice to improve the full Möbius estimate.

## 1. Setting and main results

Let \(e(x)=\exp(2\pi i x)\), \(e_q(x)=e(x/q)\), and \(\widehat W(\xi)=\int_{\mathbb R}W(x)e(-x\xi)\,dx\). The odd prime \(q\) tends to infinity. Write \(M=\sqrt q\), take fixed \(W_1,W_2\in C_c^\infty(\mathbb R)\) supported in \([1,2]\), and fix \(I_q=[c_1q,c_2q]\) with \(0<c_1<c_2\). The weights can be complex. Sums over intervals use their integer points. Put
\[
K(t)=\sum_{m,y\ge1}W_1(m/M)W_2(y/M)e_q(tmy),\qquad
S_\mu(q)=\sum_{t\in I_q}\mu(t)K(t).
\tag{1.1}
\]
Let \(\omega\) be a fixed smooth cutoff with values in \([0,1]\), equal to one on \([0,1]\) and zero on \([5/4,\infty)\). For real \(t\) and \(1\le D<4q/5\) define
\[
F_{\rm maj}(z)=\iint W_1(x)W_2(y)e(zxy)\,dx\,dy,\qquad
K_{\rm maj,D}(t)
=q\sum_{d\ge1}\frac{\omega(d/D)}d
      \sum_{\substack{j\in\mathbb Z\\(j,d)=1}}F_{\rm maj}(t-qj/d),\qquad
J_D=K-K_{\rm maj,D}.
\tag{1.2}
\]
Here \(F_{\rm maj}\) is Schwartz by integration by parts. For each reduced \(j_0\bmod d\), summing over \(t\bmod q\) and all \(j=j_0+kd\) amounts to summing the Schwartz function at all integer translates of a fixed point. Thus
\[
\sum_{t\bmod q}|K_{\rm maj,D}(t)|
\ll q\sum_{d\le5D/4}\frac{\varphi(d)}d\ll qD.
\tag{1.3}
\]
This applies to \(I_q\) with a bounded multiplicity factor. For each integer \(t\asymp q\) the number of separated pairs \(ab=t\) is \(O_\varepsilon(q^\varepsilon)\), and for semiprimes it is at most two. The original fixed-power convention is \(D=q^{1/2-\vartheta}\), with fixed \(0<\vartheta<1/2\) [P16, P17]. We also use a logarithmic cutoff in Theorem 4.

**Theorem 1 (semiprimes in a closed exponent band).** Put \(a_0=25/167\), \(b_0=3/19\). Then
\[
\sum_{\substack{p_1p_2\in I_q,\ p_1\le p_2\\ q^{a_0}\le p_1\le q^{b_0}}}K(p_1p_2)
=o(q^{3/2}/\log q).
\tag{1.4}
\]
The same holds for \(J_D\) with \(D=q^{1/2-\vartheta}\) for each fixed \(0<\vartheta<1/2\). In the unordered convention the number of summands is asymptotic to \((c_2-c_1)(q/\log q)\log[b_0(1-a_0)/(a_0(1-b_0))]\). Counting both orderings multiplies the count and the sum by two for large \(q\).

**Theorem 2 (absolute bounds on rough sets).** Define \(P^-(1)=+\infty\) and let \(P^-(n)\) be the least prime factor for \(n>1\). For every fixed \(\beta>0\), let \(\mathcal A\subset I_q\) consist of integers satisfying \(P^-(t)>q^\beta\). There are absolute \(\kappa>0\) and a fixed \(C>0\) such that, for \(T\ge U\) above a fixed constant,
\[
\sum_{t\in\mathcal A}|K(t)|
\ll_{\beta} M\left(U|\mathcal A|+\frac{q}{U\log q}
                 +q^{1-\kappa/2}T^C+\frac qT\right).
\tag{1.5}
\]
For fixed \(0<\xi<1/2\), \(c>1\), and \(q^\xi\le X\le q^{1-\xi}\) this implies
\[
\sum_{\substack{p_1p_2\in I_q\\ X\le p_1\le cX}} |K(p_1p_2)|
 \ll_{\xi,c}q^{3/2}/(\log q)^{3/2}.
\tag{1.6}
\]
In a union of \(m=o(\log q)\) comparable-ratio bands with both prime factors bounded below by a fixed positive power, the bound is \(O(\sqrt m\,q^{3/2}/(\log q)^{3/2})\), in particular \(o(q^{3/2}/\log q)\).

**Theorem 3 (continuous spectrum, the completed zero frequency, and sharp Type I).** For \(AB\asymp q\), \(B=q^\gamma\), \(0<\gamma<1/2\), let \(S_{\rm II}=\sum_{a,b}\alpha_a\beta_bK(ab)\), with bounded coefficients on fixed positive proportional intervals of scales \(A,B\). Normalize the coefficient bounds to one for the square \(\mathcal E\) in (4.1). In the fixed-level completion of §4,
\[
|\mathcal E_{\rm cont}|\ll_\varepsilon q^{3/2+\varepsilon}B^{5/2},
\qquad
|\mathcal E_{\ell=0}|\ll_\varepsilon q^{3/2+\varepsilon}B^2.
\tag{1.7}
\]
The corresponding square-root bounds are \(q^{5/4+\varepsilon}B^{3/4}\) and \(q^{5/4+\varepsilon}B^{1/2}\). Their strict thresholds are \(1/3\) and \(1/2\), respectively. The joint cuspidal estimate with loss \(q^{\lambda/2}\) in the square budget (4.11) gives a power saving whenever \(3\gamma+\lambda<1\). For either \(L_*=K\) or \(J_D\) and arbitrary individual integer intervals \(I_a\) of length \(O(B)\), one also has
\[
\sum_{a\asymp A}|\alpha_a|\left|\sum_{b\in I_a} L_*(ab)\right|
  \ll_\varepsilon \|\alpha\|_\infty A q^\varepsilon(B+q\log q).
\tag{1.8}
\]
This is \(O_\varepsilon(\|\alpha\|_\infty A q^{1+\varepsilon})\) if \(B\le q\) and gives a power saving for a fixed \(\gamma>1/2\).

**Theorem 4 (Eisenstein substitution and the residual spectrum).** Fix \(A_*>1\), set \(D=M/(\log q)^{A_*}\), and let \(p\ne r\asymp R=q^\gamma\) be primes, with fixed \(0<\gamma<1/2\). The paired test \(H\) of §5 is a product of two pullbacks of the mean-zero incomplete Eisenstein \(F_D\) associated with \(J_D\).

1. For every fixed Sobolev order \(s\),
   \(\|P_{\rm cont}H\|_{W^s(\mathrm{prob})}\ll R^{-1/2}(\log q)^{C_s}\).
   The nonzero-frequency continuous term in the smooth short-arc pairing is \(O_\varepsilon(q^{-1/2+\varepsilon}R)\). If \(W_1,W_2\ne0\), the projection norm is \(\gg R^{-1/2}\) along a family of comparable prime pairs. The true old cuspidal part is \(O_\varepsilon(q^{-3/8+\varepsilon}R^{15/8})\).
2. For nonzero \(W_1,W_2\), \(\|F_D\|_2\gg 1\). For fixed \(\gamma>0\), \(\|P_{\rm cusp}H\|_2^2=\|F_D\|_2^4+o(1)\) in probability Haar measure.
3. A uniform saving \(q^\sigma\) over the ambient eighth-moment budget \(qR\) for Maaß forms new at both \(p\) and \(r\) gives the exponent \((19\gamma-3-\sigma)/8\), up to an arbitrarily small loss. A fixed \(\sigma>1/6\), uniformly on the enlarging band as specified in §5.4, suffices to extend Theorem 1 beyond \(1/6\). Alternatively, the uniform short-arc variance in (5.14) suffices. For the full Möbius sum the fixed-twist rough estimates in (6.1) suffice, with an explicit finite-sector truncation error.

Throughout, \(O_\varepsilon(q^\varepsilon)\) permits every \(\varepsilon>0\) with a corresponding constant. Constants may also depend on fixed smooth weights, fixed proportional endpoints, and fixed compact ranges of exponents. The proofs use named analytic theorems on automorphic spectra and horocycle sampling. The local identities, density calculations, endpoint passages, and exponent conversions are given below.

## 2. Absolute kernel bounds on rough sets

### 2.1. Lattice realization and cusp cutoffs

Put \(G=\mathrm{SL}_2(\mathbb R)\), \(\Gamma=\mathrm{SL}_2(\mathbb Z)\), and \(X=G/\Gamma\), with Haar probability. Let \(\widehat W(\xi)=\int_{\mathbb R}W(x)e(-x\xi)\,dx\), and set
\[
\begin{split}
g_{t,q}&=\begin{pmatrix}M^{-1}&0\\ tM^{-1}&M\end{pmatrix},\qquad
\phi(u,v)=W_2(u)\widehat W_1(-v),\\
F(g\Gamma)&=\sum_{\boldsymbol v\in g\mathbb Z^2\setminus\{0\}}\phi(\boldsymbol v).
\end{split}
\tag{2.1}
\]
Poisson summation in the variable weighted by \(W_1\) gives \(K(t)=MF(g_{t,q}\Gamma)\). The corresponding lattice vectors are \((y,ty+qj)/M\). The support of \(W_2\) removes the origin. The Haar mean of \(F\) is \((\int W_2)W_1(0)=0\) by the Siegel mean value formula [Si].

Write \(\lambda\) for the length of a shortest nonzero vector. A smooth proper height \(\mathcal H\asymp1+\lambda^{-1}\) is obtained by adding one to the Siegel transform of a nonnegative radial smooth function of compact support equal to one on the unit ball. The lower bound for \(\mathcal H\) follows by counting multiples of a shortest vector. For a ball of radius \(S\ge1\), the lattice-point count is \(O((1+S\lambda)(1+S/\lambda))\), by separating the parallel lines in the direction of a shortest primitive vector. Schwartz decay thus gives \(|F|\ll\mathcal H\). Each fixed-order Lie derivative of \(F\) or \(\mathcal H\) has the same bound, since differentiating a Siegel transform differentiates its Schwartz seed. The Siegel formula also gives \(\mu_X(\mathcal H>u)\ll u^{-2}\).

For the sample at hand, every nonzero vector has length at least \(1/M\). If \(1/M\le s\le1\) and \(\lambda(g_{t,q}\Gamma)\le s\), then a witnessing vector gives integers \(y,r\) with \(0<|y|\le Ms\), \(|r|\le Ms\), and \(r\equiv ty\bmod q\). This pair determines \(t\bmod q\) since \(q\) is prime. There are \(O(qs^2)\) choices. Consequently \(\#\{t\bmod q:\mathcal H(g_{t,q}\Gamma)>u\}\ll q u^{-2}\) for \(u\) larger than a fixed constant, with no points above a constant times \(M\).

Fix a smooth \(\chi:[0,\infty)\to[0,1]\), equal to one on \([0,1]\) and zero on \([2,\infty)\), and fix a nonnegative \(\psi\in C_c^\infty(X)\) of Haar integral one. For \(U\) larger than a fixed \(U_0\), put
\[
c_U=\int_X\chi(\mathcal H/U)F,\qquad G_U=\chi(\mathcal H/U)F-c_U\psi .
\tag{2.2}
\]
Then \(G_U\in C_c^\infty(X)\) has mean zero, \(c_U=O(U^{-1})\), and \(\|G_U\|_\infty=O(U)\). The discrete height count and periodicity give
\[
\sum_{t\bmod q}|F(g_{t,q}\Gamma)-G_T(g_{t,q}\Gamma)|\ll q/T .
\tag{2.3}
\]
Here one integrates the bound on the number of points above height \(u\), starting at a constant times \(T\). The centering constant contributes the same order. On an interval of length \(O(q)\), each residue in (2.3) occurs only \(O(1)\) times.

For \(U_0\le U\le T\), a nonnegative compactly supported smooth majorant of \(|G_T-G_U|\) is
\[
E_{U,T}=[1-\chi(2\mathcal H/U)]\chi(\mathcal H/(2T))\sqrt{1+|F|^2}
   +C_1U^{-1}\psi .
\tag{2.4}
\]
The first cutoff product equals one on \(U\le\mathcal H\le2T\), which contains the support of the difference of the two height cutoffs. Take \(C_1\) to dominate the difference of the centering constants. The height tail gives \(\int_XE_{U,T}\ll U^{-1}\). All fixed-order sup norms of derivatives are \(O(T^C)\) for a suitable fixed \(C\). In particular, derivatives of the lower cutoff on \(\mathcal H\asymp U\) have \(O(\mathcal H)\) factors from derivatives of \(\mathcal H\) paired with reciprocal factors \(U^{-1}\).

### 2.2. Sharp progression sampling

We include the base-level progression estimate used by the sieve. In the notation \(a(s)=\operatorname{diag}(\sqrt s,1/\sqrt s)\) and \(u_x=\begin{psmallmatrix}1&x\\0&1\end{psmallmatrix}\), conjugation by \(\begin{psmallmatrix}0&1\\1&0\end{psmallmatrix}\) identifies \(g_{d,q}\Gamma\) with \(a(q)u_{d/q}\Gamma\), preserving Haar measure and fixed-order norms up to constants. Proposition 7.1 of Khalil and Luethi [KL] gives positive constants \(\sigma,c\) and a fixed differential order \(j_0\) such that
\[
\frac1J\sum_{j=0}^{J-1}\Phi(a(J)u_{j/J}x)
=\int_X\Phi+
O\!\left(J^{-\sigma}\max(1,\operatorname{inj}(x)^{-c})\|\Phi\|_{C^{j_0}}\right).
\tag{2.5}
\]
The proposition allows integer sampling denominator \(J\) by taking its exponent parameter equal to one.

For a progression \(d=d_0+\ell j\) with \(0\le j<J\le q\), let \(x_0\) represent \(d_0/q\bmod1\) in \([0,1)\) and use \(x=a(q/(\ell J))u_{x_0}\Gamma\). Then
\[
a(\ell)a(J)u_{j/J}a(q/(\ell J))u_{x_0}
=a(q)u_{x_0+\ell j/q}.
\tag{2.6}
\]
The adjoint action of \(a(\ell)\) costs at most a fixed power of \(\ell\) in the norm of the translated test. The product of the norms of the representative of \(x\) and its inverse is \(O(\max(q/(\ell J),\ell J/q))\). Conjugating the difference of an integral stabilizer from the identity gives \(\operatorname{inj}(x)\gg\min(q/(\ell J),\ell J/q)\). If \(J\ge q^{1-\xi}\), the factor \(J^{-\sigma}\max(1,\operatorname{inj}(x)^{-c})\) is \(O(\ell^c q^{-\sigma+\xi(\sigma+c)})\). For a small fixed \(\xi>0\) this saves a fixed power of \(q\). If \(J<q^{1-\xi}\), use the trivial error \(2J\|\Phi\|_\infty\). It follows that there are fixed \(\kappa>0\) and \(C\) such that, for a real interval \(I\) of length \(O(q)\),
\[
\sum_{\substack{d\in I\cap\mathbb Z\\d\equiv d_0\bmod\ell}}
 H(g_{d,q}\Gamma)
=\frac{|I|}{\ell}\int_XH
+O\!\left(q^{1-\kappa}\ell^C\|H\|_{C^{j_0}}\right).
\tag{2.7}
\]
Split \(I\) into \(O(1)\) pieces if it contains more than \(q\) points of the progression. Replacing an integer count by \(|I|/\ell\) costs \(O(\|H\|_\infty)\), already absorbed by (2.7).

### 2.3. The upper-bound square and applications

Suppose the members of \(\mathcal A\subset I_q\cap\mathbb Z\) have no prime factor at most \(q^\beta\), where \(\beta>0\) is fixed. Choose \(\rho>0\) with \((2C+2)\rho<\kappa/2\), and then choose a fixed \(0<\beta'\le\beta\) so small that \(4C_0\beta'<\rho\), where \(\sum_{p\le x}(\log p)/p\le C_0\log x\). Sieve only odd primes at most \(P=q^{\beta'}\), using squarefree integers \(v\le Q=q^\rho\) supported on those primes. Shrinking the sieve exponent retains every point in \(\mathcal A\).

For these squarefree integers put \(g(v)=1/v\), \(w(v)=\prod_{p\mid v}(p-1)^{-1}\), and \(G_Q=\sum_{v\le Q}w(v)\), with sums restricted to the permitted prime factors. Set
\[
 y_u=\mu(u)w(u)/G_Q,\qquad
 \lambda_v=g(v)^{-1}\sum_{\substack{v\mid u\\u\le Q}}\mu(u/v)y_u,\qquad
 s(n)=\left(\sum_{\substack{v\le Q\\v\mid n}}\lambda_v\right)^2 .
\tag{2.8}
\]
Möbius inversion gives \(\lambda_1=1\). In particular \(s(n)=1\) on the sifted set. The bound \(|\lambda_v|\le1\) follows by taking absolute values in (2.8) and multiplying each admissible \(j\le Q/v\), \((j,v)=1\), by all divisors of \(v\). This embeds distinct summands of total weight \(\bigl(\sum_{d\mid v}w(d)\bigr)\sum_jw(j)\) in \(G_Q\), and \(\sum_{d\mid v}w(d)=w(v)/g(v)\). Moreover, expanding \(g([v,v'])\) according to \(1/g((v,v'))=\sum_{u\mid (v,v')}1/w(u)\) gives the density
\[
\sum_{v,v'\le Q}\frac{\lambda_v\lambda_{v'}}{[v,v']}
=\sum_{u\le Q}\frac{y_u^2}{w(u)}=G_Q^{-1}\ll (\log P)^{-1}.
\tag{2.9}
\]
To bound the density, normalize all squarefree products of the permitted primes by their unrestricted \(w\)-mass. A given prime \(p\) is then included with probability \(1/p\). The expected logarithm of the product is at most \(C_0\log P\), so at least half the unrestricted mass lies below \(Q\) by Markov's inequality. Mertens' product formula gives the claimed density.

Use \(s\) to majorize the indicator of \(\mathcal A\) against \(E_{U,T}\) in (2.4). The expansion has at most \(Q^2\) pairs, each giving the single residue \(0\bmod[v,v']\) in (2.7), with \([v,v']\le Q^2\). The main term is at most \(O(q/(U\log q))\), by (2.9), and the error is \(O(q^{1-\kappa}Q^{2C+2}T^C)=O(q^{1-\kappa/2}T^C)\). Equations (2.2) and (2.3) now give
\[
\sum_{d\in\mathcal A}|K(d)|
\ll \sqrt q\left(U|\mathcal A|+\frac{q}{U\log q}
                      +q^{1-\kappa/2}T^C+\frac qT\right).
\tag{2.10}
\]
For \(|\mathcal A|\ll q/\log^2q\), take \(U=\sqrt{\log q}\), \(T=(\log q)^2\) to prove Theorem 2. A fixed-ratio band \(p_1\in[Y,cY]\) of semiprimes with both factors at least \(q^\eta\), for fixed \(\eta>0\) and \(c>1\), has the required cardinality. Indeed the two prime ranges have sizes \(O(Y/\log q)\) and \(O(q/(Y\log q))\). This includes the balanced bands, with no change if both orderings are counted.

More generally, a union of \(m\ge1\) bands with uniformly bounded fixed ratios and both factors at least \(q^\eta\) has \(|\mathcal A|\ll mq/\log^2q\). With \(U=\max(U_0,\sqrt{(\log q)/m})\) and \(T=(\log q)^2\), (2.10) gives \(O(\sqrt m\,q^{3/2}/\log^{3/2}q)\) for \(m\ll\log q\). In particular \(m=o(\log q)\) yields \(o(q^{3/2}/\log q)\). The estimate of order \(q^{3/2}/\log^{3/2}q\) with no factor depending on the number of bands is the fixed-band assertion.

## 3. Cancellation on the closed exponent band

### 3.1. The growing closed horocycle and its short-arc pairings

Put \(a_0=25/167\), \(b_0=3/19\). Pass from the right quotient to \(\Gamma\backslash G\) using inversion and the integral matrix \(w=\begin{psmallmatrix}0&-1\\1&0\end{psmallmatrix}\). The exact matrix identities are
\[
wg_{t,q}^{-1}w^{-1}
=\begin{pmatrix}M^{-1}&tM^{-1}\\0&M\end{pmatrix}
=H_qh(t)=h(t/q)a(q^{-1}),\qquad H_q=a(q^{-1}),
\qquad h(x)=\begin{pmatrix}1&x\\0&1\end{pmatrix}.
\tag{3.1}
\]
The induced map is well defined and preserves Haar probability. Explicitly, \(f_U(\Gamma x)=G_U(w^{-1}x^{-1}w\Gamma)\). Thus \(G_U\) becomes a smooth compactly supported mean-zero test \(f_U\) on \(\Gamma\backslash G\), evaluated on the orbit based at \(a(q^{-1})\) with time step one and exact period \(q\). The constituent tests in the paired average are \(f_U\) and \(\overline{f_U}\), so complex \(W_1,W_2\) are allowed.

Take distinct primes \(p,r\in[R,2R)\), and write \(L=pr\). For \(d=p,r\), use the pullback \(f_{U,d}(g)=f_U(a(d)g a(R/d))\). It is left invariant under \(\Gamma_0(d)\), since \(a(d)\gamma a(d)^{-1}\in\Gamma\) for \(\gamma\in\Gamma_0(d)\). At \(g=h(x)a((qR)^{-1})\) its value is \(f_U(h(dx)a(q^{-1}))\). The product \(f_{U,p}\overline{f_{U,r}}\) therefore lives on \(\Gamma_0(L)\backslash G\), has fixed-order sup derivatives \(O_U(1)\), and has unnormalized Sobolev norms \(O_U(R)\) because \([\Gamma:\Gamma_0(pr)]=(p+1)(r+1)\). The bounded right translations \(a(R/d)\) give uniform derivative constants.

For smooth \(\eta_{p,r}\) with support in a fixed compact subset of \((0,\infty)\) and uniform fixed-order derivatives, the Poisson step of [SU, Proposition 7.6, (7.11)–(7.14)] and the spectral estimates in §5.4 below give the smooth-window corollary
\[
\left|\frac Rq\sum_{n\in\mathbb Z}\eta_{p,r}(Rn/q)
     G_U(g_{pn,q}\Gamma)\overline{G_U(g_{rn,q}\Gamma)}\right|
\ll_{U,\eta,\varepsilon}R^{-\varepsilon}+q^{-3/8+\varepsilon}R^{19/8}
\tag{3.2}
\]
on any fixed exponent subinterval of \((1/8,3/19)\). Here \(\varepsilon>0\) is sufficiently small in terms of that subinterval. In the Poisson step, a horizontal Fourier term of index \(k\) of the product at height \((qR)^{-1}\) acquires weight \(\sum_{\nu\in\mathbb Z}\widehat\eta_{p,r}((q\nu-k)/R)\). Smooth profiles therefore have the same sparse frequency ranges as in [SU, (7.11)–(7.14)], independently of the numerical endpoints of their support. Changing the support to a different fixed compact subset of \((0,\infty)\) changes only seminorms and constants. The continuous part uses four level-one stretches and contributes \(O_{U,\eta,\varepsilon}(q^{-1/2+\varepsilon}R^{3/2})\) at nonzero modes. Section 5.4 verifies this bound and the estimates for oldforms and exceptional parameters.

### 3.2. The smoothed interior and the two boundaries

Fix \(U\ge U_0\), \(0<\delta<b_0-a_0\), and a small fixed \(\eta>0\). Use a smooth real product weight \(w_\eta(t/q)\), bounded between zero and one, agreeing with \(\boldsymbol 1_{[c_1,c_2]}(t/q)\) except within distance \(\eta\) of the two endpoints. Restrict \(p_1\) to \(q^{a_0}\le p_1\le q^{b_0-\delta}\). On a block \(R\le p_1<2R\) of this range, put \(X_R=q/R\). The second prime is then in an interval of length \(O(X_R)\) at scale \(X_R\). It ranges over \(O(X_R/\log q)\) primes. Denote the smoothed block sum for \(G_U\) by \(S_R\).

Cauchy–Schwarz over the second primes and a nonnegative smooth majorant \(\eta_0(n/X_R)\) of their containing interval allow the square of the inner sum to be extended to all integers. The diagonal \(p=r\) costs \(O_U(X_R R/\log q)\). For \(p\ne r\), the pairing profile is
\[
\eta_{p,r}(x)=\eta_0(x)w_\eta(px/R)\overline{w_\eta(rx/R)} .
\tag{3.3}
\]
It has all the required derivative bounds for fixed \(\eta\). Equation (3.2) is \(O(q^{-c_\delta})\) uniformly on these dyadic blocks, by taking \(\varepsilon<19\delta/8\) with some slack. Thus
\[
|S_R|^2\ll_{U,\eta,\delta}\frac{X_R^2}{\log q}
   \left(\frac R{\log q}+\frac{R^2}{\log^2q}\,q^{-c_\delta}\right).
\tag{3.4}
\]
Since \(R\gg q^{a_0}\), this gives \(S_R=o(q/\log^2q)\) uniformly in the block and a total \(o(q/\log q)\) after summing over \(O(\log q)\) blocks. The same argument tolerates bounded coefficients separately on the two prime factors.

The semiprimes where the product cutoff differs from the indicator, and those with \(q^{b_0-\delta}<p_1\le q^{b_0}\), are in a fixed proportional interval. All have both prime factors at least \(q^{a_0}\) for large \(q\) and are therefore eligible for (2.10), with the containing interval enlarged by a fixed amount if needed. The size of the union of these two exceptional sets is
\[
O\!\left((\eta+\delta+o(1))\frac q{\log q}\right).
\tag{3.5}
\]
For the product boundary, the prime number theorem on \([(c_i-\eta)q/p_1,(c_i+\eta)q/p_1]\) gives \(O((\eta+o(1))q/(p_1\log q))\) uniformly in \(p_1\), for each fixed \(\eta\). The sum of reciprocals of \(p_1\) in the full exponent band is \(O(1)\). For the upper exponent strip, the bound \(O(q/(p_1\log q))\) for the number of second primes combines with
\(\sum_{q^{b_0-\delta}<p\le q^{b_0}}p^{-1}=\log(b_0/(b_0-\delta))+o(1)=O(\delta)+o(1)\).
The constants in (3.5) can be taken uniform as the two fixed widths decrease.

For the smoothed interior, replacing \(F\) by \(G_U\) costs, in normalized lattice units, \(O(q/(U\log q)+q^{1-\kappa/2}T^C+q/T)\). This uses (2.4), the same sieve calculation as in (2.10), and (2.3), so the term \(U|\mathcal A|\) is unnecessary for this replacement. The bad sets in (3.5) are bounded by (2.10). Take \(T=(\log q)^2\) and return to kernel units by multiplying by \(M\). Equations (3.4) and (3.5) therefore give
\[
\limsup_{q\to\infty}\frac{\log q}{q^{3/2}}
\left|\sum_{\substack{p_1p_2\in I_q\\q^{a_0}\le p_1\le q^{b_0}}}K(p_1p_2)\right|
\ll U(\eta+\delta)+U^{-1}.
\tag{3.6}
\]
For each fixed \(U\) let \(\eta,\delta\) tend to zero, then let \(U\) tend to infinity. All constants of the pairing estimate were used only before taking the first limit in \(q\). This proves cancellation on the full closed band with sharp product endpoints. Since \(b_0<1/2\), the second prime is always the larger one for sufficiently large \(q\), and there is no multiplicity loss or contribution from prime squares. Equation (1.3) and the same bounded multiplicity give the identical conclusion for any cutoff \(D\ll\sqrt q\,(\log q)^{-1-\epsilon_0}\) with fixed \(\epsilon_0>0\), including the fixed-power cutoff of Theorem 1.

### 3.3. Cardinality of the band

The prime number theorem, uniformly for \(q^{a_0}\le p\le q^{b_0}\), gives
\[
\pi(c_2q/p)-\pi(c_1q/p)
=\frac{(c_2-c_1)q}{p\log(q/p)}
+o\!\left(\frac{q}{p\log q}\right).
\tag{3.7}
\]
Including an exact lower endpoint can change this formula by at most one for each \(p\), which is negligible on summing. Partial summation of the prime harmonic measure on this fixed exponent interval gives
\[
\#\{p_1p_2\in I_q:\ q^{a_0}\le p_1\le q^{b_0}\}
\sim (c_2-c_1)\frac q{\log q}\int_{a_0}^{b_0}
                                      \frac{d\gamma}{\gamma(1-\gamma)}
=(c_2-c_1)\frac q{\log q}
     \log\frac{b_0(1-a_0)}{a_0(1-b_0)} .
\tag{3.8}
\]

## 4. Kuznetsov contributions and Type I on sharp intervals

Throughout this section let \(q\) be prime, \(M=\sqrt q\), \(AB\asymp q\), and \(B=q^\gamma\). The coefficients \(\alpha_a,\beta_b\) are supported on fixed positive proportional intervals of scales \(A,B\). We first take \(0<\gamma<1/2\) and normalize both coefficient bounds to one. We write \((u,v)\) for the positive greatest common divisor, regardless of the signs of the arguments. The equality and zero-frequency terms below refer to separate frequencies of the two Poisson transformations. We use the completion and spectral normalization of [P17, §4].

### 4.1. Completion and the two initial zero terms

Take a fixed nonnegative smooth compactly supported \(\chi\) on the positive half-line with \(\chi(a/A)\ge1\) on the \(a\)-support. By Cauchy–Schwarz,
\[
 |S_{\rm II}|^2\ll A\mathcal E,\qquad
 \mathcal E=\sum_a\chi(a/A)\left|\sum_b\beta_b K(ab)\right|^2.
 \tag{4.1}
\]
Put \(H=BM\) and write \(N_i=b_im_i\asymp H\) in the square expansion. If \(s=N_1y_1-N_2y_2\), Poisson summation in \(a\) yields \(A\sum_k\widehat\chi(A(k-s/q))\). Set \(g=(N_1,N_2)\), \(U=N_1/g\), \(V=N_2/g\). A term can occur only when \(g\mid s\), in which case set \(j=s/g\). Poisson summation over \(y_1\equiv j\overline U\pmod V\), with \(y_2=(Uy_1-j)/V\), gives
\[
 \frac{M}{V}\sum_{\nu\in\mathbb Z}e_V(\nu j\overline U)
 \int W_2(u)\overline{W_2((U/V)u-j/(VM))}e(-\nu Mu/V)\,du.
 \tag{4.2}
\]
Here \(e_c(x)=e(x/c)\), and a phase modulo one is \(1\). The integral and each fixed number of ratio derivatives are \(O_n((1+|\nu|M/V)^{-n})\), by integration by parts in \(u\). For any fixed small \(\zeta>0\), on \(s\nu\ne0\) the two Poisson sums may be restricted to
\[
 |k|\ll B,\qquad |s-kq|\ll Bq^\zeta,\qquad
 0<|\nu|\ll Bq^\zeta/g.
 \tag{4.3}
\]
Use smooth cutoffs in the scaled variables, equal to one on the retained core and supported in a fixed enlargement of (4.3). The scaled arguments of the discarded terms are \(\gg q^\zeta\). Their inverse-square sums are uniformly bounded for the \(a\)-Poisson variable and \(O(1+V/M)\) for the \(y_1\)-Poisson variable. Additional Schwartz decay beats the polynomial number and size of all other factors. In particular \(g\ll Bq^\zeta\), and there are \(O(B^2q^\zeta/g)\) retained pairs \((k,s)\) at each \(g\) by fixing \(k\) and counting multiples of \(g\) in the indicated interval. All fixed powers of \(q^\zeta\) below can be absorbed into \(q^\varepsilon\) by taking \(\zeta\) sufficiently small.

The full \(s=0\) term costs \(O_\varepsilon(q^{2+\varepsilon})\). There are \(O(Bq)\) choices of \((b_1,m_1,y_1)\), divisor-many second triples with the same positive product, and the \(a\)-sum costs \(O(A)\). The overlap \(s=\nu=0\) in (4.2) is \(O_\varepsilon(Aq^\varepsilon\sum_{g\ll H}(H/g)^2g/B)=O_\varepsilon(q^{2+\varepsilon})\). Indeed the choices of \(U,V\) are \(O((H/g)^2)\), the factorizations of \(N_i\) are divisor-bounded, and \(M/V\asymp g/B\).

For the full \(\nu=0\) term restore the original \(a\)-sum. Viewing the integral in (4.2) at \(\nu=0\) as \(I(j)\), its Fourier transform is \(VM\widehat W_2(UMt)\widehat{\overline W_2}(-VMt)\). Poisson summation in \(j\) therefore bounds the kernel for each \(a,g,U,V\) by
\[
 \left|\frac MV\sum_j I(j)e_q(agj)\right|
 \ll_n q\sum_{k\in\mathbb Z}(1+(B/g)|ag-kq|)^{-n}.
 \tag{4.4}
\]
On a dyadic interval \(g\asymp G_0\) restrict to \(0<|ag-kq|\ll q^\zeta G_0/B\), with negligible tail by Schwartz decay and the spacing \(Bq/g\gg\sqrt q\) of the scaled arguments. The positive integers \(a,g\) are less than \(q\) for fixed \(0<\gamma<1/2\) and large \(q\), so primality excludes \(ag-kq=0\). A nonempty interval here requires \(G_0\gg Bq^{-\zeta}\). There are \(O(1+G_0/B)\) choices for \(k\) and \(O(q^\zeta G_0/B)\) choices of the nonzero signed remainder, with product \(O(q^{2\zeta}(G_0/B)^2)\). Each positive integer \(ag\) has divisor-many factorizations. Each such \(a,g\) allows \(O_\varepsilon(q^\varepsilon(H/G_0)^2)\) choices of \(U,V\) and their corresponding factorizations. After the factor \(q\) in (4.4), this gives \(O_\varepsilon(q^{2+\varepsilon})\) over the dyadic intervals. Inclusion–exclusion gives \(\mathcal E=\mathcal E_{s=0}+\mathcal E_{\nu=0}-\mathcal E_{s=\nu=0}+\mathcal E_{s\nu\ne0}\) before truncation, with the overlap already bounded.

On the remaining terms define
\[
 g_i=(g,b_i),\quad r=b_1/g_1,\quad v=b_2/g_2,\quad
 m_i=(g/g_i)x_i,\quad U=rx_1,\quad V=vx_2,\quad
 X_1=Mg_1/g,\quad V_0=BM/g.
\]
Then \(V\asymp V_0\asymp rX_1\), and \((r,V)=1\) on the coprimality support of \(U,V\). Completing \(x_1\) modulo \(V\) transforms its weighted sum into \(V^{-1}\sum_\ell\widehat w(\ell/V)S(\ell,j\nu\overline r;V)\), where
\[
 w(x)=W_1(x/X_1)\int W_2(u)\overline{W_2((rx/V)u-j/(VM))}
               e(-\nu Mu/V)\,du.
\]
Here \(S(a,b;c)=\sum_{x\bmod c}^{*}e_c(ax+b\bar x)\). Before inserting the smooth cutoffs, the complete summand for fixed \(g,s,k,\nu,b_1,b_2,V\) is
\[
\frac{AM}{V^2}\,\beta_{b_1}\overline{\beta_{b_2}}\,
\widehat\chi\bigl(A(k-s/q)\bigr)\,
\overline{W_1\bigl(gV/(b_2M)\bigr)}
\sum_{\ell\in\mathbb Z}\widehat w(\ell/V)S(\ell,j\nu\overline r;V).
\]
Here \(m_2=gV/b_2\), and \(\widehat\chi(A(k-s/q))\) is fixed in the completion and the subsequent dyadic separation. Smoothness at scale \(X_1\) permits a smooth cutoff to \(|\ell|\ll rq^\zeta\), with a negligible tail even using \(|S|\le V\). In particular \(|\widehat w(0)|\ll X_1\).

### 4.2. Zero completed frequency

When \(\ell=0\), the Kloosterman sum is \(c_V(n)\), where \(n=j\nu\ne0\). Keeping the original restriction \(v\mid V\), the Ramanujan-sum bound gives
\[
 \sum_{\substack{V\asymp V_0\\v\mid V}}|c_V(n)|
 \le \sum_{d\mid |n|}d\,\#\{V\asymp V_0:[v,d]\mid V\}
 \ll_\varepsilon q^\varepsilon\frac{V_0}{v}(v,n).
 \tag{4.5}
\]
The bound follows by counting multiples of \([v,d]\) up to a constant times \(V_0\), then using \(d/[v,d]=(d,v)/v\). The outside factor is \(O(AMX_1/V_0^2)\). Thus each fixed \(g,s,k,\nu,b_1,b_2\) contributes \(O_\varepsilon(q^\varepsilon AM(v,n)/(rv))\).

For fixed \(g,s,k,\nu\) group by \(g_1,g_2\mid g\), and enlarge to all \(r\asymp B/g_1\), \(v\asymp B/g_2\). The \(r^{-1}\)-sum is bounded. The other sum satisfies
\[
 \sum_{v\asymp X}\frac{(v,n)}v
 =\sum_{d\mid |n|}\frac{\varphi(d)}d
            \sum_{m\asymp X/d}\frac1m\ll \tau(|n|),
\]
with empty ranges contributing zero even for small \(X/d\). There are divisor-many choices of \(g_1,g_2\). Summing (4.3) gives
\[
 \mathcal E_{\ell=0}\ll_\varepsilon q^\varepsilon AMB^3\sum_{g\ge1}g^{-2}
 \ll_\varepsilon q^{3/2+\varepsilon}B^2.
 \tag{4.6}
\]

### 4.3. Continuous spectrum at the fixed level

For \(\ell\ne0\), fix \(g,s,k,b_1,b_2\) and set \(L=rv\), so \((r,v)=1\). Choose \(r d_0-v b_0=1\). At the cusp \(1/v\) take the width-one scaling \(r^{-1/2}\bigl(\begin{smallmatrix}r&b_0\\rv&rd_0\end{smallmatrix}\bigr)\). The moduli for the cusp pair \(\infty,1/v\) are \(V\sqrt r\) with \(v\mid V\) and \((V,r)=1\). The determinant condition on a double-coset representative is \(rA_0D_0-B_0V=1\), so the second phase uses \(D_0\equiv\bar r\overline{A_0}\pmod V\). Hence \(S_{\infty,1/v}(\ell,j\nu;V\sqrt r)=S(\ell,j\nu\bar r;V)\). This also covers equivalent cusps and either \(r=1\) or \(v=1\). See [KY, §2.3, (2.21)].

On a sign-fixed dyadic pair \(|\ell|\asymp D,|\nu|\asymp N\), let \(C_{\rm mod}=V_0\sqrt r\) and \(Y=\sqrt{DN|j|}/C_{\rm mod}\). We have \(D\ll rq^\zeta\), \(N\ll (B/g)q^\zeta\), \(q^{-O(1)}\ll Y\ll q^{O(\zeta)}\). Converting the coefficient in the completion to the Kuznetsov modulus weight \(1/(V\sqrt r)\) leaves an outside factor \(O(AMX_1\sqrt r/V_0)=O(AM/\sqrt r)\). The remaining weight, including \(\overline{W_1(gV/(b_2M))}\), is smooth in the rescaled variables \(u_1=|\ell|/D\), \(u_2=|\nu|/N\), \(z=V/V_0\) and bounded with its fixed-order derivatives by \(q^{O(\zeta)}\). Use the smooth \(\ell,\nu\) cutoffs described above and a smooth signed dyadic partition before Fourier separation. Substitute \(y=4\pi\sqrt{|\ell\nu j|}/(V\sqrt r)\), so \(z=4\pi\sqrt{u_1u_2}/(y/Y)\), and Fourier invert in \(u_1,u_2\) at fixed \(y\). Each resulting test \(\Phi\) has support \(y\asymp Y\), with scaled derivatives bounded by \(q^{O(\zeta)}\) times arbitrary inverse powers of the two Fourier variables. Consequently the spectral estimates may be made for separated sequences of modulus at most \(1\), and then integrated. The real Bessel transforms at bounded spectral parameter cost \(O(q^{O(\zeta)}(1+|\log Y|))\). For large real parameters, decay of order \((1+|t|)^{-5/2}\) with a factor \(O(q^{O(\zeta)}(1+Y))\) suffices. The analogous decay holds for the holomorphic weights. For an exceptional Maass parameter \(t=i\sigma\) the bounded-parameter estimate carries the extra factor \(\max(1,Y^{-2\sigma})\). We use the geometric-to-spectral formula with Maaß and Eisenstein terms for both signs and a holomorphic term for equal signs. In this form the completed geometric sum has no separate diagonal term. The bounds are the standard Bessel-transform estimates with scaled seminorms [DI; Pas, Lemma D; P17, §4.3].

Use the harmonic Fourier coefficients \(\rho\) at \(\infty\) and \(1/v\), with the same Whittaker and harmonic normalization as in the Kuznetsov formula. In Young's convention the nebentypus is \(\chi_1\overline{\chi_2}\). For trivial nebentypus the primitive pair is thus \((\chi,\chi)\) of conductor \(w\) with \(w^2\mid L\). Put \(L_w=L/w^2\), write \(d\mid L_w\), and set \(G=(wd,L/(wd))=w(d,L_w/d)\).

At \(s_0=1/2+it\), undoing the completion in [Yo, §4.1, Proposition 4.1] contributes the conductor and Gauss factor \(w^{-1/2}|\tau(\chi)|=1\). The Dirichlet factor there is \(L(2s_0,\chi^2)^{-1}\). The ratio \(L(2s_0,\chi^2)/L(2s_0,\chi^2\chi_{0,L})\) in [Yo, (7.5)] leaves \(L(1+2it,\chi^2\chi_{0,L})^{-1}\), where \(\chi_{0,L}\) is the principal character modulo \(L\). The character \(\chi^2\) can be nonprincipal. The classical zero-free region and Siegel bound for the inducing primitive character, with the omitted Euler factors bounded by \(O_\varepsilon(L^\varepsilon)\), give
\[
|L(1+2it,\chi^2\chi_{0,L})|^{-1}
\ll_\varepsilon (L(2+|t|))^\varepsilon.
\]
The \(\varepsilon\)-constant is allowed to be ineffective. In the principal case the reciprocal at a pole is interpreted by its zero.

For \(t\ne0\), use the orthogonal basis of [Yo, Theorem 8.1]. The squared norm of the member indexed by \((\chi,d)\) in the continuous spectral inner product is \(4\pi\varphi(G)\). In [Yo, (7.5)] a term with \(a'\mid d\), \(b'\mid L_w/d\) has stretch \(B'=b'd/a'\) and arithmetic prefactor of size \((G/L)^{1/2}/\sqrt{a'b'}\) before the Dirichlet factor just accounted for. The harmonic coefficient at \(\infty\) for this term, after normalization by the basis norm, is bounded by
\[
(L|n|(2+|t|))^\varepsilon
\frac{\sqrt{B'}}{\sqrt L\sqrt{a'b'}}\,
\mathbf 1_{B'\mid n}.
\]
Here we absorb \(G/\varphi(G)\) and the divisor bound for the primitive Fourier coefficient. The factor \(\sqrt{B'/(a'b')}=\sqrt d/a'\) is at most \((d,n)^{1/2}\) when \(B'\mid n\), since \(d/a'\mid n\). There are divisor-many stretches and \(d\), and at most \(w\) primitive characters of conductor \(w\). At \(1/v\), the unitary Atkin–Lehner operator \(W_r\) for the exact divisor \(r\) of \(L\) preserves the conductor subspaces by [Yo, Proposition 9.1]. This gives the same harmonic square sum at both cusps, for every \(n\ne0\),
\[
 \sum_{\substack{\operatorname{cond}\chi=w\\ d\mid L_w}}
    |\rho_{\chi,d,\mathfrak a}(n,t)|^2
 \ll_\varepsilon (L|n|(2+|t|))^\varepsilon\frac{w\,(n,L_w)}{L},
 \qquad \mathfrak a\in\{\infty,1/v\}.
 \tag{4.7}
\]
The continuous integral is unchanged by the value at \(t=0\). This conductor-wise form corrects and refines the pointwise formulation in [P17, (4.15)] at levels with square factors. Its aggregation below implies the continuous-spectrum bound in [P17] and the sharper \(B^{5/2}\) bound in this paper.

Apply Cauchy–Schwarz to the two separated linear forms inside each conductor \(w\). At fixed \(t\) their harmonic square sums are bounded by \(q^\varepsilon(2+|t|)^\varepsilon wD^2/L\) and \(q^\varepsilon(2+|t|)^\varepsilon wN^2(j,L_w)/L\), with the exponents \(\varepsilon\) adjusted. For the first, sum \((\ell,L_w)\) over \(\ell\) by counting multiples. For the second, use \((j\nu,L_w)=(j,L_w)(\nu,L_w/(j,L_w))\) and count multiples over the \(\nu\)-dyad. After taking square roots, summing over the conductors, and integrating the real Bessel transform and the separated Fourier weights, the continuous part of the block is bounded by
\[
 q^{O(\zeta)+\varepsilon}\frac{DN}{L}
    \sum_{w^2\mid L} w\,(j,L_w)^{1/2}.
 \tag{4.8}
\]
The outside factor is \(O(AM/\sqrt r)\), and \(DN/L\ll q^{O(\zeta)}g_2/g\).

Fix \(g,s,k,g_1,g_2\) and \(j=s/g\ne0\). In the sum over coprime \(r\asymp B/g_1\), \(v\asymp B/g_2\), each \(w^2\mid rv\) splits uniquely as \(w=w_1w_2\) with \(w_1^2\mid r,\ w_2^2\mid v\). Write \(r'=r/w_1^2\), \(v'=v/w_2^2\), so \(L_w=r'v'\). Majorize \((j,r'v')^{1/2}\) by the sum of \(\sqrt e\) over \(e\mid(j,r'v')\), and allocate \(e=e_1e_2\) with \(e_1\mid r'\), \(e_2\mid v'\). For each allocation there are
\[
 O\!\left(\frac{B^2}{g_1g_2 w_1^2w_2^2 e}\right)
\]
pairs, by counting positive multiples up to the upper endpoints. Multiplying by \(w_1w_2\sqrt e\) leaves truncated harmonic sums in \(w_1,w_2\), each \(O(\log(2B))\), and \(\sum_{e\mid |j|}\tau(e)/\sqrt e\ll_\varepsilon q^\varepsilon\). Hence
\[
 \sum_{\substack{r\asymp B/g_1,\ v\asymp B/g_2\\(r,v)=1}}
       \ \sum_{w^2\mid rv} w\,(j,rv/w^2)^{1/2}
 \ll_\varepsilon q^\varepsilon\frac{B^2}{g_1g_2}.
 \tag{4.9}
\]
Including \(r^{-1/2}(g_2/g)\) gives \(O_\varepsilon(q^\varepsilon B^{3/2}/(g\sqrt{g_1}))\). Sum over \(g_i\mid g\), over the \(O(B^2q^\zeta/g)\) shifts from (4.3), and then over \(g\) using \(\sum_g g^{-2}<\infty\). Summing the signed dyads costs only logarithms. With \(\zeta\) chosen sufficiently small in terms of \(\varepsilon\), this proves
\[
 |\mathcal E_{\rm cont}|\ll_\varepsilon q^\varepsilon AMB^{7/2}
 \ll_\varepsilon q^{3/2+\varepsilon}B^{5/2}.
 \tag{4.10}
\]

### 4.4. The range of the individual bounds

The equality and first zero-frequency estimates contribute \(O_\varepsilon(q^{3/2+\varepsilon}B^{-1/2})\) to (4.1) after taking square roots. Equations (4.6) and (4.10) contribute \(O_\varepsilon(q^{5/4+\varepsilon}B^{1/2})\) and \(O_\varepsilon(q^{5/4+\varepsilon}B^{3/4})\), respectively. The strict thresholds for these two terms are \(\gamma<1/2\) and \(\gamma<1/3\).

For reference, the cuspidal argument of [P17, (4.12)–(4.18)] remains applicable. In the shifted harmonic square sum the standard bound is
\[
 (L|j|N(1+T))^\varepsilon |j|^{2\theta}(j,L)N
                ((1+T)^2+N/L),\qquad \theta=7/64.
\]
To obtain it from the ordinary sieve [DI], normalize a stretch \(d\mid L/L_0\) of a level-\(L_0\) primitive form using the oldform coefficients of [BM]. Its squared Fourier factor is \(O_\varepsilon(q^\varepsilon dL_0/L)\). With \(a=(d,|j|)\), \(d'=d/a\), \(j'=|j|/a\), the stretch condition is \(d'\mid\nu\). The Hecke multiplication identity inverted over divisors \(e\mid(j',\nu/d')\), \((e,L_0)=1\), gives a sieve of length \(N/(d'e)\). Its prefactor is bounded by \(|j|^{2\theta}aN\), since \(L_0/L\le1\), with the density term \(N/L\) retaining the norm ratio. Use \(a\le(j,L)\) and sum the divisor choices. The cusp \(1/v\) follows by unitary Atkin–Lehner conjugation. Combining with the ordinary \(\ell\)-sieve and the Bessel bounds gives a block bound of
\[
 q^{O(\zeta)+\varepsilon}(DN)^{1/2-\theta}C_{\rm mod}^{2\theta}(j,L)^{1/2}.
\]
In this step \(|j|^\theta Y^{-2\theta}=C_{\rm mod}^{2\theta}(DN)^{-\theta}\) takes care of the possible exceptional parameters. Maximizing in \(DN\ll rBq^{O(\zeta)}/g\), multiplying by \(AM/\sqrt r\), and using \(\sum_{b_1,b_2\asymp B}(j,rv)^{1/2}\ll_\varepsilon B^2q^\varepsilon\) gives \(\mathcal E_{\rm cusp}\ll_\varepsilon q^{3/2+\theta+\varepsilon}B^{7/2+\theta}\). For this last divisor bound use \(rv\mid b_1b_2\) and allocate each divisor of \((j,b_1b_2)\) between \(b_1,b_2\) as in the \(w=1\) summand of (4.9). The cuspidal contribution to the original bilinear sum is \(q^{5/4+\theta/2+\varepsilon}B^{5/4+\theta/2}\). Thus the threshold for this unconditional cuspidal bound, and therefore for the combined estimate just proved, is \(\gamma<25/167\).

The remaining spectral estimate can also be stated as a weighted joint sieve budget. Let \(\mathscr C_{g,s,k;r,v}(D,N)\) denote the cuspidal term of a sign-fixed, separated Kuznetsov block in §4.3 before the outside factor \(AM/\sqrt r\), after integration of the separated test parameters. This includes its Bessel transform and the shifted \(\nu\)-frequency \(j\nu\). A sufficient joint hypothesis with loss \(\lambda\ge0\) defined by the power \(q^{\lambda/2}\) in the square is that for every admissible fixed \(g,s,k,g_1,g_2\),
\[
\sum_{\substack{r\asymp B/g_1,\ v\asymp B/g_2\\(r,v)=1}}
 r^{-1/2}\sum_{D,N,\,\mathrm{signs}}
   \left|\mathscr C_{g,s,k;r,v}(D,N)\right|
\ll_\varepsilon q^{\lambda/2+\varepsilon}
                 \frac{B^{3/2}}{g\sqrt{g_1}}.
\tag{4.11}
\]
For example, the upper bound \(q^{\lambda/2+\varepsilon}DN(j,L)^{1/2}/L\) for each block would imply (4.11) by the \(w=1\) summand of (4.9), with the dyadic logarithms absorbed. The joint hypothesis allows the gains to occur after averaging over \(r,v\). It uses no asserted strengthening of the individual cuspidal large sieve. Summing over the \(g_i\) and \(O(B^2 q^\zeta/g)\) shifts and then \(g\) gives
\[
|\mathcal E_{\rm cusp}|\ll_\varepsilon q^{3/2+\lambda/2+\varepsilon}B^{5/2},\qquad
(A|\mathcal E_{\rm cusp}|)^{1/2}\ll_\varepsilon
q^{5/4+\lambda/4+\varepsilon}B^{3/4}.
\tag{4.12}
\]
The last exponent is below \(3/2\) exactly when \(3\gamma+\lambda<1\). For \(0<\gamma<1/3\) this is the only remaining spectral budget in the calculation. The unconditional full Type II bound uses the cuspidal threshold \(25/167\).

### 4.5. The long factor on a variable sharp interval

For either \(L_*=K\) or \(L_*=J_D\), use the following \(q\)-periodic additive expansion, valid for every real \(t\), with frequency indices taken before reduction modulo \(q\)
\[
 L_*(t)=\sum_{q\le n\le4q} f_{L_*}(n)e_q(tn),
 \qquad |f_{L_*}(n)|\ll_\varepsilon q^\varepsilon.
 \tag{4.13}
\]
For \(K\) the coefficient is a weighted divisor sum. For \(K-J_D\), write the major-arc kernel as the sum over reduced \(j\bmod d\) of the \(q\)-periodized \(F_{\rm maj}(t-qj/d)\), with multiplier \(q\omega(d/D)/d\). The \(n/q\) Fourier coefficient before the multiplier is \(q^{-1}\rho_0(n/q)e(-nj/d)\), where \(\rho_0(x)=\int W_1(u)W_2(x/u)\,du/u\) is supported on \([1,4]\). Integration over a period proves this coefficient identity. Summing the reduced classes gives the Ramanujan coefficient and
\[
 \sum_{d\ll D}\frac{|c_d(n)|}{d}
 \ll\sum_{u\mid n}\sum_{v\ll D/u}v^{-1}
 \ll\tau(n)\log(2D).
\]
In particular the unreduced coefficients obey
\[
f_{J_D}(n)=f_K(n)-\rho_0(n/q)
       \sum_{d\ge1}\frac{\omega(d/D)}d c_d(n),
\qquad f_K(n)=\sum_{my=n}W_1(m/M)W_2(y/M).
\]
The Fourier expansion of the periodized correction holds for every real \(t\); its coefficients vanish outside \([q,4q]\). This proves (4.13) in both cases [P16; P17, (3.9)–(3.10)].

For each \(a\) let \(I_a\) be any single integer interval with \(O(B)\) elements. For the centered residue \(r\equiv an\pmod q\), a geometric progression gives
\[
 \left|\sum_{b\in I_a}e_q(abn)\right|
 \ll\min(B,q/|r|)\quad(r\ne0),\qquad
 \left|\sum_{b\in I_a}1\right|\ll B.
\]
The bound is uniform in both interval endpoints. There are \(O(A)\) positive integers \(an=O(Aq)\) in any residue class when the \(a\)-support is nonempty, since then \(A\gg1\). Each integer has \(O_\varepsilon(q^\varepsilon)\) factorizations on the support. Summing (4.13) against the geometric bounds over all centered residues costs \(O_\varepsilon(\|\alpha\|_\infty Aq^\varepsilon(B+q\log q))\), since the zero residue costs \(O(B)\) and \(\sum_{r\ne0}q/|r|\ll q\log q\). This includes the zero residue and permits an intersection with any common proportional \(b\)-interval or a sharp product window. Since \(A\asymp q/B\), for \(\gamma>1/2\) the estimate has a power saving over \(q^{3/2}\).

## 5. The incomplete Eisenstein pairing

Write \(G=\mathrm{SL}_2(\mathbb R)\), \(\Gamma=\mathrm{SL}_2(\mathbb Z)\), and use probability Haar measure except where a spectral Fourier normalization is explicitly stated. On the left quotient set \(a(y)=\operatorname{diag}(\sqrt y,1/\sqrt y)\). The symbol \(R_b\) in a right translation denotes right multiplication by the matrix \(b\).

### 5.1. Ray decomposition and admissible seminorms

Put \(\beta_D=D/M\). On a vector \((u,w)\) with \(u>0\), define
\[
\Phi(u,w)=\sum_{j\ge1}W_2(ju)\widehat W_1(-jw),\qquad
\Psi_D(u,w)=\Phi(u,w)-\frac{\omega(u/\beta_D)}u F_{\rm maj}(w/u),
\quad
F_D(\Lambda)=\sum_{\substack{v=(u,w)\in\Lambda_{\rm prim}\\u>0}}\Psi_D(v).
\tag{5.1}
\]
Here primitive means primitive in an integral basis of the lattice, with each orientation treated separately. For \(z=w/u\) put \(P_z(x)=W_2(x)\widehat W_1(-zx)\). Poisson summation gives
\[
\Phi(u,uz)=u^{-1}\sum_{n\in\mathbb Z}\widehat P_z(n/u),
\qquad \widehat P_z(0)=F_{\rm maj}(z).
\tag{5.2}
\]
For the following support, norm, and derivative estimates assume \(0<\beta_D\le1\). This range contains both the cutoff in Theorem 4 and the fixed-power cutoff. The derivatives in \(z\) and in the Fourier argument retain arbitrary decay in \(z\) and in that argument. For \(u\le\beta_D\) the zero term has been removed. For \(\beta_D\le u\le2\) the size bound is \(O_N(u^{-1}(1+|z|)^{-N})\), and the seed vanishes for \(u>2\). The Lie derivative associated to \(\left(\begin{smallmatrix}b&c\\d&-b\end{smallmatrix}\right)\) in \((u,z)\) is \(u(b+cz)\partial_u+(d-2bz-cz^2)\partial_z\). Thus derivatives of the cutoff cost at most fixed powers of \(\beta_D^{-1}\), and the rapid ray estimate is preserved below the transition. In this range the seed extended by zero to \(u\le0\) is smooth. Each fixed-order differentiated seed has arbitrary norm decay away from bounded vectors, and at the shortest vector its bound is \(O_s(\beta_D^{-C_s})\).

If \(\lambda=\lambda(\Lambda)\) is the shortest vector length, the nonparallel primitive vectors have length at least \(1/\lambda\). The elementary disk count in §2.1 and rapid decay give
\[
|F_D(\Lambda)|\ll 1+\min(\beta_D^{-1},\lambda^{-1}),\qquad
\|F_D\|_2^2\ll \log(2/\beta_D).
\tag{5.3}
\]
For each fixed \(0<\beta_D\le1\) the function decays in the cusp, also after differentiation, by (5.2) on the shortest ray and the disk count on the other rays. When \(D=M/(\log q)^{A_*}\), every fixed-order sup norm and probability Sobolev norm is bounded by a power of \(\log q\).

Every vector of positive first coordinate at \(g_{t,q}\mathbb Z^2\) is a positive integral multiple of one primitive ray. Such a primitive ray has coordinates \((d/M,(td+qk)/M)\), with \(d>0\) and \((d,k)=1\). The second term of (5.1) identifies \(j=-k\) and gives exactly the corresponding term of \(K_{\rm maj,D}(t)/M\). The first term gives \(K(t)/M\) by the one-dimensional Poisson identity of §2.1. This proves
\[
F_D(g_{t,q}\Gamma)=J_D(t)/M .
\tag{5.4}
\]
The derivation is valid for every real \(t\) and the full range \(1\le D<4q/5\) of (1.2), independently of the restriction used for (5.3). In general (1.3) gives a total stripping cost of \(O(qD)\) on \(I_q\); in particular, for the Theorem 4 truncation \(D=M/(\log q)^{A_*}\), the cost of \(J_D\to K\) on the semiprime set is \(O(q^{3/2}/(\log q)^{A_*})\).

The stabilizer in \(\Gamma\) of the oriented vector \(e_1\) is the integral upper unipotent subgroup. Unfolding the primitive sum therefore gives a constant multiple of \(\int_{\mathbb R^2}\Psi_D\) for its Haar mean, and gives the unipotent constant term of the second factor in a pairing. The integral of the first term of the seed vanishes by \(W_1(0)=0\) after integrating \(w\). The absolute integrals of these ray summands form a convergent \(O(\sum_j j^{-2})\). In the correction use \(w=uz\) and \(\int F_{\rm maj}(z)\,dz=0\), since its Fourier density \(\rho_0(v)=\int W_1(x)W_2(v/x)\,dx/x\) vanishes at zero. The constant term of a cusp form is zero. For \(0<\beta_D\le1\), the absolute primitive sum satisfies (5.3), so these unfoldings are justified. For a general \(1\le D<4q/5\), the seed vanishes for \(u>\max(2,5\beta_D/4)\) and satisfies a \(\beta_D\)-dependent absolute convergence bound giving the same unfolding. Thus \(F_D\) is mean zero and pure continuous. This argument uses all even angular types of the group quotient [P16, §6.5].

### 5.2. The four Hecke traces and the projection norm

Transfer \(F_D\) to the left quotient using (3.1), calling the resulting function \(f\). For distinct \(p,r\asymp R\), put \(L=pr\), \(f_b=f\circ R_{a(R/b)}\) for \(b=p,r\), and
\[
H(g)=f_p(a(p)g)\overline{f_r(a(r)g)},\qquad
I_d u(g)=u(a(d)g)\quad(d\mid L).
\tag{5.5}
\]
Each \(I_d\) is an isometric pullback in probability Haar. Use \(T_m\) for the probability-normalized cyclic Hecke average, of degree \(\prod_{\ell\mid m}(\ell+1)\) for squarefree \(m\). For \(d\mid L\),
\(a(d)\Gamma_0(L)a(d)^{-1}=\Gamma_0(L/d)\cap\Gamma^0(d)\).
Consequently the four adjoints, computed by averaging over the corresponding fibers, give
\[
\begin{array}{c|c}
d&I_d^*H\\ \hline
1 &(T_p f_p)\overline{T_r f_r}\\
p & f_p\,\overline{T_L f_r}\\
r &(T_L f_p)\overline{f_r}\\
L &(T_r f_p)\overline{T_p f_r}.
\end{array}
\tag{5.6}
\]
For \(d=1,L\) the two prime fibers are independent by reduction modulo \(p,r\). For \(d=p,r\) the relative matrix is a scalar normalization of a primitive integral diagonal matrix of determinant \(L\). The same double-coset argument gives \(I_d^*I_e=T_{de/(d,e)^2}\). For \(d\ne e\) this has norm \(O(R^{-1/2+\theta})\) on the mean-zero space, by the Kim–Sarnak and Eisenstein Hecke bounds. Hence the Gram matrix of the four embeddings is boundedly invertible on the direct sum of the level-one continuous spaces, since the diagonal blocks are identities. At squarefree \(L\) and trivial character there is only the level-one inducing datum, since a primitive inducing conductor \(w\) must satisfy \(w^2\mid L\). The continuous spectrum is the span of the four embeddings [Yo, Theorem 8.1]. This statement includes even angular types by the group representation decomposition.

For the middle rows of (5.6) the \(L^2\) bound is \(O(R^{-1}(\log q)^C)\). The outer rows require a separate estimate. On level one the continuous Hecke multiplier at \(p\) is \(\sqrt p(p^{it}+p^{-it})/(p+1)\). The pointwise Eisenstein Sobolev estimate in a fundamental cusp, together with the multiplier and the seminorms of \(f_b\), gives
\[
|T_p f_b(g)|\ll (\log q)^C\min\{1,p^{-1/2}(1+\sqrt{Y(g)})\},
\tag{5.7}
\]
where \(Y(g)\) is the height of a fundamental representative, bounded below by an absolute constant. For the second bound, use the continuous spectral expansion, Cauchy–Schwarz with a sufficiently high Sobolev norm, and the \(O((1+\sqrt Y))\) growth of the Eisenstein series with polynomial spectral and angular constants [SU, (3.47)]. For the first bound, the Hecke operator is a positive averaging operator. The same argument applies to every fixed right derivative of \(f_b\), since these derivatives preserve continuous spectral support and commute with \(T_p\).

On the cusp the measure in \(Y\) is a constant times \(dY/Y^2\). The fourth power of the right side of (5.7) has integral \(O(p^{-1}(\log q)^C)\), by splitting at \(Y=p\). Thus Cauchy–Schwarz of the two fourth powers bounds the outer rows in \(L^2\) by \(O(R^{-1/2}(\log q)^C)\). Apply the Gram inverse and Leibniz to the four rows to obtain
\[
\|P_{\rm cont}H\|_{W^s(\mathrm{prob})}\ll R^{-1/2}(\log q)^{C_s}.
\tag{5.8}
\]

The size of (5.8) can be tested explicitly. Let \(f_0\) be the transformed raw Siegel function, the limit of \(f\) uniformly on every compact set as \(\beta_D\to0\). Indeed, on a compact set the correction rays have \(0<u\le5\beta_D/4\) and \(|w|\gg1\), so their contribution is \(O_N(\beta_D^{N-1})\) by Schwartz decay and the disk count. If both weights are nonzero, \(\rho_0\) is nonzero, since after taking logarithms it is the additive convolution of two nonzero compactly supported functions, whose Fourier transforms are nonzero entire functions. Thus \(F_{\rm maj}(z)\ne0\) for some real \(z\). Choose a fixed angle so that the short lattice vector on the corresponding horizontal horocycle points along \((1,z)\). At height \(Y\to\infty\), the raw function is its shortest ray contribution \(u^{-1}F_{\rm maj}(z)+o(1)\), uniformly in the horizontal coordinate. The other rays have norm \(\gg\sqrt Y\). It follows that the horizontal constant term \(A_{f_0}(Y,k)=\int_0^1 f_0(h(x)a(Y)k)\,dx\) is nonzero on some fixed open rectangle in \((Y,k)\).

Choose \(p/R,r/R\to1\) with \(p\ne r\), possible by the prime number theorem. At height \(Y=Rz'\) for \(z'\) in a fixed compact interval and \(k\in K/\{\pm I\}\), where \(K=\mathrm{SO}(2)\), the full Hecke term is
\[
(T_p f_p)(h(x)a(Y)k)
=\frac{f(h(px)a(pY)k\,a(R/p))
 +\sum_{b=0}^{p-1} f(h((x+b)/p)a(Y/p)k\,a(R/p))}{p+1}.
\]
The single term at height \(pY\) is negligible by the sup bound. The average over \(b\) converges uniformly to \(A_{f_0}(z',k)\), by the uniform compact convergence and the Riemann sum of the fixed smooth function \(f_0\). The corresponding \(r\)-average has the same limit. The first row of (5.6) therefore tends to \(|A_{f_0}(z',k)|^2\) on this moving cusp rectangle. Take a nonnegative smooth cusp bump \(\mathcal B(Y/R,k)\), supported in that rectangle in the rescaled coordinates, independent of \(x\), with angular variable in \(K/\{\pm I\}\). It is the incomplete Eisenstein lift of this cusp seed, since its translates do not overlap at these heights. Its \(L^2\) norm is \(\asymp R^{-1/2}\), its mean is \(O(R^{-1})\), and the real part of its pairing with \(I_1^*H\) is \(\gg R^{-1}\). Centering the bump changes the pairing by \(O(R^{-2}(\log q)^C)\): the mean of \(H\) is bounded by \(\|T_L f_p\|_2\|f_r\|_2\). The centered bump lies in the continuous spectrum. Hence
\[
\|P_{\rm cont}H\|_2\gg R^{-1/2}
\tag{5.9}
\]
along this family. In particular a uniform \(R^{-1}(\log q)^{C_s}\) projection bound fails at every fixed positive \(\gamma\), already for \(s=0\).

### 5.3. Continuous frequencies and cuspidal mass

Write \(P_{\rm cont}H=\sum_{d\mid L}I_d h_d\), with level-one continuous \(h_d\) having the same Sobolev bound as (5.8). A nonzero horizontal Fourier mode \(k\) at height \(y=(qR)^{-1}\) of \(I_d h_d\) is zero unless \(d\mid k\). The nonzero coefficient is the mode \(k/d\) of \(h_d\) at height \(dy\), bounded by \(q^\varepsilon\sqrt{dy}\|h_d\|_{W^s}\) on the retained frequency range, with arbitrary inverse powers of \(1+|k|y\) off this range by the level-one continuous Fourier bound [SU, Proposition 3.1]. By Poisson summation in (3.2), the modes are \(k=\nu q+t\), \(|t|,|\nu|\ll Rq^{O(\varepsilon)}\). Counting \(t\) in one residue class for each \(\nu\) gives
\[
\sum_{d\mid L}\sqrt d\,\#\{(\nu,t):d\mid \nu q+t\}
\ll R^2 q^{O(\varepsilon)}.
\]
Since \(d\le L\asymp R^2\), this estimate also holds for the largest stretch. Therefore the continuous contribution at nonzero modes is
\[
O_\varepsilon\big((qR)^{-1/2}R^{-1/2}R^2q^\varepsilon\big)
=O_\varepsilon(q^{-1/2+\varepsilon}R).
\tag{5.10}
\]
At \(R=q^{1/6}\) this is \(O_\varepsilon(q^{-1/3+\varepsilon})\). A bound \(q^{-1/2+\varepsilon}R^{1/2}\) would have exponent \(-5/12+\varepsilon\) there. Estimate (5.9) rules out deriving that stronger frequency bound from a uniform \(R^{-1}(\log q)^{C_s}\) estimate for the projection. The zero horizontal mode of the full product has size \(O_\varepsilon(q^\varepsilon/R)\): by (5.4) and the real-\(t\) expansion (4.13), its exact coefficient is \(q^{-1}\sum_{pm=rn}f_{J_D}(m)\overline{f_{J_D}(n)}\). The Haar term is \(O(R^{-1}(\log q)^C)\) by (5.6).

The same \(T_L\) identity for the two coordinates gives
\[
\|H\|_2^2=\langle |f_p|^2,T_L|f_r|^2\rangle
=\|f\|_2^4+O((pr)^{-1/2+\theta}\|f\|_4^4).
\tag{5.11}
\]
On the fixed compact set where \(f_0\) is nonzero, the uniform convergence in §5.2 gives \(\|F_D\|_2\gg1\). The error in (5.11) is \(o(1)\) for every fixed \(\gamma>0\), since \(\|f\|_\infty\) and \(\|f\|_2\) cost logarithmic powers. The constant and continuous components have squared norms \(o(1)\). Thus \(\|P_{\rm cusp}H\|_2^2=\|F_D\|_2^4+o(1)\). This is a mass identity and does not bound an individual short-arc period from below.

### 5.4. The sparse cuspidal calculation

Here are the Fourier details of (3.2), also applicable to the product in (5.5). The unnormalized Sobolev norm of either product on \(\Gamma_0(L)\backslash G\) is \(O(R)\) times the appropriate fixed sup seminorms of its factors. With \(k\) the horizontal frequency, Poisson selects \(k=\nu q+t\) with \(|t|,|\nu|\ll Rq^{O(\varepsilon)}\). Frequencies outside this range are negligible by horizontal integration by parts and Schwartz decay of the sampling profile. The reduction to polynomially small spectral and angular cutoffs follows from taking sufficiently high fixed Sobolev orders. In a dyad \(|\nu|\asymp V\ge1\) with \(V\le Rq^{O(\varepsilon)}\), the nonzero indices have \(|k|\asymp qV\), with \(O(RVq^{O(\varepsilon)})\) choices.

For a cuspidal constituent primitive at level \(\ell_0\mid L\), and a stretch \(d\mid L/\ell_0\), its nonzero Fourier coefficient at height \(y\) is bounded, up to \(q^{O(\varepsilon)}\), by
\[
y^{1/2}\sqrt{d/L}\ \mathbf1_{d\mid k}\,|\lambda_j(k/d)|\,
          \max(1,(|k|y)^{-\theta}).
\tag{5.12}
\]
This uses the normalized primitive coefficient, the index ratio for the embedding and the factor \(\sqrt d\) of the stretch. The old Gram change has divisor-size cost [BM]. The Whittaker bound has the same spectral and angular polynomial costs after truncation, and rapid decay for large \(|k|y\). For small arguments the exceptional archimedean power is bounded by \(\theta=7/64\). Weyl counting and Cauchy–Schwarz over forms at \(\ell_0\) give \(\sqrt{\ell_0}\), paired with the unnormalized Sobolev norm \(O(R)\). The ambient eighth moment from [SU, (7.10)] is \(\sum_{0<|n|\le X}|\lambda_j(n)|^8\ll_{\varepsilon}X\,q^{O(\varepsilon)}\) in these polynomial conductor and truncated spectral ranges. Hölder in the retained set for a fixed form uses the \(1/8\) power of that moment and the \(7/8\) power of the set size.

When \(d=1\), \(\ell_0=L\), the resulting bound per dyad is
\[
(qR)^{-1/2}R(qV)^{1/8}(RV)^{7/8}(R/V)^\theta q^{O(\varepsilon)}
\ll q^{-3/8}R^{19/8}q^{O(\varepsilon)} .
\tag{5.13}
\]
Here one may use \(\max(1,(R/V)^\theta)\) if \(V\) is slightly larger than \(R\). The exponent of \(V\) below \(R\) is \(1-\theta>0\). A proper level \(\ell_0<L\) with \(d=1\) saves \(R^{1/2}\) from Weyl counting. If \(d>1\), then \(d\gg R\); the frequency count at a fixed \(\nu\) is \(O(q^{O(\varepsilon)}(1+R/d))\), and the ambient moment length is \(O(qVq^{O(\varepsilon)}/d)\). Using \(\sqrt{d\ell_0/L}\le1\) gives at most \(q^{-3/8}R^{11/8}q^{O(\varepsilon)}\). This proves the \(15/8\) exponent for the true old terms. For \(\nu=0,\ k\ne0\), dyadically sum over \(|k|\asymp X\le Rq^{O(\varepsilon)}\). Both the number of indices and the ambient moment length are \(O(Xq^{O(\varepsilon)}/d)\) when the block is nonempty. The Whittaker power is at most \((qR/X)^\theta\), and the result is \(O(q^{-1/2+\theta}R^{3/2}q^{O(\varepsilon)})\). This is within the \(q^{-3/8}R^{15/8}\) bound since \(\theta<1/8\). Holomorphic eigenvalues obey the divisor bound, giving \(q^{-1/2}R^{5/2}q^{O(\varepsilon)}\) on the main sparse set, sufficient below \(1/5\). For the general compactly supported product of §3, use the four level-one continuous stretches \(I_d h_d\), \(d\mid pr\), with \(\|h_d\|_{W^s(\mathrm{prob})}=O_U(1)\). Indeed, the four adjoint traces have this bound by positivity and probability normalization of the Hecke averages in (5.6) and their commutation with right derivatives. Project the traces to the level-one continuous space and invert their uniformly bounded Gram matrix as in §5.2. At a nonzero mode \(k\) a stretch contributes only if \(d\mid k\), with Fourier factor \(q^\varepsilon\sqrt{dy}\), where \(y=(qR)^{-1}\). The weighted alias count of §5.3 gives a total \(O_{U,\eta,\varepsilon}(q^{-1/2+\varepsilon}R^{3/2})\). Estimate (5.10) for the Eisenstein product uses the additional factor in (5.8).

For the compactly centered test in §3, the zero mode is bounded by its Haar pairing plus \(O_\varepsilon(y^{1/2}R q^\varepsilon)\) by [SU, Proposition 3.1]. For the Haar pairing the relative determinant-\(L\) correspondence has operator norm \(O(L^{-1/2+\theta})\) on mean-zero functions. Both errors are powers throughout the range of (3.2). The Poisson step [SU, (7.11)–(7.14)] together with these continuous, old, angular, and exceptional estimates proves the smooth-window corollary (3.2), with \(R^{-\varepsilon}\) attainable for sufficiently small \(\varepsilon>0\) on that fixed range.

For new Maaß forms, suppose the eighth moment over the sparse set with \(\nu\ne0\) is \(O_\varepsilon(qR\,q^{-\sigma+\varepsilon})\), uniformly over the relevant forms, levels, windows and dyads of the stated exponent range. Inserting this global sparse budget and maximizing in \(V\) uses \(7/8-\theta>0\). The resulting bound is \(q^{-1/2}R^{9/4}(qR\,q^{-\sigma})^{1/8}q^{O(\varepsilon)}\). Thus the exponent is \((19\gamma-3-\sigma)/8\). The ambient bound has exponent \(1/48\) at \(\gamma=1/6\). A target \(\gamma=1/6+\delta\) requires \(\sigma>1/6+19\delta\) for this argument to yield a strict power saving. A set-size budget \(R^2q^{O(\varepsilon)}\) would allow every fixed \(\gamma<1/5\) by the same calculation. These are sufficient conditions within this Hölder step.

Alternatively, for all pertinent uniformly smooth pairing profiles, subtract the Haar term, multiplied by the integral of the profile, from the normalized pair sum. Denote the resulting discrepancy by \(\mathcal D_{p,r}\). A sufficient hypothesis is
\[
\sum_{\substack{p,r\asymp R\\p\ne r\ {\rm prime}}}
        |\mathcal D_{p,r}|^2=o(R^2/\log^4q).
\tag{5.14}
\]
Require uniform little-oh over all dyadic short-factor scales in a fixed exponent interval from below \(3/19\) up to the desired new upper interior. The number of short primes is \(O(R/\log q)\), so (5.14) gives \(o(R^2/\log^3q)\) for the sum of absolute discrepancies. The Haar part has a power saving. Applying the Cauchy–Schwarz inequality of (3.4) gives \(o(q/\log^2q)\) per dyad for the lattice function, including its bounded-logarithmic diagonal. Summing \(O(\log q)\) dyads and multiplying by \(M\) gives the required little-oh. A sharp product boundary can be taken after the limit as in §3, using (1.5) for \(K\) and the transfer (1.3) when \(J_D\) is used. The same boundary argument includes the new upper endpoint if the interior estimate is uniform on compact subintervals below it.

## 6. The full Möbius sum and two transfer limits

### 6.1. Finite fixed-twist rough sectors

There is an absolute \(\beta_0>0\) such that the following implication holds for every fixed \(0<\beta<\beta_0\). If for each fixed squarefree positive integer \(s\),
\[
\sum_{\substack{u\in I_q/s\\ P^-(u)>q^\beta}}\mu(u)K(su)
=o\!\left(q^{3/2}/\log q\right),
\tag{6.1}
\]
then \(S_\mu(q)=o(q^{3/2}/\log q)\). More precisely, for every fixed dyadic \(Y\ge4\),
\[
S_\mu(q)
=\sum_{s\mid\prod_{p<Y}p}\mu(s)
  \sum_{\substack{u\in I_q/s\\P^-(u)>q^\beta}}\mu(u)K(su)
+O\!\left(\frac{q^{3/2}}{\log q}(1+\log Y)Y^{-1/8}\right)
+o_Y(q^{3/2}/\log q).
\tag{6.2}
\]
The implication uses a free finite cutoff followed by a limit in \(Y\). For a given \(Y\), the individual estimates in (6.1) imply cancellation in the finite sum, even though cancellation in the finite sum alone could result from interaction between sectors.

We prove the uniform tail in (6.2). The progression estimate (2.7) also applies to products
\(G_U(g_{pm,q}\Gamma)\overline{G_U(g_{rm,q}\Gamma)}\) for distinct odd primes \(p,r\asymp R\), with additional polynomial cost in \(R,U\). To see this, put \(D_b=\operatorname{diag}(b^{-1/2},b^{1/2})\), so \(D_b g_{m,q}D_b^{-1}=g_{bm,q}\). The two conjugated tests on the right quotient are well defined on the common subgroup
\(D_p^{-1}\Gamma D_p\cap D_r^{-1}\Gamma D_r=\Gamma^0(pr)\). Conjugation by the coordinate swap sends this to \(\Gamma_0(pr)\). For a progression starting at \(m_0\), first select the representative \(x_0\in[0,1)\) of \(m_0/q\bmod1\) in \(G/\Gamma_0(pr)\), where the right action of \(u(1)\in\Gamma_0(pr)\) implements this change. Lift the selected representative and the test to the principal projective cover in [KL, Proposition 7.1] and use probability Haar on its positive connected component. Its index is \(O((pr)^3)\) by reduction modulo \(p,r\), and the proposition charges its square root. The proof of (2.7) applies on this cover with the same injectivity lower bound, and differentiation through both \(D_b\) costs only fixed powers of \(R\). Rounding the interval length costs \(O(U^2)\). After enlarging \(C\), the unnormalized error on an interval \(I\) and a class modulo \(\ell\) is
\[
O\big(q^{1-\kappa}\ell^C(RU)^C+U^2\big).
\tag{6.3}
\]
The Haar main term is \(|I|/\ell\) times the same correlation for every \(\ell\). To estimate it, change variables by \(D_p\), disintegrate over the base lattice, and use the normalized determinant-\(pr\) Hecke correspondence with the remaining fixed left translate of \(G_U\). Both functions have mean zero and \(L^2\) norm \(O(U)\). The Kim–Sarnak bound gives \(O(U^2 (pr)^{-1/2+\theta})\), which in particular is \(O(U^2R^{-1/2})\).

Take \(C\ge2\) and \(0<\kappa\le1/2\) in the error bounds. Let \(P=q^\beta\), \(Q=q^\rho\), and take \(\rho,\beta\) small enough that \(4C_0\beta<\rho\) and
\[
(2C+2)\rho+(9C/8+2)\beta<\kappa/2.
\]
The upper sieve on primes \(2R\le p\le P\) has the construction (2.8) and density \(\delta_R\ll L_R\), where \(L_R=\min(1,\log(2R)/\log P)\), by the Markov and Mertens argument in (2.9). Write this square as \(s_R\) and its forbidden-prime product as \(\Pi_R\). Group integers by the largest occupied dyadic block \([R,2R)\) of odd primes at most \(P\). The high tail consists precisely of strata with \(R\ge Y\). In lattice units replace \(F\) by \(G_T\) for \(T=U_0(2P)^{1/8}\) at total cost \(O(q/T)\). Then switch to \(G_{U_R}\), \(U_R=U_0R^{1/8}\), on each stratum. The envelope (2.4) and the upper square \(s_R\) give cost \(O(qL_R/U_R+q^{1-\kappa}Q^{2C+2}T^C)\).

If \(\omega_R(d)\) is the number of eligible primes dividing \(d\) in this block, use \(1=\sum_{p\mid d,\ p\ \mathrm{eligible}}1/\omega_R(d)\) on the stratum. Write \(d=pm\); for \(p\nmid m\) its coefficient separates as \(-\mu(m)/(1+\omega_R(m))\). Extending the separated coefficient over \(p\mid m\) costs \(O(U_R(qL_R/R+RQ^2))\): the prime \(p<2R\) is coprime to \([v,w]\), whose prime factors are all at least \(2R\). Thus simultaneous divisibility by \(p\) and \([v,w]\) gives modulus \(p[v,w]\), and the interval \(I_q/p\) has length \(O(q/p)\). Summing \(p^{-2}\ll R^{-1}\) gives the stated main term. This also bounds any removal of \(p\mid m\) before separation.

On \((m,\Pi_R)=1\) the square \(s_R(m)\) equals one. Use the same nonnegative square in both Cauchy–Schwarz factors after separation. The first mass is \(O(qL_R/R+Q^2)\). The diagonal in the second factor is \(O(qL_R U_R^2+RQ^2U_R^2)\). For a pair \(p\ne r\), the exact sampling interval in (6.3) is \((I_q/p)\cap(I_q/r)\), with an empty intersection contributing zero. The off-diagonal Haar terms are \(O(qL_R U_R^2 R^{1/2})\), since each common Haar main term in (6.3) is multiplied by the exact density \(\sum_{v,w}\lambda_v\lambda_w/[v,w]=\delta_R\) before taking absolute values. Its accumulated sampling error is \(O(q^{1-\kappa}Q^{2C+2}R^{C+2}U_R^C)\), and the rounding error is absorbed. With the indicated parameters the per-stratum errors have fixed power savings. After taking the square root the main term is \(O(qL_RR^{-1/8})\). The height switch and the nonsquarefree extension terms are also bounded by this quantity up to power-saving errors. Finally,
\[
\sum_{\substack{R\ge Y\\R\ {\rm dyadic}}}L_RR^{-1/8}
\ll (1+\log Y)Y^{-1/8}/\log q.
\]
Multiplication by \(M\) gives the error in (6.2). On the remaining integers, squarefree support of \(\mu\) gives the unique factorization \(d=su\) with \(s\mid\prod_{p<Y}p\) and \(P^-(u)>P\). For large \(q\), \(P>Y\), so \(s,u\) are coprime and \(\mu(d)=\mu(s)\mu(u)\). This proves (6.2). Apply (6.1) for the finitely many \(s\) at fixed \(Y\), let \(q\) tend to infinity, and then increase \(Y\). The reduction concerns fixed integer twists including \(s=1\). The rough sets include primes, so a bound based only on their positive mass supplies order \(q^{3/2}/\log q\) rather than the required little-oh. Equation (1.3) transfers the result for \(S_\mu\) to any fixed-power stripped kernel.

### 6.2. The level loss in direct principal-cover sampling

The level dependence in [KL, Proposition 7.1] is the square root of the projective principal index, of size \(L^{3/2}\asymp R^3\) for \(L=pr\). For an interval of \(J\asymp q/R\) consecutive samples, the inverse of the left-quotient path in §3 is \(a(qR)h(-n/q)\). Reverse the interval if needed and use (2.6) with \(\ell=1\), followed by left translation by \(a(R)\). Choose the initial unipotent parameter modulo one in the intermediate right quotient \(G/\Gamma_0(pr)\) using \(u(1)\), and lift that representative to the positive connected component of the principal cover. The base point there has \(a(q/J)\asymp a(R)\) and a bounded unipotent parameter. Every element of the principal congruence subgroup is scalar modulo both \(p,r\). For a nonprojectively trivial stabilizer, an off-diagonal entry or the difference of diagonal entries has size at least \(L\) before conjugation, so after the base-point conjugation it cannot approach the identity at a scale smaller than an absolute constant. The injectivity factor in this model is therefore bounded. If \(R^b\) is the seminorm loss for the translated test, the normalized bound supplied by this substitution is of size
\[
R^{3+b}(q/R)^{-\sigma}=q^{-\sigma+\gamma(3+b+\sigma)}.
\tag{6.4}
\]
The proposition gives a fixed positive \(\sigma\) and a fixed seminorm order, with a polynomial loss available from the adjoint action. Even granting square-root discrepancy \(\sigma=1/2\), the bare principal-index cost \(b=0\) gives the ceiling \(\gamma<1/7\), and the model with a derivative cost \(R^2\) gives \(\gamma<1/11\). These are optimistic budgets for this direct substitution. The proposition itself does not assert square-root discrepancy or a seminorm loss of only \(R^2\).

### 6.3. The Ford–Maynard criterion

Ford and Maynard [FM, Theorem 2.2] give an exact criterion for when the Ford–Maynard hypotheses force a prime asymptotic. Write their triple as \((\Gamma_{\rm I},\alpha,\nu)\), with Type I parameter \(\Gamma_{\rm I}\) and Type II interval \([\alpha,\alpha+\nu]\). For triples in their set \(\mathcal Q\), put \(m_0=\lfloor(1-\Gamma_{\rm I})^{-1}\rfloor\). Condition (A1) requires a fraction \(a/n\) with positive integer numerator in the Type II interval for every \(n\ge m_0+1\). Condition (A2) requires some positive multiple of \(1-\Gamma_{\rm I}\) in that interval or its reflection about \(1/2\). In part (a), sufficiency additionally uses their auxiliary condition (w), and deducing a relative prime asymptotic further requires the comparison sequence to have prime sum at least of order \(x/(\log x)^D\) together with a sufficiently large logarithmic precision parameter.

For our comparison, grant the larger hypothetical input \((1/2,0,b)\), including the closed Type I endpoint and all divisor-bounded Type II coefficients on \(1<m\le x^b\), as in [FM, (II)] with \(\alpha=0\). The Type II test excludes \(m=1\). Even taking \(b=3/19\) strengthens the available coefficients and ranges. This triple lies in \(\mathcal Q\); \(m_0=2\), so \(n=3\) in (A1) requires \(b\ge1/3\). Condition (A2) holds with multiplier two. For each fixed \(B>0\) and all sufficiently large \(x\), part (b) supplies bounded nonnegative comparison examples \(a_n^\pm\) on \(x/2<n\le x\). With \(b_n=1\) on that interval, \(a_n^\pm-b_n\) satisfy the Ford–Maynard model Type I and II hypotheses with error \(x/(\log x)^B\), and the prime sums of the two examples lie on opposite sides of the comparison prime sum by a fixed proportion. At \(b=1/3\) for this ideal closed model, \(a=1\) works for all \(n\ge3\). Thus a generic prime-asymptotic argument using only the indicated Type I/II ranges encounters a precise three-factor obstruction. It applies to an abstract sieve model and places no restriction on further kernel-specific identities or estimates such as (6.1).

## Appendix A. Lean 4.36.0 finite certificate blueprint

The planned module is `FareyGoldbach/HorocycleSemiprimeSpectrum.lean`. The finite layer uses explicit algebraic types and supplied analytic propositions. The proposed declarations specify a future implementation.

### A.1. Data, finite identities, and estimates

Use `Matrix (Fin 2) (Fin 2) F` with `[Field F]` for the conjugacy certificate, explicit finite sets of positive integers for sums, and \(\mathbb C\) for coefficients. These inputs suffice for the following contracts.

| Proposed name | Inputs and conclusion |
|---|---|
| `conjugacy_entries` | Given a field \(F\) (`[Field F]`), \(M,t\in F\), \(M\ne0\) and \(q=M^2\), define \(g=\left(\begin{smallmatrix}M^{-1}&0\\tM^{-1}&M\end{smallmatrix}\right)\), \(g^\vee=\left(\begin{smallmatrix}M&0\\-tM^{-1}&M^{-1}\end{smallmatrix}\right)\), \(w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\), and \(w^\vee=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\). Prove both two-sided inverse identities and \(wg^\vee w^\vee=h(t/q)\operatorname{diag}(M^{-1},M)=\operatorname{diag}(M^{-1},M)h(t)\). Instantiate \(F=\mathbb R\), \(q>0\) and \(M=\sqrt q\), so \(\operatorname{diag}(M^{-1},M)=a(1/q)\). |
| `cover_dilation` | For positive integers \(b\) (cast into \(\mathbb Q\) or \(\mathbb R\)), certify \(D_bg_tD_b^{-1}=g_{bt}\) using the proportional integral diagonal matrix \(\operatorname{diag}(1,b)\). Use \(\operatorname{diag}(b,1)\), proportional to \(a(b)\), for the other conjugation. For integral \(\gamma\) of determinant one, the latter conjugation is integral exactly when \(b\mid\gamma_{21}\). For coprime \(p,r\) combine the resulting congruences. |
| `primitive_ray_index` | For \((d,k)\) with \(d>0\), factor out the positive gcd and prove uniqueness of the primitive representative. Match \(j=-k\) in (5.4) and verify the scalar \(q/(Md)=1/(d/M)\). |
| `selberg_density` | On finite squarefree products of a given prime set with downwards-closed cutoff \(Q\), implement the divisor inversion (2.8), \(\lambda_1=1\), identity (2.9), and \(\lvert \lambda_v\rvert \le1\). Prove that at most \(Q^2\) ordered pairs appear, each with modulus at most \(Q^2\). Use the supplied sampling main term and uniform error for every pair. |
| `gcd_completion` | For positive \(N_i=b_im_i\), \(g=(N_1,N_2)\), \(g_i=(g,b_i)\), prove \(g/g_i\mid m_i\), \(U=rx_1\), \(V=vx_2\), \(v\mid V\), and \((r,V)=1\) when \((U,V)=1\). Check the determinant relation \(rA_0D_0-B_0V=1\) forces \(D_0\equiv\bar r\bar A_0\pmod V\). Define congruence modulo one as the single residue class. |
| `ramanujan_divisibility` | For \(n\ne0\) and \(v\mid V\), use a supplied finite identity \(c_V(n)=\sum_{d\mid(V,n)}d\mu(V/d)\), reorganize absolute values using \([v,d]\mid V\), and bound \(\sum_{V\le C_0V_0,\ v\mid V}\lvert c_V(n)\rvert \le C_0(V_0/v)(v,n)\tau(\lvert n\rvert )\). Prove \((v,n)=\sum_{d\mid(v,n)}\varphi(d)\) or import the divisor-sum identity. Bound the remaining harmonic sum on a positive proportional interval by a constant, including the empty case. |
| `allocated_divisor` | For coprime \(r\asymp B/g_1,\ v\asymp B/g_2\) and \(w^2\mid rv\), construct the unique \(w=w_1w_2\) with \(w_1^2\mid r,\ w_2^2\mid v\). Allocate \(e\mid (j,(r/w_1^2)(v/w_2^2))\) as \(e=e_1e_2\) with \(e_1\mid r/w_1^2,\ e_2\mid v/w_2^2\). Count at most \(O(B^2/(g_1g_2w_1^2w_2^2e))\) pairs for a fixed allocation by positive multiples up to the upper endpoints. Weight by \(w_1w_2\sqrt e\); the remaining factors are \(1/(w_1w_2)\) and \(1/\sqrt e\). Use truncated harmonic sums and the divisor bound \(\sum_{e\mid\lvert j\rvert}\tau(e)/\sqrt e\) to obtain (4.9). The unweighted allocation is the \(w=1\) case. |
| `centered_residue_fibres` | For each centered residue \(u\), map \((a,n)\) to \(an\) with \(q\le n\le4q\) and \(a\le C_1A\). Use positive products, at most \(O(A+1)\) possible integers in the residue, and a supplied maximum divisor count on this finite interval. Include residue zero with the original length bound \(O(B)\). |
| `four_cover_traces` | For distinct primes \(p,r\), classify the four adjoint traces by \(d\) as in (5.6). The finite part is the independent choice of projective lines modulo \(p,r\), the primitive determinant of the relative diagonal matrix, and \(de/(d,e)^2\) for the pair \(d,e\mid pr\). The supplied analytic part identifies these averages with normalized Hecke operators. |
| `alias_divisibility_count` | For positive \(N_0,T_0,d\), bound the number of \((\nu,t)\) with \(\lvert \nu\rvert \le N_0,\ \lvert t\rvert \le T_0,\ d\mid q\nu+t\) by \((2N_0+1)(1+2T_0/d)\), interpreted as an inequality in \(\mathbb R\). Weight each count by \(\sqrt d\) and sum over \(d\mid pr\). |
| `prime_pair_variance` | For a finite short-prime set \(P\) and long-prime set \(Q'\), expand the complex square of the inner sum against the nonnegative row majorant. For \(P_0=\lvert P\rvert \) prove \(\sum_{p\ne r}\lvert D_{p,r}\rvert \le\sqrt{P_0(P_0-1)}(\sum_{p\ne r}\lvert D_{p,r}\rvert ^2)^{1/2}\) with ordered pairs and the empty case separated. If each pair sum is \(X\) times its normalized discrepancy plus normalized Haar term, multiply the off-diagonal budget by \(X=q/R\), and multiply the entire resulting inner bound by \(\lvert Q'\rvert \). |
| `rough_sector_factorization` | For squarefree \(n\) with no prime factor in \([Y,P]\), \(P\ge Y\), split its prime factors at \(Y\) into a unique \((s,u)\) with \(s\mid\prod_{p<Y}p\) and \(P^-(u)>P\); prove \((s,u)=1\) and multiplicativity of \(\mu\). Use the equivalent constraint \(su\in I_q\) rather than rounding \(I_q/s\) twice. |

### A.2. Rational exponent ledger

The exponent certificates use rational variables and arithmetic, so they can be proved by `norm_num`, `ring`, and `linarith`. In the analytic handoff, \(\log q>0\) and the losses denoted by \(\varepsilon\) are fixed after choosing a strict margin.

| Proposed name | Identity or equivalence |
|---|---|
| `critical_chain` | \(25/167<3/19<1/6<1/3<1/2\). |
| `sarnak_ubis_exponent` | \(-1/2+(9/4)\gamma+(1+\gamma-\sigma)/8=(19\gamma-3-\sigma)/8\); at \((\gamma,\sigma)=(1/6,0)\) the value is \(1/48\). For fixed \(\delta\ge0\), negativity at \(\gamma=1/6+\delta\) is equivalent to \(\sigma>1/6+19\delta\). The set-size moment \(2\gamma\) in place of \(1+\gamma-\sigma\) gives \((5\gamma-1)/2\). |
| `sieve_cutoff_exponents` | With \(U=(\log q)^{1/2}\), \(T=(\log q)^2\) and cardinality log exponent \(-2\), the two main terms \(U\lvert \mathcal A\rvert \) and \(q/(U\log q)\) both have log exponent \(-3/2\), and \(q/T\) has exponent \(-2\). For \(m\ge1\) bands, the choice \(U=\sqrt{\log q/m}\) gives \(\sqrt m\) in both main terms when \(U\) is admissible. The power-saving error absorbs every fixed logarithmic power. |
| `continuous_bilinear_exponent` | \(((1-\gamma)+(3/2+(5/2)\gamma))/2=5/4+(3/4)\gamma\), below \(3/2\) iff \(\gamma<1/3\). |
| `completed_zero_exponent` | \(((1-\gamma)+(3/2+2\gamma))/2=5/4+\gamma/2\), below \(3/2\) iff \(\gamma<1/2\). |
| `kim_sarnak_threshold` | At \(\theta=7/64\), \((1-2\theta)/(5+2\theta)=25/167\). For \(0\le\theta<1/2\), \(5/4+\theta/2+(5/4+\theta/2)\gamma<3/2\) iff \(\gamma<(1-2\theta)/(5+2\theta)\). |
| `joint_loss_exponent` | \(((1-\gamma)+(3/2+(5/2)\gamma+\lambda/2))/2=5/4+(3/4)\gamma+\lambda/4\), below \(3/2\) iff \(3\gamma+\lambda<1\). The loss power before Cauchy–Schwarz is \(q^{\lambda/2}\). |
| `continuous_alias_exponent` | With normalized projection loss \(R^{-\alpha}\), the count and height factors give \(q^{-1/2}R^{3/2-\alpha}\). At \(\alpha=1/2,\gamma=1/6\) this has exponent \(-1/3\), as proved here. At the hypothetical \(\alpha=1\) it has exponent \(-5/12\). The mass lower bound (5.9) excludes a uniform analytic hypothesis \(\alpha=1\) for this projection. |
| `old_cusp_exponents` | The ambient exponent is \(-3/8+(19/8)\gamma\); a proper primitive level with \(d=1\) removes \(\gamma/2\), and \(d>1\) gives at most \(-3/8+(11/8)\gamma\). At \(1/6\) the \(15/8\) bound is \(-1/16\). The \(\nu=0\) exponent is \(-1/2+\theta+3\gamma/2\). |
| `variance_log_budget` | \(R/\log q\) times the square root of \(o(R^2/\log^4q)\) gives \(o(R^2/\log^3q)\). With \(X=q/R\) the outer \(X^2/\log q\) yields a squared bound \(o(q^2/\log^4q)\). Summing \(O(\log q)\) blocks after taking square roots gives \(o(q/\log q)\) before the \(M\) factor. |
| `principal_cover_models` | \(-\sigma+\gamma(3+b+\sigma)<0\) iff \(\gamma<\sigma/(3+b+\sigma)\) for \(\sigma>0,b\ge0\). At \(\sigma=1/2\), the choices \(b=0,2\) give \(1/7,1/11\). |
| `rough_sieve_error_budget` | Fix \(C\ge2\), \(0<\kappa\le1/2\), and positive \(\rho,\beta\) with \(4C_0\beta<\rho\) and \((2C+2)\rho+(9C/8+2)\beta<\kappa/2\). The exponent of the envelope error is \(1-\kappa+(2C+2)\rho+C\beta/8<1-\kappa/2\), and that of the aggregate pair error is \(1-\kappa+(2C+2)\rho+(9C/8+2)\beta<1-\kappa/2\). The extension and rounding errors have exponents at most \(2\rho+9\beta/8\) and \(2\rho+9\beta/4\), respectively, both \(<\kappa/2\). Also \(2\rho+\beta<1\), so \(Q^2\) is absorbed in \(qL_R/R\) for \(L_R\gg1/\log q\). The square-root error has exponent at most \(1-\kappa/4\). |
| `rough_sieve_tail_budget` | The height tail \(q/T\) has exponent \(1-\beta/8\). For \(Y\) dyadic and \(R=Y2^j\), use \(L_R\le\log(2R)/(\beta\log q)\) and \(R^{-1/8}=Y^{-1/8}2^{-j/8}\). The two convergent sums of \(2^{-j/8}\) and \(j2^{-j/8}\) yield \(O_\beta((1+\log Y)Y^{-1/8}/\log q)\). Multiply by \(qM\) to obtain the error in (6.2). The geometric-series estimates are supplied as real bounds alongside the rational exponents. |

### A.3. Explicit analytic propositions

The proposed assembly takes explicit `Prop` inputs. Fix the weights, intervals, exponent bands and smoothness orders before the eventual quantifiers unless a field explicitly requires uniformity in them. The following fields specify the analytic data.

| Proposed proposition field | Quantified hypothesis and use |
|---|---|
| `siegel_sampling : Prop` | For every sampled integer \(t\), (2.1) identifies \(K(t)\) with \(MF(g_{t,q}\Gamma)\). The height count and centered tail (2.3) hold uniformly on one residue system. |
| `sharp_progression : Prop` | There exist fixed \(\kappa>0,C,j_0\) such that for every compact smooth test, interval of length \(O(q)\), modulus and residue, the deviation from real interval density times probability Haar mean is bounded by (2.7). |
| `cusp_envelope : Prop` | For all \(U_0\le U\le T\), the specified nonnegative smooth envelope dominates \(\lvert G_T-G_U\rvert \), has integral \(O(U^{-1})\), and has the required norm \(O(T^C)\). |
| `major_arc_transfer : Prop` | For each admissible cutoff, (1.3) holds on a full residue system. For every real \(t\), \(K(t)\) and \(J_D(t)\) have (4.13), with the same divisor-bounded unreduced coefficients \(f_K(n),f_{J_D}(n)\), supported on \(q\le n\le4q\). Retain the ordinary Fourier frequency \(n/q\) so that the horizontal zero mode of the product uses \(pm=rn\) exactly. |
| `paired_progression : Prop` | For distinct odd primes \(p,r\asymp R\), the same main Haar correlation applies to every residue class in (6.3), with normalized bound \(O(U^2R^{-1/2})\) and the indicated polynomial error. |
| `su_smooth_pairing : Prop` | For each fixed compact exponent subinterval of \((1/8,3/19)\), fixed \(U\), and family of smooth profiles with common compact support and uniform derivative bounds, (3.2) holds uniformly in \(p,r,q,R\). |
| `prime_counts_and_boundaries : Prop` | For the fixed exponent band and fixed positive boundary widths, use (3.5), (3.7), and the Mertens estimates, with constants uniform for the widths after the limit in \(q\). |
| `bilinear_poisson_and_truncation : Prop` | For each fixed admissible interval and coefficient family, supply the Cauchy–Schwarz square (4.1), Poisson in \(a\) and over the \(y_1\) residue in (4.2), and the exact three-term inclusion–exclusion \(\mathcal E_{s=0}+\mathcal E_{\nu=0}-\mathcal E_{s=\nu=0}\) plus the part \(s\nu\ne0\). Bound each of the three zero terms by \(O_\varepsilon(q^{2+\varepsilon})\), using the \(j\)-Poisson bound (4.4) in the \(\nu=0\) term. For each desired tail exponent choose smooth cutoffs with the scales (4.3), giving a power-negligible discarded part before completion. |
| `kuznetsov_separated : Prop` | For each admissible sign and dyad, retain the completed summand with \(\overline{W_1(gV/(b_2M))}\) and fixed \(\widehat\chi(A(k-s/q))\). Supply the smooth Fourier separation, the outside factor \(AM/\sqrt r\), the scales \(D,N,L,C_{\rm mod}\), and the real and exceptional transform bounds of §4.3. |
| `young_continuous_harmonic : Prop` | For coprime \(r,v\), trivial-character level \(L=rv\), every \(w^2\mid L\), \(n\ne0\), and real \(t\ne0\), impose (4.7) at each of \(\infty,1/v\), summing only primitive \(\chi\) of conductor \(w\) and \(d\mid L_w\). Use the factor \(w(n,L_w)/L\), an allowed ineffective \(\varepsilon\)-constant, and conductor-wise Cauchy–Schwarz (4.8). |
| `joint_cusp_budget : Prop` | For every sufficiently large prime \(q\), admissible fixed \(g,s,k,g_1,g_2\), and retained sign and frequency blocks, impose the weighted square budget (4.11) with loss \(q^{\lambda/2}\). Its square-root consequence is (4.12). This field is an extra hypothesis for the enhanced Type II range. |
| `eisenstein_ray_and_trace : Prop` | For each \(1\le D<4q/5\) and all real \(t\), supply the exact identity (5.4) for (5.1). In \(0<D/M\le1\) impose (5.3) and the support and seminorm estimates of §5.1. Supply the zero Haar and cusp projections, the fiber averages (5.6), the continuous Hecke bounds, and (5.7) on the range used in Theorem 4. |
| `continuous_projection_and_fourier : Prop` | For the level-\(pr\) product, supply the Plancherel decomposition into the four continuous stretches and Gram inversion in §5.2. For \(k\ne0\), each stretch \(d\) contributes only for \(d\mid k\), with the level-one Fourier estimate at height \(dy\) used in (5.10), including its rapid-decay tail. For the Eisenstein product impose the seminorm gain (5.8), and for the compact product use the \(O_U(1)\) probability Sobolev bound of §5.4. |
| `cusp_test_lower_bound : Prop` | For nonzero fixed weights, supply: (i) existence of a comparable prime-pair family \(p\ne r\) with \(p/R,r/R\to1\) (from the prime number theorem), (ii) compact-uniform convergence to \(f_0\), nonvanishing of its horizontal average on a fixed cusp rectangle, and the Hecke Riemann-sum limit along that family, and (iii) membership of the centered \(x\)-independent cusp bump \(\mathcal B(Y/R,k)\) in the continuous spectrum (orthogonal to cusp forms by vanishing unipotent constant term and to constants by centering, with no nonconstant residual spectrum on \(\mathrm{SL}_2(\mathbb Z)\backslash G\)), with \(L^2\) norm \(\asymp R^{-1/2}\) and real trace pairing \(\gg R^{-1}\), giving (5.9). |
| `hecke_fourth_mass : Prop` | Use probability Haar and the normalized determinant-\(pr\) trace to identify \(\lVert H\rVert_2^2=\langle \lvert f_p\rvert^2,T_{pr}\lvert f_r\rvert^2\rangle\) for every admissible pair. With the uniform mean-zero Hecke norm, supply the fourth-mass error and identity (5.11). |
| `old_and_sparse_whittaker : Prop` | For every retained frequency and stretched primitive constituent, (5.12) holds with uniform \(q^\varepsilon\) losses and the old Gram and Weyl bounds. The ambient eighth moment holds with length equal to the supplied primitive index range. |
| `sparse_new_eighth_moment : Prop` | Uniformly for all forms new at both primes and every relevant dyad, (nonzero \(\nu\) frequency set) the eighth moment is \(O_\varepsilon(qR\,q^{-\sigma+\varepsilon})\). This is a conditional strengthening. |
| `prime_short_arc_variance : Prop` | For every profile family as in §5.4 and all relevant dyads, the ordered off-diagonal variance satisfies (5.14), with little-oh uniform in the dyadic scales. This is a separate sufficient hypothesis. |
| `twisted_rough_cancellation : Prop` | For each fixed squarefree \(s\), (6.1) holds at the same fixed \(\beta\). Only finitely many such propositions are used for any fixed \(Y\). |

The finite Lean certificate should keep the Fourier, Hecke, Selberg and Cauchy–Schwarz normalizations in their respective interfaces. For example, the discrepancy in `prime_pair_variance` includes the factor \(R/q\), while the two-block arithmetic ledger in `joint_loss_exponent` starts from the unnormalized Cauchy–Schwarz square.

### A.4. Proposed Lean signatures

This Lean 4.36.0 skeleton binds the finite ledger, the unconditional and conditional analytic predicates, and every main conclusion to one shared concrete record `KernelData`, preventing vacuous `True → False` instantiations of detached proposition placeholders. The proposed module and its proofs remain pending implementation and compilation. In the full Lean implementation, each field of `UnconditionalAnalyticSpec D` is supplied by combining the granular analytic propositions in §A.3 with the finite algebraic certificates of §§A.1–A.2. In `uniformPowerBound` the constant is chosen after \(\varepsilon\) and the fixed data, and the admissible block is quantified inside the eventual statement. In `littleOOnOddPrimes` each tolerance is chosen before taking \(q\) large.

```lean
import Mathlib

open Filter
open scoped Topology

namespace FareyGoldbach.HorocycleSemiprimeSpectrum

def oddPrimeFilter : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {q : ℕ | q.Prime ∧ Odd q}

def uniformPowerBound
    (Block : ℕ → Type) (admissible : (q : ℕ) → Block q → Prop)
    (error : (q : ℕ) → Block q → ℝ) (power : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q in oddPrimeFilter,
      ∀ b : Block q, admissible q b →
        |error q b| ≤ C * Real.rpow (q : ℝ) (power + ε)

def littleOOnOddPrimes (error scale : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᶠ q in oddPrimeFilter, |error q| ≤ η * |scale q|

def bigOOnOddPrimes (error scale : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q in oddPrimeFilter, |error q| ≤ C * |scale q|

structure KernelData where
  γ : ℝ
  lam : ℝ
  σ : ℝ
  hγ_pos : 0 < γ
  hγ_half : γ < 1 / 2
  hlam_nonneg : 0 ≤ lam
  hσ_nonneg : 0 ≤ σ
  weightsNonzero : Prop
  bandSumK : ℕ → ℝ
  bandSumJD : ℕ → ℝ
  roughAbsBand : ℕ → ℝ
  E_cont : ℕ → ℝ
  E_l0 : ℕ → ℝ
  E_cusp : ℕ → ℝ
  typeI_err : ℕ → ℝ
  projNorm : ℕ → ℝ
  projNormOnFamily : ℕ → ℝ
  contNonzero : ℕ → ℝ
  oldCusp : ℕ → ℝ
  fullMassSq : ℕ → ℝ
  cuspMassSq : ℕ → ℝ
  FD_normSq : ℕ → ℝ
  fullMoebius : ℕ → ℝ
  twistedRough : ℕ → ℕ → ℝ
  Dyad : ℕ → Type
  admissibleDyad : (q : ℕ) → Dyad q → Prop
  dyadScale : (q : ℕ) → Dyad q → ℝ
  newSparseEighth : (q : ℕ) → Dyad q → ℝ
  shortArcNewMaass : (q : ℕ) → Dyad q → ℝ
  shortArcRest : (q : ℕ) → Dyad q → ℝ
  shortArcDisc : (q : ℕ) → Dyad q → ℝ
  shortArcSum : (q : ℕ) → Dyad q → ℝ
  shortArcVariance : (q : ℕ) → Dyad q → ℝ
  beyondBandSum : ℕ → ℝ
  Block : ℕ → Type
  admissible : (q : ℕ) → Block q → Prop
  blockCuspNorm : (q : ℕ) → Block q → ℝ

noncomputable def scaleSemiprime (q : ℕ) : ℝ :=
  Real.rpow (q : ℝ) (3 / 2 : ℝ) / Real.log (q : ℝ)

noncomputable def scaleRoughBand (q : ℕ) : ℝ :=
  Real.rpow (q : ℝ) (3 / 2 : ℝ) / Real.rpow (Real.log (q : ℝ)) (3 / 2 : ℝ)

def uniformDyadLittleO
    (Dyad : ℕ → Type) (admissibleDyad : (q : ℕ) → Dyad q → Prop)
    (error scale : (q : ℕ) → Dyad q → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : Dyad q, admissibleDyad q d →
        |error q d| ≤ η * |scale q d|

def FiniteSpec (D : KernelData) : Prop :=
  ((25 : ℝ) / 167 < 3 / 19 ∧ (3 : ℝ) / 19 < 1 / 6 ∧
    (1 : ℝ) / 6 < 1 / 3 ∧ (1 : ℝ) / 3 < 1 / 2) ∧
  ((1 - D.γ) + (3 / 2 + (5 / 2) * D.γ)) / 2 = 5 / 4 + (3 / 4) * D.γ ∧
  ((1 - D.γ) + (3 / 2 + 2 * D.γ)) / 2 = 5 / 4 + D.γ / 2 ∧
  ((1 - D.γ) + (3 / 2 + (5 / 2) * D.γ + D.lam / 2)) / 2 =
    5 / 4 + (3 / 4) * D.γ + D.lam / 4 ∧
  (-1 / 2 + (9 / 4) * D.γ + (1 + D.γ - D.σ) / 8 = (19 * D.γ - 3 - D.σ) / 8)

def Theorem1 (D : KernelData) : Prop :=
  littleOOnOddPrimes D.bandSumK scaleSemiprime ∧
  littleOOnOddPrimes D.bandSumJD scaleSemiprime

def Theorem2 (D : KernelData) : Prop :=
  bigOOnOddPrimes D.roughAbsBand scaleRoughBand

def Theorem3 (D : KernelData) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.E_cont q| ≤ C * Real.rpow (q : ℝ) (3 / 2 + (5 / 2) * D.γ + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.E_l0 q| ≤ C * Real.rpow (q : ℝ) (3 / 2 + 2 * D.γ + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.typeI_err q| ≤ C * Real.rpow (q : ℝ) (2 - D.γ + ε))

def Theorem4 (D : KernelData) : Prop :=
  (∃ C_s : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    D.projNorm q ≤ C * Real.rpow (q : ℝ) (-D.γ / 2) * Real.rpow (Real.log (q : ℝ)) C_s) ∧
  (D.weightsNonzero → ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    c * Real.rpow (q : ℝ) (-D.γ / 2) ≤ D.projNormOnFamily q) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.contNonzero q| ≤ C * Real.rpow (q : ℝ) (-1 / 2 + D.γ + ε)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    |D.oldCusp q| ≤ C * Real.rpow (q : ℝ) (-3 / 8 + (15 / 8) * D.γ + ε)) ∧
  littleOOnOddPrimes (fun q => D.cuspMassSq q - (D.FD_normSq q) ^ 2) (fun _ => 1)

def JointCuspBudgetSpec (D : KernelData) : Prop :=
  uniformPowerBound D.Block D.admissible D.blockCuspNorm (D.lam / 2)

def EnhancedTypeII (D : KernelData) : Prop :=
  3 * D.γ + D.lam < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      Real.sqrt (Real.rpow (q : ℝ) (1 - D.γ) * |D.E_cusp q|) ≤
        C * Real.rpow (q : ℝ) (3 / 2 - δ)

def SparseNewEighthSpec (D : KernelData) : Prop :=
  19 * D.γ - 3 - D.σ < 0 ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
    ∀ d : D.Dyad q, D.admissibleDyad q d →
      |D.newSparseEighth q d| ≤
        C * Real.rpow (q : ℝ) (1 - D.σ + ε) * D.dyadScale q d)

def PrimeShortArcVarianceSpec (D : KernelData) : Prop :=
  uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcVariance
    (fun q d => (D.dyadScale q d) ^ 2 / Real.rpow (Real.log (q : ℝ)) 4)

def BeyondOneSixth (D : KernelData) : Prop :=
  littleOOnOddPrimes D.beyondBandSum scaleSemiprime

def TwistedRoughCancellationSpec (D : KernelData) : Prop :=
  ∀ s : ℕ, Squarefree s → 0 < s →
    littleOOnOddPrimes (fun q => D.twistedRough s q) scaleSemiprime

def FullMoebius (D : KernelData) : Prop :=
  littleOOnOddPrimes D.fullMoebius scaleSemiprime

structure UnconditionalAnalyticSpec (D : KernelData) : Prop where
  semiprime_limit_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → ∀ η δ : ℝ, 0 < η → 0 < δ →
      ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.bandSumK q| ≤ C * (U * (η + δ) + U⁻¹) * |scaleSemiprime q|
  major_arc_strip_band :
    littleOOnOddPrimes (fun q => D.bandSumJD q - D.bandSumK q) scaleSemiprime
  rough_band_sieve :
    bigOOnOddPrimes D.roughAbsBand scaleRoughBand
  continuous_and_zero_and_typeI :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_cont q| ≤ C * Real.rpow (q : ℝ) ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.E_l0 q| ≤ C * Real.rpow (q : ℝ) ((1 - D.γ) + 1 / 2 + 3 * D.γ + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.typeI_err q| ≤ C * Real.rpow (q : ℝ) (1 - D.γ + ε) *
        (Real.rpow (q : ℝ) D.γ + (q : ℝ) * Real.log (q : ℝ)))
  cusp_block_aggregation :
    ∀ α : ℝ,
      uniformPowerBound D.Block D.admissible D.blockCuspNorm α →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
        |D.E_cusp q| ≤ C * Real.rpow (q : ℝ) ((1 - D.γ) + 1 / 2 + (7 / 2) * D.γ + α + ε)
  eisenstein_projection_and_traces :
    (∃ C_s : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      D.projNorm q ≤ C * Real.rpow (q : ℝ) (-D.γ / 2) * Real.rpow (Real.log (q : ℝ)) C_s) ∧
    (D.weightsNonzero → ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      c * Real.rpow (q : ℝ) (-D.γ / 2) ≤ D.projNormOnFamily q) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.contNonzero q| ≤ C * Real.rpow (q : ℝ) (-(1 + D.γ) / 2 + 2 * D.γ + ε) * D.projNorm q) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      |D.oldCusp q| ≤ C * Real.rpow (q : ℝ) (-3 / 8 + (15 / 8) * D.γ + ε))
  cusp_mass_decomposition :
    littleOOnOddPrimes (fun q => D.fullMassSq q - (D.FD_normSq q) ^ 2) (fun _ => 1) ∧
    littleOOnOddPrimes (fun q => D.fullMassSq q - D.cuspMassSq q) (fun _ => 1)
  dyad_scale_range :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        c₁ ≤ D.dyadScale q d ∧ D.dyadScale q d ≤ C₁ * Real.rpow (q : ℝ) D.γ
  short_arc_spectral_split :
    (∀ᶠ q : ℕ in oddPrimeFilter, ∀ d : D.Dyad q, D.admissibleDyad q d →
      |D.shortArcDisc q d| ≤ |D.shortArcNewMaass q d| + |D.shortArcRest q d|) ∧
    (∃ η_rest C : ℝ, 0 < η_rest ∧ 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcRest q d| ≤ C * Real.rpow (q : ℝ) (-η_rest))
  sparse_holder_to_new_maass :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcNewMaass q d| ≤
          C * Real.rpow (q : ℝ) (-1 / 2 + ε) * Real.rpow (D.dyadScale q d) (9 / 4 : ℝ) *
            Real.rpow |D.newSparseEighth q d| (1 / 8 : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcSum q d| ≤
          C * ((D.dyadScale q d) ^ 2 / (Real.log (q : ℝ)) ^ 2) * |D.shortArcDisc q d|)
  variance_to_short_arc_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in oddPrimeFilter,
      ∀ d : D.Dyad q, D.admissibleDyad q d →
        |D.shortArcSum q d| ≤
          C * (D.dyadScale q d / Real.log (q : ℝ)) * Real.sqrt |D.shortArcVariance q d|
  short_arc_sum_to_beyond_band :
    uniformDyadLittleO D.Dyad D.admissibleDyad D.shortArcSum
      (fun q d => (D.dyadScale q d) ^ 2 / (Real.log (q : ℝ)) ^ 3) →
    BeyondOneSixth D
  rough_sector_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 4 ≤ Y →
      ∃ S : Finset ℕ, (∀ s ∈ S, Squarefree s ∧ 0 < s) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ q : ℕ in oddPrimeFilter,
          |D.fullMoebius q - ∑ s ∈ S, D.twistedRough s q| ≤
            (C * (1 + Real.log (Y : ℝ)) * Real.rpow (Y : ℝ) (-1 / 8 : ℝ) + η) *
              |scaleSemiprime q|

def RouteO22Assembly (D : KernelData) : Prop :=
  FiniteSpec D → UnconditionalAnalyticSpec D →
    Theorem1 D ∧ Theorem2 D ∧ Theorem3 D ∧ Theorem4 D ∧
    (JointCuspBudgetSpec D → EnhancedTypeII D) ∧
    ((SparseNewEighthSpec D ∨ PrimeShortArcVarianceSpec D) → BeyondOneSixth D) ∧
    (TwistedRoughCancellationSpec D → FullMoebius D)

end FareyGoldbach.HorocycleSemiprimeSpectrum
```

In the concrete instantiation, `D.blockCuspNorm` normalizes each block sum in (4.11) by \(B^{3/2}/(g\sqrt{g_1})\), so `JointCuspBudgetSpec D` encodes the block-level budget (4.11) alone, while `cusp_block_aggregation` aggregates over \(g_1,g_2,g\), shifts, and the outside factor \(AM\) to yield (4.12) and hence `EnhancedTypeII D` via `FiniteSpec D` whenever \(3\gamma+\lambda<1\). For crossing \(1/6\), all short-arc quantities are uniformly indexed by admissible dyads `d : D.Dyad q` with scale `R = D.dyadScale q d` bounded by \(O(q^\gamma)\) via `dyad_scale_range`. Under `SparseNewEighthSpec D`, `sparse_holder_to_new_maass` bounds the new Maaß \(\nu\ne 0\) contribution `D.shortArcNewMaass q d` uniformly across dyads with exponent \((19\gamma-3-\sigma)/8<0\), while `short_arc_spectral_split` supplies the triangle split \(|\mathcal D_{p,r}|\le |\mathcal D^{\rm new}_{p,r}|+|\mathcal D^{\rm rest}_{p,r}|\) together with the uniform power saving \(q^{-\eta_{\rm rest}}\) for all remaining spectral pieces (continuous, true old Maaß, \(\nu=0\), holomorphic, and zero/Haar terms), yielding `uniformDyadLittleO` for `D.shortArcSum` at scale \(R^2/\log^3 q\). Under `PrimeShortArcVarianceSpec D`, `variance_to_short_arc_sum` applies Cauchy–Schwarz (`prime_pair_variance`) uniformly across dyads to obtain the same `uniformDyadLittleO` bound, and `short_arc_sum_to_beyond_band` closes `BeyondOneSixth D` via §3.2/§5.4. The projection lower bound in `Theorem4 D` and `eisenstein_projection_and_traces` explicitly requires `D.weightsNonzero` and evaluates on the comparable prime-pair family (`D.projNormOnFamily`). Likewise `semiprime_limit_bound` and `major_arc_strip_band` yield `Theorem1 D`, `continuous_and_zero_and_typeI` reduces to `Theorem3 D`, `eisenstein_projection_and_traces` and `cusp_mass_decomposition` yield `Theorem4 D`, and `rough_sector_tail` combines with `TwistedRoughCancellationSpec D` to give `FullMoebius D`.

## References

- [BM] V. Blomer and D. Milićević, *The second moment of twisted modular \(L\)-functions*, Geom. Funct. Anal. **25** (2015), 453–516. [Author version](https://arxiv.org/abs/1404.7845)
- [DI] J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, Invent. Math. **70** (1982), 219–288. [Article](https://doi.org/10.1007/BF01390728)
- [FM] K. Ford and J. Maynard, *On the theory of prime producing sieves*, Theorem 2.2. [Author version](https://arxiv.org/abs/2407.14368)
- [KL] O. Khalil and M. Luethi, *Random walks, spectral gaps, and Khintchine's theorem on fractals*, Invent. Math. **232** (2023), 713–831. [Proposition 7.1](https://arxiv.org/pdf/2101.05797v4#page=36)
- [KS] H. H. Kim, *Functoriality for the exterior square of \(\mathrm{GL}_4\) and the symmetric fourth of \(\mathrm{GL}_2\)*, with Appendix 2 by H. H. Kim and P. Sarnak, J. Amer. Math. Soc. **16** (2003), 139–183. [Article](https://doi.org/10.1090/S0894-0347-02-00410-1)
- [KY] E. M. Kıral and M. P. Young, *Kloosterman sums and Fourier coefficients of Eisenstein series*, Ramanujan J. **49** (2019), 391–409. [Author version](https://arxiv.org/abs/1710.00914)
- [P16] KenRui Lin, *Major-Arc Stripping and Averaged Schatten Bounds for a Balanced Exponential Kernel*, companion paper. [TeX source](../paper/MajorArcStripping_Schatten4_Prime.tex)
- [P17] KenRui Lin, *Fixed-Twist Möbius Cancellation and Bilinear Estimates for a Balanced Exponential Kernel*, companion paper. [TeX source](../paper/HorocycleMoebius_BalancedKernel_Prime.tex)
- [Pas] A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of \(n^2+1\)*, Forum Math. Pi **14** (2026), e8. [Author version](https://arxiv.org/abs/2404.04239)
- [Si] C. L. Siegel, *A mean value theorem in geometry of numbers*, Ann. of Math. **46** (1945), 340–347. [Article](https://www.jstor.org/stable/1969027)
- [SU] P. Sarnak and A. Ubis, *The horocycle flow at prime times*, J. Math. Pures Appl. **103** (2015), 575–618. [Author version](https://arxiv.org/abs/1110.0777)
- [Yo] M. P. Young, *Explicit calculations with Eisenstein series*, J. Number Theory **199** (2019), 1–48. [Author version](https://arxiv.org/abs/1710.03624)
