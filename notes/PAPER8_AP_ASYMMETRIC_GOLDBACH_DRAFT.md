# Extremely asymmetric binary Goldbach in arithmetic progressions

**Paper 8 · route-k · Direction E · proof draft · 29 November 2026**

**Abstract.** Assuming Dirichlet GRH, we prove a Hardy–Littlewood asymptotic for labelled representations \(N=p+p'\) with \(p\le M\), \(p\equiv b_1\bmod r\), and \(p'\equiv b_2\bmod r\). The modulus is fixed in each average and may vary with \(X\). Both reduced classes are arbitrary. We give a three-term mean-square bound in progression coordinates and an explicit fixed-cutoff bound for the number of compatible even targets without a representation. A single density-one set supports all cutoffs from a common lower endpoint to \(X\). The lower endpoint can diverge arbitrarily slowly relative to \(r^3(\log X)^2(\log\log X)^4\) for polylogarithmic \(r\), or relative to \(r^3(\log X)^6\) for power-sized \(r\). The local factor at \(2\) is \(1\) for even \(r\) and \(2\) for odd \(r\).

## 1. Statements and conventions

Write \(e(t)=e^{2\pi it}\), \(\mathbb T=\mathbb R/\mathbb Z\) with Haar mass one, \(L=\log X\), \(\ell=\log L\), and take \(X\) sufficiently large. Throughout, \(r\ge1\) is an integer and \(1\le b_i\le r\), \((b_i,r)=1\) represent the prescribed classes. In particular \(b_i=1\) when \(r=1\). Let
\[
 \mathcal N=\{N\in[X,2X]\cap2\mathbb Z:N\equiv b_1+b_2\bmod r\},\qquad
 E_{M,r}(X;b_1,b_2)=\#\{N\in\mathcal N:R_{M,r}(N;b_1,b_2)=0\},
\]
\[
 R_{M,r}(N;b_1,b_2)=
 \sum_{\substack{p+p'=N,\ p\le M\\p\equiv b_1\bmod r,\ p'\equiv b_2\bmod r}}
        (\log p)(\log p').
\]
The primes are labelled. All cutoff parameters may be real. The compatible targets occupy one class modulo \([2,r]\), since \(b_1+b_2\) is even when \(2\mid r\). Hence \(\#\mathcal N=X/[2,r]+O(1)\).

Let \(c_q(n)=\sum_{a\bmod q}^{*}e(an/q)\) and
\[
 S_Q(N)=\sum_{\substack{q\le Q\\(q,r)=1}}\frac{\mu(q)^2 c_q(N)}{\varphi(q)^2},
 \qquad S(N)=\mathfrak S_{2,r}(N)=\lim_{Q\to\infty}S_Q(N).
\]
The star includes the single residue modulo \(1\). Put
\[
 m=M/r,\quad \rho=\varphi(r)/r,\quad A_M=\frac{Mr}{\varphi(r)^2}=\frac{m}{\rho^2},
 \quad T=\log(2rM),\quad F(M)=\rho^3\frac{r^{3/2}L T^2}{\sqrt M}.
\]
The prescribed three rows are
\[
 \mathcal B(M,Q)=
 \frac{\varphi(r)^2 L^2\log(2Q)}{M}
 +F(M)
 +\rho\frac{L(\log\log(3Q))^2}{Q^2}.                                      \tag{1}
\]

**Theorem 1 (Dirichlet GRH).** All assertions are uniform in the two reduced classes and apply to both parities and to composite moduli.

1. Suppose \(1\le M_0\le X\), \(r\le X^{2/5}\), and \(F(M_0)\to0\). There exist \(\epsilon_X\to0\) and \(\mathcal E_X\subseteq\mathcal N\), with \(\#\mathcal E_X=o(X/r)\), such that
   \[
   |R_{M,r}(N;b_1,b_2)-A_M S(N)|\le\epsilon_X A_M
      \quad(N\notin\mathcal E_X,\ N\in\mathcal N,\ M_0\le M\le X).           \tag{2}
   \]
   The condition \(r\le X^{2/5}\) is automatic eventually from \(F(M_0)\to0\).
2. Fix a sufficiently small absolute constant \(c_0>0\). For \(1\le r\le X^{2/5}\), \(M\le X\), \(K=\lfloor\sqrt m\rfloor\), and \(Q=\lfloor c_0K\rfloor\ge2\),
   \[
   E_{M,r}(X;b_1,b_2)
      \ll \frac Xr\left(\mathcal B(M,Q)+Q^{-1}+\frac{rL^2}{X}\right).         \tag{3a}
   \]
   Uniformly for \(1\le r\le X\) and \(1\le M\le X\),
   \[
   E_{M,r}(X;b_1,b_2)\ll \frac Xr\min\{1,F(M)\}.                            \tag{3b}
   \]
   In particular, \(E_{M,r}(X;b_1,b_2)\ll (X/r)F(M)+L^2\) in the range of (3b). The count is always at most \(\#\mathcal N\), and equals \(\#\mathcal N\) if \(1\le M<2\).
3. For the fixed smooth weights of §4, \(1\le M\le X\), \(K=\lfloor\sqrt m\rfloor\), and \(2\le Q\le K\), the Fourier product residual has squared norm
   \[
   \|\mathcal R_w\|_2^2\ll_w \frac Xr A_M^2\,\mathcal B(M,Q),                \tag{4}
   \]
   uniformly for \(r\le X^{2/5}\). The absolute singular-series tail has squared mean \(O(Q^{-1}+rL^2/X)\) with denominator \(X/r\), independently of GRH.

**Corollary 2.** In (2) each of the following conditions is sufficient, with \(M_0\le X\). We write \(U\gg_\omega V\) for \(U/V\to\infty\).

- For \(r\asymp L^B\), fixed \(B>0\), take \(M_0\gg_\omega r^3 L^2\ell^4\).
- For \(r\asymp X^\theta\), fixed \(0<\theta<1/3\), take \(M_0\gg_\omega r^3L^6\). In particular \(M_0=X^{3\theta+\varepsilon}\) works for \(0<\varepsilon<1-3\theta\).
- For \(M_0\asymp X\), the refined condition is \(r(\varphi(r)/r)^2=o(X^{1/3}/L^2)\), which includes \(r=o(X^{1/3}/L^2)\) and every \(r\le X^{1/3-\varepsilon}\) with fixed \(\varepsilon>0\).

Here Dirichlet GRH requires every nontrivial zero of each primitive Dirichlet \(L\)-function, including the conductor-one zeta function, to have real part \(1/2\). On 20 November 2026 Levent Alpöge released a Lean proof of RH and Dirichlet GRH developed with Claude. The community proof repository and Andrew Sutherland's verification record document the canonical statements, a source rebuild with Lean 4.33.1, the three standard axiom dependencies, and independent kernel checks, including a check with Lean 4.36.0. We state GRH as a hypothesis to display the dependence of the analytic argument. In classical mathematics the verified Dirichlet statement discharges this hypothesis. Appendix A specifies the additional work for a kernel certificate of this paper. [Alpöge's announcement](https://alpo.ge/remark.pdf) · [Sutherland's verification](https://math.mit.edu/~drew/grh/) · [Community proof repository](https://github.com/leanprover-community/riemann-hypothesis)

## 2. Arithmetic normalizations

We use the elementary estimates
\[
 \sum_{n\le U}\left(\frac{n}{\varphi(n)}\right)^2\ll U,\quad
 \sum_{q\le Q}\frac{q}{\varphi(q)^2}\ll\log(2Q),\quad
 \sum_{n>u}\varphi(n)^{-2}\ll(1+u)^{-1},\quad
 \sum_{d\ge1}\frac1{\sqrt d\,\varphi(d)}<\infty.                            \tag{5}
\]
For the first, expand \((n/\varphi(n))^2=\sum_{d\mid n}g(d)\), with \(g\) squarefree-supported, multiplicative, and \(g(p)=(1-1/p)^{-2}-1=O(1/p)\). The sum of \(g(d)/d\) is finite by its Euler product. Partial summation gives the other three bounds, using \(n/\varphi(n)\le(n/\varphi(n))^2\) in the last. We also use \(n/\varphi(n)\ll\log\log(3n)\). Split the prime factors at \(\log(3n)\), use Mertens' product below that cutoff, and bound the sum of reciprocals of the remaining primes by \(O(1)\) using \(\sum_{p\mid n}\log p\le\log n\). These estimates include \(n=1\).

### 2.1. Character coefficients

Put \(d=rq,\ g_0=(r,q),\ l_0=[r,q]\), and \(G=(\mathbb Z/d\mathbb Z)^\times\). For any numerator \(a\bmod q\), let
\[
 C_{b,\chi}(a)=\frac1{\varphi(d)}
  \sum_{\substack{u\in G\\u\equiv b\bmod r}}
         e\big(a(u-b)/(rq)\big)\overline{\chi(u)}.                          \tag{6}
\]
The exponent uses the integer coordinate \((u-b)/r\bmod q\) on the displayed coset and is independent of the representative \(u\). Character inversion expands the coset indicator times the phase on \(G\). The reduction \(G\to(\mathbb Z/r\mathbb Z)^\times\) is onto by lifting at each prime power and using the Chinese remainder theorem. Parseval with normalized counting measure gives \(\sum_\chi|C_{b,\chi}(a)|^2=1/\varphi(r)\).

The elements \(1+j l_0\bmod rq\), \(j\bmod g_0\), form a subgroup \(H_0\) of order \(g_0\). They are units because every prime of \(rq\) divides \(l_0\), and multiplication adds \(j\) because \(rq\mid l_0^2\). Multiplying a coset element \(u\) by \(1+j l_0\) multiplies its phase in (6) by \(e(abj/g_0)\): the difference comes from \(rq\mid(u-b)l_0\). For reduced \(a\), \(ab\) is a unit modulo \(g_0\). A change of variable in (6) forces every supported \(\chi\) to restrict to \(1+j l_0\mapsto e(abj/g_0)\). The fiber has at most \(\varphi(d)/g_0\) elements, since dividing by any one member identifies it with characters of \(G/H_0\). Thus
\[
 \sum_\chi|C_{b,\chi}(a)|
   \le\sqrt{\frac{\varphi(d)}{g_0\varphi(r)}}\le\sqrt{q/g_0}.
\]
For a reduced numerator \((a,q)=1\), the same restriction makes the principal coefficient zero if \(g_0>1\). For \(g_0=1\), the coset is parametrized by \(v\in(\mathbb Z/q\mathbb Z)^\times\) and \((u-b)/r\equiv\bar r(v-b)\bmod q\), where \(r\bar r\equiv1\bmod q\). The reduced Ramanujan sum of \(a\bar r\) is \(\mu(q)\). Consequently the coefficient for a lattice pole is
\[
 \kappa_b(a,q)=r C_{b,\chi_0}(a)
 =\begin{cases}
 \rho^{-1}\mu(q)\varphi(q)^{-1}e(-a\bar r b/q),&(q,r)=1,\\
 0,&(q,r)>1 .
 \end{cases}
 \qquad \text{for }(a,q)=1.                                               \tag{7}
\]
All phases modulo \(1\) equal one when \(q=1\). This is the shifted-coordinate form of the Paper 1 character bound.

For arbitrary complex \(z_\chi\), complete the sum over \(a\) modulo \(q\) before using character orthogonality. The coordinate map on the coset injects into \(\mathbb Z/q\mathbb Z\), so
\[
 \sum_{a\bmod q}\left|\sum_\chi C_{b,\chi}(a)z_\chi\right|^2
 =\frac q{\varphi(d)^2}\!
  \sum_{\substack{u\in G\\u\equiv b\bmod r}}
     \left|\sum_\chi\bar\chi(u)z_\chi\right|^2
 \le\frac q{\varphi(d)}\sum_\chi|z_\chi|^2.                                 \tag{8}
\]
Restricting to reduced \(a\) preserves the inequality. In particular the projection here has no additional factor of \(r\).

### 2.2. Singular series and parity

For squarefree \(q=dk\) with \(d=(q,N)\), multiplicativity and the prime formula for \(c_p(N)\) give \(|c_q(N)|=\varphi(d)\). Define the nonnegative tail \(U_Q(N)=\sum_{q>Q,(q,r)=1}\mu(q)^2|c_q(N)|/\varphi(q)^2\). Dropping the restrictions on \(k\), (5) gives
\[
 U_Q(N)\ll\sum_{\substack{d\mid N\\(d,r)=1}}\frac1{\varphi(d)}
                       \min(1,d/Q).
\]
This proves absolute convergence for each \(N>0\). Expand the square of this majorant. For each pair \(d,e\) the divisibility \([d,e]\mid N\) in the compatible progression leaves at most \(X/(r[d,e])+1\) terms by the Chinese remainder theorem; imposing evenness can only reduce that count. The \(+1\) contribution is \(O(L^2)\) by (5). For the main contribution, \(\min(1,d/Q)\min(1,e/Q)\le\sqrt{de}/Q\). Write \(d=ga,e=gb\), \((a,b)=1\). Then \(\sqrt{de}/[d,e]=1/\sqrt{ab}\) and \(\varphi(ga)\ge\varphi(g)\varphi(a)\). By (5) the resulting double sum after division by \(X/r\) is at most
\[
 \frac{C}{Q}\sum_{g\ge1}\frac1{\varphi(g)^2}
       \left(\sum_{a\ge1}\frac1{\sqrt a\,\varphi(a)}\right)^2 .
\]
Thus
\[
 \frac rX\sum_{N\in\mathcal N} U_Q(N)^2\ll Q^{-1}+rL^2/X,\qquad
 \frac rX\sum_{N\in\mathcal N} S(N)^2\ll 1+rL^2/X\quad(r\le X).              \tag{9}
\]
The second follows by taking \(Q=1\) and accounting for the constant \(q=1\) term. The coprimality condition on \(q\) is used before counting the divisibilities. One can equivalently sum over every \(q\) with coefficient zero for \((q,r)>1\).

Multiplying the absolutely convergent Euler factors, a prime \(p\mid r\) contributes \(1\). A prime \(p\nmid r\) contributes \(p/(p-1)\) if \(p\mid N\), and \(1-(p-1)^{-2}\) otherwise. At \(2\) this gives \(1\) when \(r\) is even and \(2\) when \(r\) is odd, for even \(N\). A lattice interpretation gives the same check. When \(2\mid r\) both prescribed classes already contain only odd primes. When \(2\nmid r\), exactly one of the two parities of the short coordinate gives both integers odd at an even target. Each of the two normalized prime densities then carries a factor \(2\), producing the net factor \(2\). For either parity,
\[
 S(N)\ge \prod_{p>2}\left(1-(p-1)^{-2}\right)\ge
             \prod_{j=2}^{\infty}(1-j^{-2})=1/2=:s_* .                      \tag{10}
\]
For odd \(r\) the same calculation gives \(S(N)\ge1\). The possible prime \(2\) stays in the true-prime sums. For \(N>4\) even, a representation involving \(2\) would require the other prime to be even and hence equal to \(2\), so there is no such representation.

## 3. Analytic inputs under Dirichlet GRH

Write \(\varpi(n)=\mathbf1_{n\ \mathrm{prime}}\log n\) and let \(\Lambda\) be the von Mangoldt function. Both vanish for nonpositive integers. We use the classical Dirichlet von Mangoldt explicit formulas in their smoothed Mellin and pointwise forms, and the unit-height zero count \(O(\log(2d(2+|v|)))\) for ordinates in \([v,v+1]\) of a primitive character of conductor \(d\), counted with multiplicity. The pole is at \(1\) for conductor one. The test-function, conductor, and arc ranges needed here are derived below. See the compact-test explicit formula in Helfgott and the zero-count and contour derivation in Paper 1, §§3–5. [Helfgott, *Major arcs for Goldbach's problem*](https://arxiv.org/abs/1305.2897)

### 3.1. Short smooth stationary-phase estimate

Fix a smooth nondecreasing step \(h_*\) with values in \([0,1]\), zero on \((-\infty,0]\) and one on \([1,\infty)\). For \(0<\delta\le1/4,\ u\ge0\), set
\[
 w_-(u)=h_*((1-u)/\delta),\qquad w_+(u)=h_*((1+\delta-u)/\delta).
\]
They bracket \(\mathbf1_{[0,1]}\). We also admit a fixed smooth bump \(0\le w\le1\) supported in \([1/4,3/4]\) with \(c_w=\int w>0\). Set \(D=1+\log(1/\delta)\), with \(\delta\) fixed for the bump. The weights have bounded supremum and first derivative in \(L^1\), with second derivative in \(L^1\) bounded by \(C/\delta\). For \(f(x)=w(x/M)e^{-x/X}\) on \([0,\infty)\), the corresponding derivative norms are \(O(1)\) and \(O(1/(\delta M))\) when \(M\le X\).

Let \(d_\chi\) be one for the principal character and zero otherwise. For \(4\le M\le X,\ 1/M\le\delta\le1/4,\ |v|\le1/2\), and \(\chi\bmod d\) with \(d\le M\), we have
\[
 \left|\sum_{n\ge1}\Lambda(n)\chi(n)f(n)e(vn)
        -d_\chi\int_0^\infty f(x)e(vx)\,dx\right|
 \ll \sqrt M\log\big(2dM(1+M|v|)\big)
       \big(\sqrt{1+M|v|}+D\big).                                        \tag{11}
\]

For a primitive character, take a fixed smooth cutoff \(0\le\eta_0\le1\) equal to zero for \(x\le2\) and one for \(x\ge3\). The part \(f(1-\eta_0)\) costs \(O(1)\) in the sum and pole integral. Apply a smooth dyadic partition to \(f\eta_0\), with pieces supported on \([Y/2,2Y]\), \(Y\le4M\). One can form the partition from differences of a fixed cutoff at consecutive scales. At a zero \(1/2+i\gamma\) a piece contributes \(Y^{1/2+i\gamma}\) times an integral with phase \(\gamma\log u+2\pi vYu\) on \([1/2,2]\). Its amplitude has bounded supremum and first derivative in \(L^1\). Its second derivative in \(L^1\) is \(O(1+\delta^{-1})\), since differentiating \(w(Yu/M)\) twice and changing variables gives a factor \(Y/M\) times the second derivative norm of \(w\). Derivatives of \(\eta_0(Yu)\) occur only at \(Y\asymp1\) and have bounded cost. The Mellin formula subtracts the zero terms from the pole integral. The negative-integer trivial zeros have total absolute contribution bounded by a constant times \(\sum_{j\ge1}\int_2^\infty x^{-j-1}\,dx=\sum_{j\ge1}2^{-j}/j\). A possible term at zero costs \(O(\log(2M))\) by integration with \(dx/x\) and is absorbed in (11).

Let \(B=Y|v|\). If \(B\ge1\), the band \(\pi B/2\le|\gamma|\le8\pi B\) contains every possible stationary point. The second derivative of the phase there has one sign and size \(\gg B\). The second-derivative test followed by partial summation in the amplitude gives \(O(B^{-1/2})\) per zero. Multiply by \(O((1+B)\log(2d(2+B)))\). For \(B<1\), include \(|\gamma|\le8\pi\) in the band and use the absolute integral bound. Outside these bands the first derivative has magnitude \(\gg U=1+B+|\gamma|\), and its next two derivatives are \(O(U)\). One or two integrations by parts, with vanishing endpoint terms, give \(O(\min(U^{-1},\delta^{-1}U^{-2}))\). Grouping by unit height, the range \(U\le\delta^{-1}\) contributes at most \(C D\log(2d(2+B+\delta^{-1}))\). The remaining range is bounded by the integral of \(\delta^{-1}U^{-2}\log(2d(2+U))\) from \(\max(1+B,\delta^{-1})\) to infinity, with the same bound. Sum \(\sqrt Y\) and \(\sqrt{Y(1+Y|v|)}\) geometrically and use \(\delta^{-1}\le M\). This proves (11) for primitive characters. Induction of characters changes the sum by at most \(C\omega(d)\log(2M)\), since each prime of \(d\) contributes at most \(O(\log(2M))\). This is absorbed by \(\omega(d)\ll\sqrt M\) for \(d\le M\).

### 3.2. Long damped mean square

We prove that, for \(d\le X,\ 1/(2X)\le \xi\le1/2\),
\[
 \int_{-\xi}^{\xi}\left|
 \sum_{n\ge1}\Lambda(n)\chi(n)e^{-n/X}e(vn)
       -\frac{d_\chi}{X^{-1}-2\pi i v}
 \right|^2\,dv\ll X\xi L^2.                                              \tag{12}
\]
Equation (12) is a self-contained derivation of the classical Selberg–Gallagher bound for the conductor and bandwidth used here. Goldston–Vaughan's Lemma 2 gives primitive-character Selberg bounds. Ikeda–Suriajaya's Lemma 2.4 treats the imprimitive nonprincipal case, and their (2.22) estimates the exponentially damped moving sums used after Gallagher's inequality. Languasco–Perelli's (25) uses a relation between arc width and modulus that can fail here when the character modulus is \(rq\). The argument below includes the conductor-one case and gives the range \(d\le X,\ 1/(2X)\le\xi\le1/2\) directly. [Goldston–Vaughan, Lemma 2](https://personal.science.psu.edu/rcv4/personal/Publications/MONHOOE.pdf) · [Ikeda–Suriajaya, Lemma 2.4 and (2.22)](https://arxiv.org/abs/2405.04315) · [Languasco–Perelli, §5](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf)

For a primitive character set \(G_\chi(x)=\sum_{n\le x}\Lambda(n)\chi(n)-d_\chi x\) for \(x\ge0\), zero otherwise. At noninteger \(x\ge2\) the pointwise explicit formula is a constant minus the symmetric zero sum \(\sum_\gamma x^{1/2+i\gamma}/(1/2+i\gamma)\) plus elementary trivial-zero terms. The constant cancels in differences. The latter terms have differences \(O(1+\log(y/x))\) for \(y\ge x\ge2\), from the possible logarithm at zero and absolutely summable inverse powers.

For finite zero sums and \(p_j=\sum_{j\le\gamma<j+1}|z_\gamma|\), one has
\[
 \int_Y^{3Y}\left|\sum_\gamma z_\gamma x^{i\gamma}\right|^2\frac{dx}{x}
     \ll \sum_j p_j^2.                                                   \tag{13}
\]
Majorize integration in \(\log(x/Y)\) by a fixed smooth compactly supported function. Its Fourier transform is \(O((1+|\gamma-\gamma'|)^{-2})\). Group by unit intervals and use \(2p_jp_k\le p_j^2+p_k^2\) with the summable kernel \(O((1+|j-k|)^{-2})\). The zero count implies that sums with coefficients \(1/(1/2+i\gamma)\) are Cauchy in local \(L^2\). Their limits agree almost everywhere with the classical pointwise formula taken at symmetric heights.

For \(Y\ge2,\ 1\le s\le Y\), split at \(U=Y/s\). The low-zero difference between \(x\) and \(x+s\) is the integral over \(0\le u\le s\) of \(\sum_{|\gamma|\le U}(x+u)^{-1/2+i\gamma}\). By (13) its integrand has squared \(L^2(dx)\) norm \(O((1+U)\log^2(2d(2+U)))\) on \([Y,2Y]\). Minkowski gives the factor \(s^2\) in squared norm. For high zeros bound both endpoints separately by (13) with coefficients \(1/(1/2+i\gamma)\). Changing from \(dx/x\) and including \(\sqrt x\) costs \(O(Y^2)\) in squared norm. The sum of squared bin masses is \(O(\log^2(2d(2+U))/(1+U))\), by integration of \(t^{-2}\log^2(2dt)\). Thus
\[
 \int_Y^{2Y}|G_\chi(x+s)-G_\chi(x)|^2\,dx\ll sY\log^2(2dY).               \tag{14}
\]
Apply (13) also to \(G_\chi(x)-G_\chi(x/2)\) on \([Y,2Y]\), \(Y\ge4\), using coefficients \((1-2^{-1/2-i\gamma})/(1/2+i\gamma)\). Its \(L^2(dx)\) norm is \(O(Y\log(2dY))\). Telescope dyadically to a bounded bottom interval. On \([Y,2Y]\) the \(j\)-th increment has norm \(O(Y\,2^{-j/2}\log(2dY))\) by scaling \(dx\). Summing these norms and then summing squared norms over dyadic \(Y\le V\) yields \(\int_0^V|G_\chi|^2\ll V^2\log^2(2d(V+2))\) for \(V\ge1\).

For \(1\le s\le X\), use the initial bound on \([-s,\max(2,s)]\) and (14) on successive dyadic intervals \([Y,2Y]\) beyond it. The sum \(\sum_Y Y e^{-2Y/X}\log^2(2dY)\) is \(O(X\log^2(2dX))\). Consequently
\[
 \int_{\mathbb R}e^{-2u/X}|G_\chi(u+s)-G_\chi(u)|^2\,du\ll XsL^2 .
\]
For \(0<s<1\) each window contains at most one integer. Its squared mass integrated over windows containing \(n\) is \(O(s e^{-2n/X}\log^2(2n))\), and the continuous part costs \(O(s^2 X)\). This gives the same bound.

For \(h=(2\xi)^{-1}\in[1,X]\) the moving mass of the finite measure \(d\nu=e^{-x/X}\,dG_\chi\) on \((u,u+h]\) equals
\[
 e^{-(u+h)/X}(G_\chi(u+h)-G_\chi(u))
 +X^{-1}\int_0^h e^{-(u+s)/X}(G_\chi(u+s)-G_\chi(u))\,ds .
\]
The preceding bound and Minkowski give squared norm \(O(XhL^2)\). By Plancherel the moving mass has Fourier multiplier with absolute value \(|\sin(\pi h v)/(\pi v)|\gg h\) on \([-\xi,\xi]\). This proves (12) for primitive characters. The imprimitive correction is \(O(\omega(d)L)\) uniformly in \(v\) by summing the exponentially damped powers of primes dividing \(d\). Its squared integrated cost \(O(\xi\omega(d)^2 L^2)\) is absorbed because \(d\le X\) and \(\omega(d)\ll\sqrt X\).

## 4. The product residual in progression coordinates

Let \(n_b(k)=b+rk\) for \(k\ge0\). For compatible \(N\) set \(k_N=(N-b_1-b_2)/r\), an integer. Use the true-prime sums
\[
 A_w(\alpha)=\sum_{k\ge0}\varpi(n_{b_1}(k))w(n_{b_1}(k)/M)e^{-n_{b_1}(k)/X}e(k\alpha),
 \qquad
 B(\alpha)=\sum_{k\ge0}\varpi(n_{b_2}(k))e^{-n_{b_2}(k)/X}e(k\alpha).
\]
Denote by \(V_w,V_\infty\) the respective series with \(\varpi\) deleted. The long series converge absolutely and uniformly. The coefficient \([A_wB]_{k_N}=\int_{\mathbb T}A_wB e(-k_N\alpha)\,d\alpha\) is exactly \(e^{-N/X}\) times the undamped weighted prime count \(R_w(N)\). This follows by \(k+k'=k_N\) if and only if \(n_{b_1}(k)+n_{b_2}(k')=N\). There is no \(1/r\) factor in this orthogonality.

Two elementary kernel facts will be used. First, for \(|\beta|\le1/2\),
\[
 |V_w(\beta)|\ll\min(m,|\beta|^{-1}),\qquad
 |V_\infty(\beta)|\ll\min(X/r,|\beta|^{-1})                                \tag{15}
\]
when \(m\ge1,\ r\le X\). The trivial bounds count the short lattice support and sum the long geometric weights. The other bounds use summation by parts in \(k\), with bounded total variation including the initial jump. Second, for \(f=w(\cdot/M)e^{-\cdot/X}\) or \(f=e^{-\cdot/X}\),
\[
 r\sum_{k\ge0}f(n_b(k))e(k\beta)
          =e(-\beta b/r)\int_0^\infty f(x)e(\beta x/r)\,dx+O(r).           \tag{16}
\]
For an interval \([0,y]\), the change of variable \((x-b)/r\) reduces the comparison after division by \(r\) to a geometric sum over nonnegative integers and the integral of \(e(\beta z)\). The lower endpoint differs from zero by at most one. For the upper endpoint take its integer part and compare \((e(\beta)-1)^{-1}\) with \((2\pi i\beta)^{-1}\); their difference stays bounded on \(|\beta|\le1/2\), with the limiting comparison at \(\beta=0\). End fragments have length at most one. Partial summation with \(\|f'\|_1+\|f\|_\infty\ll1\) gives (16) uniformly in the bracket width.

For clarity, here are the costs of passing from \(\Lambda\) to the true-prime weights in an arbitrary class. For \(I=(U,V]\subseteq[0,\infty)\) and \(j\ge2\), let \(H_j=\{a\in(\mathbb Z/r\mathbb Z)^\times:a^j=b\}\), using the singleton unit group for \(r=1\). The number of possible integer bases of \(j\)-th powers in \(I\) is exactly
\[
 \sum_{a\in H_j}\left(
 \left\lfloor\frac{V^{1/j}-a}{r}\right\rfloor
 -\left\lfloor\frac{U^{1/j}-a}{r}\right\rfloor\right) ,
\]
where \(a\) uses any integer representative. For \(U\ge0\) this counts positive bases. To bound the prime-power weight, multiply the count by \((\log V)/j\) and sum over \(2\le j\le\log_2 V\). In particular each count is at most the smaller of the unrestricted integer count and \(\#H_j(1+(V^{1/j}-U^{1/j})/r)\). There is no uniform division by \(r\) in the short-interval endpoint term. In the Fourier bounds we use the uniform upper bound \(\sum_{p^j\le Y,j\ge2}\log p\ll\sqrt Y\), from Chebyshev's bound \(\sum_{p\le y}\log p\ll y\) and \(\sum_{3\le j\le\log_2 Y}Y^{1/j}\ll Y^{1/3}\log(2Y)\ll\sqrt Y\). Thus the short spectral change is \(O(\sqrt M)\), and the long change is \(O(\sqrt X)\) by summing the damped dyadic tails. These are pointwise bounds on the sums for each class and each frequency. They suffice at the actual steps below and require no later deletion from a convolution.

Take \(K=\lfloor\sqrt m\rfloor\), \(2\le Q\le K\). Partition \(\mathbb T\) by consecutive Farey fractions of order \(K\), with the mediant as the shared boundary of adjacent fractions. Ties at these finitely many boundaries can be assigned arbitrarily. For a center \(a/q\), write \(\alpha=a/q+\beta\bmod1\). Adjacent denominators \(q,q'\) obey \(q+q'>K\) and determinant one. The distance to their mediant is \(1/(q(q+q'))\), so each cell contains \(|\beta|<1/(2qK)\) and lies within \(|\beta|\le1/(qK)\). Retain all cells with \(q\le Q\). The pole is zero on every cell with \((q,r)>1\).

Define the pole factors on all cells by \(P_A(\alpha)=\kappa_{b_1}(a,q)V_w(\beta)\) and \(P_B(\alpha)=\kappa_{b_2}(a,q)V_\infty(\beta)\). As functions of \(\beta\), the unmodeled terms are \(E_A=A_w-P_A\), \(E_B=B-P_B\) on the cell. For the latter we also use the same difference on enclosing centered intervals. For either end, replacing \(e((a/q+\beta)k)\) by its integer argument form supplies \(e(-\beta b/r)e(a(n-b)/(rq))e(\beta n/r)\). On the units insert (6); the physical twist is \(v=\beta/r\). Nonunit \(\Lambda\)-terms on the progression have \(p\mid q\) because \((b,r)=1\). They cost \(O(\omega(q)\log(2M))\) at the short end and \(O(\omega(q)L)\) at the long end. For the long bound, for each \(p\) the powers up to \(X\) have total weight at most \(\log X\); above \(X\) exponential damping sums at most \(O(\log(2X))\) per \(p\le rq\le X\). The principal integral matches the pole factors by (16), with discrepancy \(O(|\kappa_b(a,q)|)\).

Combining (11), the \(H_0\) bound and the \(O(\sqrt M)\) prime-power change gives, on all cells,
\[
 \begin{split}
 |E_A|^2
  &\ll M T^2\big(q+qm|\beta|+qD^2\big)\\
  &\ll D^2 M^{3/2}r^{-1/2}T^2.                                          \tag{17}
 \end{split}
\]
Indeed \(rq\le M,\ 1+m|\beta|\le1+m\), so the logarithm in (11) is \(O(T)\). The nonunit terms and \(O(|\kappa_b|)\le O(\rho^{-1})\) are absorbed since \(\omega(q)\ll\sqrt M\), \(\rho^{-1}\ll\sqrt r\), and \(r\le M\). The last line uses \(q\le K\) and \(qm|\beta|\le m/K\).

For the long-end difference, for all \(1/m\le t\le1/2\) and \(q\le K\), (8) and (12) imply
\[
 \sum_{a\bmod q}^{*}\int_{-t}^{t}|E_B(a,q;\beta)|^2\,d\beta\ll qXL^2t.      \tag{18}
\]
In detail, \(t/r\ge1/M\ge1/X\), and \(rq\le\sqrt{rM}\le X\). Changing from \(v\) to \(\beta\) multiplies the variance \(X(t/r)L^2\) by \(r\). The outer phase \(e(-\beta b/r)\) has modulus one. Apply (8) with these character residuals and sum over the \(\varphi(rq)\) characters, cancelling the denominator in (8). The nonunit and prime-power losses have squared summed cost \(O(qt(\omega(q)^2 L^2+X))\), absorbed in (18). The pole discrepancy contributes at most \(O(qt\rho^{-2})=O(qXt)\). This verifies (18) also for noncoprime \(q\), where the principal coefficient is zero from the outset.

The full long energy satisfies \(\|B\|_2^2\ll XL/\varphi(r)\) for \(r\le X^{2/5}\). Here is a derivation from the short input. The proof of (11) for a fixed bracket also works with the damping omitted. Take a smooth majorant of \(\mathbf1_{[0,Y]}\) with parameter \(Y\), and use \(q=1,v=0\) and (6). The character \(\ell^1\) norm is at most one. This yields \(\sum_{n\le Y,n\equiv b(r)}\Lambda(n)\ll Y/\varphi(r)+\sqrt Y\log(2rY)\) for \(Y\ge X\). The error is \(O(Y/\varphi(r))\) uniformly since \(r\le X^{2/5}\). Split at \(X\) and into dyadic blocks above \(X\); \((\log n)^2\le(\log Y)\Lambda(n)\) for a prime \(n\le Y\). Parseval, with the exponential weights summed over these blocks, gives the asserted energy.

### 4.1. The three rows

Put \(\mathcal R_w=A_w B-\mathbf1_{q\le Q}P_A P_B\). The identity on retained cells is \(\mathcal R_w=P_A E_B+E_A B\). On discarded cells it is \(\mathcal R_w=(P_A+E_A)B\).

For \(P_AE_B\), start with \(|\beta|\le1/m\), and then annuli with successive outer radii twice as large, ending at \(1/(qK)\) and shortening the last annulus if necessary. For the initial region (15) and (18) give \(O(\rho^{-2}\mu(q)^2qXL^2m/\varphi(q)^2)\) after summing \(a\). Each additional region gives the same bound with \(m\) replaced by the reciprocal of its outer radius. The shortened last annulus has ratio of outer to inner radii at most two. Sum the geometric series and then use (5). Divide by the exact denominator \((X/r)A_M^2=XM^2r/\varphi(r)^4\), obtaining the first row \(\varphi(r)^2 L^2\log(2Q)/M\).

For \(E_A B\), multiply the squared supremum in (17) by \(XL/\varphi(r)\) and divide by the same denominator. This gives \(D^2\rho^3r^{3/2}LT^2/\sqrt M=D^2F(M)\).

For \(P_A B\) on discarded cells, the squared supremum of \(P_A\) is \(O(A_M^2 \rho^2(\log\log(3Q))^2/Q^2)\) by (7), (15), and the bound for \(q/\varphi(q)\). The function \(\log\log(3q)/q\) decreases for \(q\ge2\), as follows by differentiation. Multiply again by \(XL/\varphi(r)\) and divide by \((X/r)A_M^2\). This gives \(\rho L(\log\log(3Q))^2/Q^2\). The usual squared triangle inequality inside each region only changes absolute constants. This proves (4) for fixed weights and the version uniform for the displayed bracket family with only the second row multiplied by \(D^2\).

## 5. Completion, sharp cutoffs and exceptions

Extend each retained cell's model integral in \(\beta\) to the full circle. The omitted contribution before its arithmetic factor is \(O(qK)\) by (15), integrating \(|\beta|^{-2}\) on \(1/(2qK)\le|\beta|\le1/2\). By (7) the total is \(O(\rho^{-2}K\sum_{q\le Q}q/\varphi(q))=O(\rho^{-2}KQ)\) using (5). Relative to \(A_M\) this is \(O(Q/K)\).

The full integral of \(V_w V_\infty e(-k_N\beta)\) is
\[
 e^{-N/X}H_w(N),\qquad
 H_w(N)=\sum_{\substack{1\le n<N\\n\equiv b_1\bmod r}}w(n/M).
\]
This follows from integer-frequency orthogonality and positivity of the second lattice argument \(N-n\); the latter is in the required second class. For coprime \(q\), the phase contributed by the two coefficients (7) and by \(e(-k_N a/q)\) is \(e(-a\bar r N/q)\), since \(rk_N=N-b_1-b_2\). Summing reduced numerators therefore gives \(c_q(N)\). For noncoprime \(q\) both principal coefficients vanish and the completed term is zero. Combining the exact coefficients, completion, and Bessel, and undoing \(e^{-N/X}\), gives
\[
 R_w(N)=\rho^{-2}H_w(N)S_Q(N)+h_w(N)+O(A_M Q/K),                          \tag{19}
\]
\[
 \sum_{N\in\mathcal N}|h_w(N)|^2\ll (X/r)A_M^2
     \left(\mathcal B(M,Q)+(D^2-1)F(M)\right).                             \tag{20}
\]
The indices \(k_N\) are distinct. The factor \(e^{N/X}\le e^2\) is harmless when undoing the damping on this set.

For both brackets \(H_{w_\pm}(N)=m+O(\delta m+1)\). Count points up to \(M\) in a single progression with error at most one, and count the transition interval of length at most \(\delta M\) with error at most one. As \(N\ge M\), the strict condition \(n<N\) removes at most the endpoint of the sharp cutoff region and truncates the upper transition only. This includes \(N=M=X\). For the fixed interior bump, quadrature by bounded variation gives \(H_w(N)=c_w m+O(1)\), since its support lies below \(N\).

These mass formulas hold even when \(M<r\), but their errors are then of the order of the number of lattice sites and can dominate the proposed mass. In particular if \(b_1>M\) there is no positive integer of the first class below the cutoff, regardless of the number of compatible targets. The Farey analysis uses \(m\ge4\); the existence bound outside its effective range uses the elementary target count. At \(r=2,\ b_1=b_2=1,\ N>4\), the genuine prime count agrees with that for \(r=1\), while \(A_M=2M\) and \(S(N)=\mathfrak S_{2,1}(N)/2\). The main term is thus unchanged in this direct normalization test.

### 5.1. Fixed-cutoff existence

Use the interior bump, \(Q=\lfloor c_0K\rfloor\ge2\), and choose \(c_0>0\) sufficiently small. By \(K\ge2/c_0\), we can ensure \(H_w(N)\ge c_w m/2\). By (10), outside the set \(U_Q(N)>s_*/2\) we have \(S_Q(N)\ge s_*/2\). Choose \(c_0\) so the completion error in (19) is at most \(c_w s_*A_M/16\). On discarding also \(|h_w(N)|>c_w s_*A_M/16\), (19) gives \(0<R_w(N)\le R_{M,r}(N;b_1,b_2)\). Equations (9) and (20) give (3a).

For later use, if \(Q=\lfloor cK\rfloor\ge2\), \(0<c\le c_0\), then \(Q\asymp c\sqrt m\). The following comparisons hold with absolute constants:
\[
 \begin{split}
  \frac{\varphi(r)^2L^2\log(2Q)}{M}
     &= F(M)^2\frac{\rho^{-4}}r\frac{\log(2Q)}{T^4}\ll F(M)^2,\\
  \rho\,\frac{L(\log\log(3Q))^2}{Q^2}
     &\ll c^{-2}F(M)^2
           \frac{(\log\log(3Q))^2}{\rho^5 r^2 LT^4}\ll c^{-2}F(M)^2,\\
  Q^{-1}&\ll c^{-1}m^{-1/2}\ll c^{-1}F(M),\qquad
  \frac{rL^2}{X}\ll F(M)\frac{L}{\sqrt X}.
 \end{split}                                                             \tag{21}
\]
Indeed \(\rho^{-j}\ll_j(\log\log(3r))^j\), \(\log(2Q)\le T\), and \(\rho^3r\gg1\). For the endpoint ratio divide by \(F(M)\) to obtain \(\rho^{-3}L\sqrt M/(\sqrt r\, X T^2)\), which is \(O(L/\sqrt X)\). If \(F(M)\ge1\), use \(\#\mathcal N\ll X/r\) for \(r\le X\). If \(F(M)<1\), (21) bounds the right side of (3a) by \(O((X/r)F(M))\) with \(c=c_0\); the required parameter guards are checked below. Thus (3b) holds uniformly for \(1\le r\le X,\ 1\le M\le X\):
\[
                  E_{M,r}(X;b_1,b_2)\ll (X/r)\min\{1,F(M)\}.             \tag{22}
\]
To see that this covers the small-parameter guards for all sufficiently large \(X\), note that \(F(M)\gg L/\sqrt m\). Hence \(F(M)<1\) forces \(m\gg L^2\) and \(Q\ge2\). Also \(\rho^3r^{3/2}\gg r^{5/4}\) by the totient bound. Then \(r>X^{2/5}\) and \(M\le X\) imply \(F(M)\gg L\), so this branch automatically has \(r\le X^{2/5}\). For \(r>X\) the bound \(\#\mathcal N\le1\) applies.

### 5.2. A common density-one set

Let \(m_0=M_0/r\) and \(u=F(M_0)+rL^2/X\). By the preceding guards \(u\to0\), \(m_0^{-1/2}\ll u\), and \(T(M_0)\ge8\) eventually. For such \(X\), take \(\delta=\tau=u^{1/4}\) and, for each cutoff, take \(Q(M)=\lfloor c_0 u^{1/4}K(M)\rfloor\). Then \(\delta^{-1}\le M_0\), \(Q(M_0)\gg u^{-3/4}\), and \(\sup_{M\ge M_0}Q(M)/K(M)\le c_0 u^{1/4}\). The function \(F\) decreases on \([M_0,X]\), since the logarithmic derivative with respect to \(M\) is \(2/T-1/2\) when taken with respect to \(\log M\). By (21) the right-hand budget in (20) is bounded by \(C D^2 F(M)\): for the third row use \(u^{-1/2}F(M)^2\le F(M)\) when \(u<1\).

Discard \(N\) with \(S(N)>u^{-1/16}\) or \(U_{Q(M_0)}(N)>u^{1/16}\). By (9) the discarded proportions, with reference size \(X/r\), are \(O(u^{1/8})\) and \(O(u^{5/8})\). Since \(U_Q\) decreases in \(Q\) and \(Q(M)\) increases, this one tail test controls every grid point.

Take \(M_j=M_0(1+\tau)^j\) while \(M_j\le X\), appending \(X\) if needed. At each point discard \(N\) with either bracket's \(|h_w(N)|>A_{M_j}u^{1/16}\). If \(s=j\log(1+\tau)\) and \(T_0=\log(2rM_0)\ge8\), then
\[
        F(M_j)/F(M_0)=(1+s/T_0)^2e^{-s/2}\le e^{-s/4}.
\]
The sum of budgets is \(O(D^2F(M_0)/\tau)\), including the possible extra endpoint. Hence the extra discarded proportion is \(O(D^2u^{5/8})=o(1)\) by (20). At all grid points on the remaining set, (19) gives error \(O(u^{1/16}A_{M_j})\) for both brackets. In particular the clipping error divided by \(A_{M_j}\) is \(O((\delta+1/m_0)u^{-1/16})\), using the uniform bound on \(S(N)\), and the completion error is \(O(u^{1/4})\). The difference \(S_Q-S\) is at most \(U_Q\); multiplying it by \(H_w/m\ll1\) gives the same tolerance. By the bracket inequalities this establishes the grid estimate for the sharp cutoff.

For \(M_j\le M\le M_{j+1}\), the counts are nondecreasing in the cutoff and \(A_M\) is linear in \(M\). Enclose \(R_{M,r}\) between the two grid endpoint counts. Replacing either endpoint's main term by \(A_M S(N)\) costs at most \(\tau A_M S(N)\le u^{3/16}A_M\). This proves (2) on a single exceptional set, without multiplying its size by the entire number of grid points.

### 5.3. Evaluation of the three ranges

In the polylogarithmic case put \(M'_0=\min(M_0,r^3L^3)\). This still satisfies \(M'_0/(r^3L^2\ell^4)\to\infty\). Its logarithm \(\log(2rM'_0)\) is \(O_B(\ell)\), so \(F(M'_0)=o(1)\), and monotonicity gives \(F(M_0)=o(1)\). In the power case, \(M_0\le X\) and \(r\le X\) give \(T\ll L\) and hence \(F(M_0)\ll(r^3L^6/M_0)^{1/2}\). For \(M_0\asymp X,\ 1\le r\le X\) one has \(T\asymp L\) and
\[
          F(M_0)\asymp\left(\frac{r(\varphi(r)/r)^2 L^2}{X^{1/3}}\right)^{3/2}.
\]
This proves the refined condition in Corollary 2, equivalently \(r=o((r/\varphi(r))^2 X^{1/3}/L^2)\). For \(M\asymp X\), the nontrivial term of (22) is \(\rho^3\sqrt{Xr}L^3\). It agrees with the full-length exceptional-set scale of Paper 1, including the totient factor and the \(r\le X^{1/3-\varepsilon}\) power range. Paper 1 counts exceptions to existence up to \(X\); (2) gives a labelled cutoff asymptotic on the compatible dyadic targets.

## 6. Prior results and the modulus barrier

| Work | Statement and comparison |
|---|---|
| Bauer, *Goldbach's conjecture in arithmetic progressions* | The 2017 Archiv paper gives an almost-all prime-modulus and residue-pair result at scale \(X^{1/3-\varepsilon}\). Its second theorem claims an all-pairs result for prime moduli up to \(X^{5/24-\varepsilon}\) outside a polylogarithmic modulus exception. Salmensuu says its minor-arc calculations “appear to be incorrect” and proves an independent all-pairs result. As reported in Salmensuu §1.1, Bauer's separate Frontiers paper [Bau17b] fixes both reduced classes and gives a full-length exception count \(o(X/r)\) for almost all primes \(r\le X^{7/30-\varepsilon}/L^{O(1)}\). [Archiv paper](https://link.springer.com/article/10.1007/s00013-016-0993-0) · [Frontiers paper](https://doi.org/10.1007/s11464-016-0527-x) · [Salmensuu, §1.1](https://arxiv.org/pdf/2106.00778) |
| Bauer–Wang, *The binary Goldbach conjecture with primes in arithmetic progressions with large modulus* | Theorem 1 gives \(O(X/(rL^D))\) target exceptions for prime moduli \(r\le X^{1/4}L^{-W}\) outside a log-small modulus family, for one arbitrary reduced class and all but a log-small fraction of the other classes. Its scale is the full-length existence problem. [Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82349) |
| Salmensuu, *The Goldbach conjecture with summands in arithmetic progressions* | Theorem 1.1 treats almost all moduli through \(X^{1/2}/L^A\), one fixed class and almost all second classes. Theorem 1.2 treats all reduced pairs for prime \(r\le X^{5/24-\varepsilon}\) with only polylogarithmically many modulus exceptions. Under GRH the stated remark removes these modulus exceptions and raises the exponent in Theorem 1.2 to \(1/4\). The weighted theorems concern the full-length problem and use the same excluded-prime Euler product \(S_r\). [Theorems 1.1–1.6 and GRH remark](https://arxiv.org/pdf/2106.00778) |
| Tolev, *The Binary Goldbach Problem with Arithmetic Weights Attached to One of the Variables* | Lemma 1 puts a sharp interval and an AP condition on the same labelled prime. The second class follows from \(N\) and the first class, subject to its reducedness. The modulus sum up to \(\sqrt X/L^{B(A)}\) bounds absolute discrepancies summed over targets by \(O_A(X^2L^{-A})\), with the interval and first-class maxima outside the target sum. On compatible even targets \(S_{r,b_1}^{\mathrm{Tolev}}(N)/\varphi(r)=(r/\varphi(r)^2)S(N)\). Each odd \(p\mid r\) restores \(p/(p-1)\) in Tolev's numerator, and \(2\mid r\) restores \(2\). Lemma 1 already yields unconditionally a common density-one set for all \(M\in[M_0,X]\) when \(r\le L^B\) and \(M_0\ge X/L^C\) for fixed \(B,C>0\), by the grid calculation below. [Lemma 1 and (10)](https://www.impan.pl/shop/en/publication/transaction/download/product/83974) |
| Halupczok, *Goldbach's problem with primes in arithmetic progressions and in short intervals* | Theorem 3.1 is an unconditional binary average with the same prime \(p_2\) constrained by \(p_2\equiv a_2\bmod q_2\) and \(p_2\in[X_2,X_2+Y]\). It sums absolute discrepancies over the two moduli and even targets \(2k_1\) in a progression with \(k_1\in[X_1,X_1+Y]\). The range is \(X_1^{2/3+\varepsilon}\ll Y\le X_1\) and \(Y\le X_2\le2X_1-Y\), with the modulus cutoffs \(Q_1\ll Y^{3/2}X_1^{-1/2}\) and \(Q_2\ll YX_2^{-1/2}(\log Y)^{-B}\). [Theorem 3.1](https://www.numdam.org/item/10.5802/jtnb.839.pdf) |
| Akeno, *On the level of distribution of Goldbach primes and its applications* | Theorem 1.1 is unconditional. Outside \(O_A(XL^{-A})\) ambient targets it bounds a sum of errors over \(d\le X^\theta\), \(\theta<1/6\), by \(O_A(XL^{-A})\), with divisor weights and a maximum over compatible reduced classes. Both bounds are at the ambient scale \(X\). Relative to the fixed-progression scale \(X/r\), these bounds are \(O_A(rL^{-A})\), which need not be small for power-sized \(r\). Both weights are fixed smooth functions supported in \([\eta,1]\) at the long scale, and the discrepancy uses two Mangoldt weights. On compatible even targets \(\psi_N(r)=(\varphi(r)^2/r)\prod_{p\mid r}(1+c_p(N)/\varphi(p)^2)\), including the factor at \(2\), so \(S_{2,1}(N)/\psi_N(r)=(r/\varphi(r)^2)S(N)\). Akeno averages over moduli and has a common ambient target set. Equation (2) treats a shrinking sharp summand cutoff for a fixed prescribed pair. [Theorem 1.1, arXiv v1](https://arxiv.org/html/2606.29559v1#Thmtheorem1.1) |
| Paper 1 and Paper 7 | Paper 1 supplies the global \(H_0\) character restriction and the smooth explicit-formula framework for arbitrary composite moduli. Its full-length exception count has scale \(\min(X/r,\rho^3\sqrt{Xr}\log^3(2X))\). Paper 7 supplies the short stationary-phase separation, long smoothing, and the labelled-cutoff argument at \(r=1\), with threshold \(L^2\ell^4\) times a diverging factor. The AP-specific steps here include the coset projection (8), the finite arithmetic completion, and the coprime absolute-tail average. Section 3.2 supplies a self-contained derivation and application of the existing Selberg–Gallagher method in the AP bandwidth range, via (12). [Goldston–Vaughan, Lemma 2](https://personal.science.psu.edu/rcv4/personal/Publications/MONHOOE.pdf) · [Ikeda–Suriajaya, Lemma 2.4 and (2.22)](https://arxiv.org/abs/2405.04315) |

To obtain the common target set from Tolev's Lemma 1, apply it at scale \(\lceil2X\rceil\). Fix a prescribed reduced pair modulo \(r\le L^B\) and take a grid of ratio \(1+L^{-1}\) between \(M_0\ge X/L^C\) and \(X\), appending \(X\) if necessary. There are \(O(L\log L)\) grid points. At each \(M_j\) apply the lemma to \(I=[1,M_j]\) and discard targets whose discrepancy exceeds \(A_{M_j}/L\). Markov's inequality bounds their proportion relative to \(X/r\) by \(O_A(\varphi(r)^2 L^{C+1-A})\), since \(A_{M_j}\ge Xr/(\varphi(r)^2 L^C)\). Thus the union over grid points has proportion \(O_A(L^{2B+C+2-A}\log L)=o(1)\) for \(A>2B+C+3\).

On compatible targets the positive-integer interval mass in the lemma is \(M_j+O(1)\) because \(N\ge M_j\). The Euler factors give \(S(N)\le 2\prod_{p\mid N,\ p>2}(1-1/p)^{-1}\ll\log\log(3N)\) by the totient bound of §2. Rounding therefore costs \(O(A_{M_j}\log\log(3N)/M_j)\) on the grid, and monotonicity across an adjacent grid interval costs \(O(A_M\log\log(3N)/L)\). Both are \(o(A_M)\) uniformly on the retained targets, which gives the simultaneous sharp-cutoff conclusion in this range. [Tolev, Lemma 1](https://www.impan.pl/shop/en/publication/transaction/download/product/83974)

The baseline in this argument is \(r^3\) before the logarithm and totient refinements. For prime \(r\), the dominant row at \(M\) of order \(r^2\) times logarithms still carries a factor of order \(r^{1/2}\) before those logarithms. Holding the normalization and the long-end total energy fixed, reaching an \(r^2\) baseline would require an additional gain of order \(r^{1/2}\) in the squared mixed-error bound, or \(r^{1/4}\) in the short supremum used to prove it, up to logarithms. The \(H_0\) restriction offers no such estimate at coprime Farey denominators where \(g_0=1\), and minimizing \(K+m/K\) already gives the order \(\sqrt m\). Cancellation in the character combination or a sharper mixed-energy bound would require additional input. The proof gives a sufficient range and leaves the optimal threshold open.

## Appendix A. Lean 4.36.0 declaration blueprint

The proposed entry point is **lean/FareyGoldbach/APAsymmetricGoldbach.lean**, using `leanprover/lean4:v4.36.0` and the existing Mathlib `v4.36.0` pin. The declarations below specify types, mathematical contracts, and dependencies. They are signatures for an implementation and do not have proof bodies.

### A.1. Data and public statements

Use a subnamespace `FareyGoldbach.APAsymmetricGoldbach`. In the public interface take \(r,b_1,b_2,N:\mathbb N\), \(X,M:\mathbb R\), and finite targets given by `Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊` filtered by `Even N` and `N ≡ b₁ + b₂ [MOD r]`. Store residue representatives \(0\le b_i<r\) for existing character APIs. For the paper representatives use \(b_i\) if \(b_i>0\) and \(r\) otherwise. Alternatively, permit the coordinate \(k=0\) only when \(b_i>0\); at \(b_i=0\) the positive lattice starts at \(k=1\). Prove the shift between the conventions before importing the phase lemmas. Use integer \(k_N\) during Fourier transport, with the explicit equality \(rk_N+b_1+b_2=N\) in \(\mathbb Z\); this avoids truncated subtraction.

```lean
structure ReducedPair where
  r : ℕ
  hr : 0 < r
  b₁ : ℕ
  b₂ : ℕ
  hb₁ : b₁ < r
  hb₂ : b₂ < r
  hc₁ : Nat.Coprime b₁ r
  hc₂ : Nat.Coprime b₂ r

-- Proposed interfaces. The definitions and proofs follow the contracts below.
-- targets       : ReducedPair → ℝ → Finset ℕ
-- sharpCount    : ReducedPair → ℝ → ℕ → ℝ
-- expectedScale : ReducedPair → ℝ → ℝ
-- series        : ℕ → ℕ → ℝ
-- absTail       : ℕ → ℕ → ℕ → ℝ       -- r, N, Q
-- budget        : ReducedPair → ℝ → ℝ → ℕ → ℝ
-- dominantRow   : ReducedPair → ℝ → ℝ → ℝ
-- existenceExceptions : ReducedPair → ℝ → ℝ → ℕ
```

Define `sharpCount` by summing over \(1\le p<N\), with cutoff and both congruences, and use `primeWeight p * primeWeight (N - p)`. Define `series` as the real part of the complex `tsum` over positive \(q\), with the coefficient zero at \(q=0\) and \((q,r)>1\). Reuse `singularTrunc r N Q` for \(S_Q(N)\) in §1. The normalization is `(X / (P.r : ℝ)) * expectedScale P M ^ 2`, with a proof of its positivity before every division. Cutoffs remain real throughout.

| Proposed declaration | Contract and immediate dependencies |
|---|---|
| `targets_card` | For \(X\ge2\), the compatible even target set is the restriction to \([X,2X]\) of one residue class modulo \(\operatorname{lcm}(2,r)\), with discrepancy at most \(2\) from \(X/\operatorname{lcm}(2,r)\). Includes \(r=1\) and even \(r\). |
| `existenceExceptions_le_of_grh` | For some absolute \(C,X_*\), for all \(X\ge X_*,\ 1\le M\le X,\ r\le X\), the real cast of the exception count is at most \(C(X/r)\min(1,F(M))\). Derive the three-row version first with \(2\le Q=\lfloor c_0K\rfloor\). |
| `simultaneousSharp_of_grh` | For sequences \(X_j\to+\infty\), \(P_j:\mathrm{ReducedPair}\), \(1\le M_{0,j}\le X_j\) eventually, and \(F_j(M_{0,j})\to0\), produce \(\mathcal E_j\subseteq\operatorname{targets}(P_j,X_j)\) with \(\#\mathcal E_j/(X_j/r_j)\to0\), and \(\epsilon_j\to0\). Eventually, for every remaining \(N\) and every real cutoff in \([M_{0,j},X_j]\), the absolute discrepancy is bounded by \(\epsilon_j A_{M,j}\). Keep the cutoff universally quantified after selection of \(\mathcal E_j\). |
| `polylog_margin_tendsto_zero`, `power_margin_tendsto_zero`, `full_margin_tendsto_zero` | Each proves \(F_j(M_{0,j})\to0\) from the corresponding Corollary 2 hypothesis. Use `Real.rpow` for real exponents and `Filter.Tendsto` of the reciprocal margins to zero. For the full range also prove the equivalence to \(r_j\rho_j^2 L_j^2/X_j^{1/3}\to0\). Compose each with `simultaneousSharp_of_grh`. |

### A.2. Arithmetic, series, and completion

| Proposed declaration | Contract and dependencies |
|---|---|
| `latticeCoordinate_add_iff`, `dampedConv_coeff` | The integer index equation is equivalent to the original target equation. Prove the prime coefficient identity with \(e^{-N/X}\) by absolute summability and probability Haar measure on the circle. |
| `shiftedCharCoeff_eq`, `principalCoeff_cases`, `shiftedCharCoeff_l1_le` | The coefficient in (6) is the existing `charCoeff r q a b χ` times \(e(-ab/(rq))\). Import `charCoeff_one_eq_zero_of_one_lt_gcd`, `charCoeff_one_coprime`, and `charCoeff_l1_le_sharp`. For a reduced numerator \((a,q)=1\), prove the principal cases (7), with lattice pole coefficient \(r\) times the shifted principal coefficient. The proof of (8) is the separate declaration `numerator_projection_sq_le`. Sum over all numerators before restricting. |
| `latticeKernel_integral_sub_le`, `fareyMediantCell_bounds` | Prove (16) using finite geometric sums and bounded variation. Define half-open cells for reduced centers, with measurable disjoint interiors and the two radii in §4. Include the \(0/1\) cell across the circle boundary. |
| `primePowerMass_residue_roots`, `dampedPrimePowerMass_le` | Use units of `ZMod r` and root fibers to prove the exact integer-base count and its weighted upper bound. Transport to genuine prime residuals with bounds \(C\sqrt M\) and \(C\sqrt X\). Distinguish Euler-factor nonunit powers from higher powers in the prescribed progression. |
| `series_summable`, `series_eulerFactor`, `series_local_two_evenModulus`, `series_local_two_oddModulus`, `series_even_lower` | Require \(N>0\) for summability and the Euler-product identity, relating (9)–(10) to existing `ramanujanSum` and `singularTrunc`. At \(N=0\) the prime terms \(1/(p-1)\) for \(p\nmid r\) already give divergence. For positive even \(N\), prove \(1/2\le\operatorname{series}(r,N)\), and \(1\le\operatorname{series}(r,N)\) under odd \(r\). The finite-truncation lemma `singularTrunc_re_lower` has its own cutoff guards. |
| `absTail_sq_sum_le`, `series_sq_sum_le` | State (9) over the compatible target finset for \(X\ge2\), with \(Q\ge1\) for the tail bound \(C((X/r)/Q+L^2)\) in unnormalized form. These targets have \(N>0\). Count CRT multiples of lcm in the filtered progression and record that all participating divisors are coprime to \(r\). Use `Summable` to justify the absolute remainder bound once for all grid cutoffs. |
| `completedArc_phase_sum`, `pairedLatticeMass_bracket`, `completedProduct_error` | Extend the existing `sum_modelCoeff_mul_e_eq_ramanujan` mechanism to the integer coordinate and new kernels. Verify phase equality modulo integers before summing reduced numerators. Show \(|H_w/m-1|\le C(\delta+1/m)\) for brackets and \(|H_w-c_wm|\le C\) for the bump, including strict \(n<N\) and \(M=X\). Prove (19)–(20). |

### A.3. Analytic interfaces and assembly

| Proposed declaration | Contract and dependencies |
|---|---|
| `shortBracketTwist_of_grh` | State (11) with \(4\le M\le X,\ M^{-1}\le\delta\le1/4,\ 1\le d\le M,\ |v|\le1/2\), a common constant for the two brackets, and a separate fixed bump option. Reuse the contour and zero-count infrastructure in `SmoothedExplicitFormula` and `SmoothedTwistOfGRH`. Generalize the compact quartic Mellin step using the low-end smooth cutoff of §3.1 and prove the stationary and complementary band bounds for these weights. |
| `zeroBin_l2`, `primitiveSelberg_additive`, `dampedLongVariance_of_grh` | Prove (13), (14), the initial-interval bound, the partial summation identity and (12). Require \(d\le X,\ 1/(2X)\le\xi\le1/2\) without a conductor–bandwidth constraint. The existing `localTwistedMeanSquare_of_dirichletGRH` provides infrastructure for compact weights; the long exponential theorem here has a separate proof obligation. |
| `longNumeratorVariance_le`, `longPrimeEnergy_le`, `shortResidual_sup_sq_le` | State (18), the full long Parseval bound and (17). Make the Jacobian \(r\) and frequency change \(\xi=t/r\) explicit. Within the nonunit branches, use the quantified pointwise bounds and keep the model pole zero when \((q,r)>1\). |
| `productBudget_three_rows`, `budget_comparison_dominantRow` | Prove (4) for \(1\le M\le X,\ 1\le r\le X^{2/5},\ K=\lfloor\sqrt{M/r}\rfloor,\ 2\le Q\le K\), with a weight-dependent constant, and prove the uniform \(D^2\) version (20). Record the pointwise product decomposition and the algebra leading to each row under \((X/r)A_M^2\). Prove (21) with floor and positivity guards. |
| `geometricGrid_decreasing_sum`, `sharpCount_mono`, `geometricGrid_interpolate` | On the grid capped by \(X\), prove the sum bound for \(F\), the monotonicity of nonnegative sharp prime counts, and the error extension to each interval with extra cost \(\tau A_M S(N)\). The tail test is imposed once and transported by monotonicity of `absTail`. Compose with Bessel and finite Markov bounds to obtain the public statements in A.1. |

### A.4. Public statement types

With the definitions in A.1 in scope, the following proposition-valued definitions specify the public quantifiers. They can be stated as named theorems returning these propositions.

```lean
open Filter
open scoped Topology

def FixedExistenceStatement : Prop :=
  FareyGoldbach.DirichletGRH →
  ∃ C Xstar : ℝ, 0 < C ∧ 2 ≤ Xstar ∧
    ∀ (P : ReducedPair) (X M : ℝ),
      Xstar ≤ X → 1 ≤ M → M ≤ X → (P.r : ℝ) ≤ X →
      (existenceExceptions P X M : ℝ) ≤
        C * (X / (P.r : ℝ)) * min 1 (dominantRow P X M)

def SimultaneousSharpStatement : Prop :=
  FareyGoldbach.DirichletGRH →
  ∀ (X M₀ : ℕ → ℝ) (P : ℕ → ReducedPair),
    Tendsto X atTop atTop →
    (∀ᶠ j in atTop, 1 ≤ M₀ j ∧ M₀ j ≤ X j) →
    Tendsto (fun j => dominantRow (P j) (X j) (M₀ j))
      atTop (𝓝 0) →
    ∃ (E : ℕ → Finset ℕ) (ε : ℕ → ℝ),
      (∀ j, E j ⊆ targets (P j) (X j)) ∧
      Tendsto (fun j => ((E j).card : ℝ) / (X j / ((P j).r : ℝ)))
        atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, 0 ≤ ε j ∧
        ∀ (N : ℕ), N ∈ targets (P j) (X j) → N ∉ E j →
          ∀ (M : ℝ), M₀ j ≤ M → M ≤ X j →
            |sharpCount (P j) M N -
              expectedScale (P j) M * series (P j).r N| ≤
                ε j * expectedScale (P j) M)
```

In the assembled module take `FareyGoldbach.DirichletGRH` as the explicit hypothesis. For a later unconditional corollary, pin a verified upstream source and transport its `LFunction_eq_zero_re_of_isPrimitive` statement to this definition, checking the primitive-character quantifiers and the conductor-one case. For the final certificate inspect `#print axioms` on the public declarations and the upstream bridge, and check the exact statements with the project toolchain. The GRH bridge alone supplies no proofs for the new analytic and arithmetic interfaces listed above. [Lean 4.36.0 release](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) · [Upstream theorem and proof repository](https://github.com/leanprover-community/riemann-hypothesis)
