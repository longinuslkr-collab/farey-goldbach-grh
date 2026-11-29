# Asymmetric binary Goldbach with a logarithmically small prime

**Paper 7 · route-k · proof draft · 29 November 2026**

**Abstract.** We study the weighted number of representations of an even integer as a sum of two primes, with one specified prime bounded by \(M\). Assuming Dirichlet GRH, we prove the Hardy–Littlewood asymptotic on a single density-one set of targets in \([X,2X]\), simultaneously for all \(M\) above any lower cutoff diverging relative to \((\log X)^2(\log\log X)^4\). We give a uniform fixed-cutoff exceptional-set bound. We also prove two sufficient regions for prescribed output windows, one of which reaches windows just above \((\log X)^6\) with a partner cutoff at \(\sqrt X\) times explicit logarithmic factors. As a pointwise consequence, every sufficiently large odd target has a weighted ternary asymptotic with its first two primes restricted by \(H\) and \(M\). In the polylogarithmic range it suffices that \(H/((\log N)^6(\log\log N)^2)\to\infty\) and \(M/(\sqrt N\log N(\log\log N)^2)\to\infty\). A separate proof using classical zero-density methods gives the global asymptotic for \(M\ge X^{2/15+\varepsilon}\) without using Dirichlet GRH.

## 1. Notation and theorems

All logarithms are natural. Write \(L=\log X\), \(\ell=\log L\), \(e(t)=e^{2\pi it}\), and \(\mathbb T=\mathbb R/\mathbb Z\), with Haar mass one. We take \(X\) sufficiently large that \(\ell\ge2\). Sums over real intervals run over their integer points. Let \(\Lambda\) be the von Mangoldt function, \(\Lambda_{\mathbb P}(n)=\mathbf1_{n\text{ prime}}\log n\), and \(\Lambda_{\rm pp}=\Lambda-\Lambda_{\mathbb P}\). All three vanish on nonpositive integers. A convolution coefficient is \([F]_N=\int_{\mathbb T}F(\alpha)e(-N\alpha)\,d\alpha\). Put
\[
 R_M(N)=\sum_{\substack{p+p'=N\\p\le M}}(\log p)(\log p'),\quad
 c_q(N)=\sum_{a\bmod q}^{*}e(aN/q),\quad
 \mathfrak S_{\le Q}(N)=\sum_{q\le Q}\frac{\mu(q)^2c_q(N)}{\varphi(q)^2},
 \qquad \mathfrak S_2(N)=\mathfrak S_{\le\infty}(N).
\]
Here the star means reduced residues, including the unique class for \(q=1\). The summands in \(R_M\) are labelled, so that the cutoff is on the first coordinate even when \(M\) is large. Put
\[
 F_X(M)=\frac{L(\log(2M))^2}{\sqrt M},\quad
 \mathcal B_X(M;Q,D)=
 \frac{L^2\log(2Q)}M+D F_X(M)+\frac{L(\log\log(3Q))^2}{Q^2},
 \quad
 P_X(M)=\frac{L}{\sqrt M}+\frac{L\log(2M)}{\sqrt X}
                       +\frac{L\log(2M)\ell}{M}.
\]
The implicit constants in these estimates are independent of the cutoff and the window position unless a dependence is stated.

**Theorem 1 (global sharp cutoff). Assuming Dirichlet GRH.** Suppose \(M_0=M_0(X)\le X\) and \(M_0/(L^2\ell^4)\to\infty\).

(a) There are sets \(\mathcal E(X)\subseteq[X,2X]\cap 2\mathbb Z\) with \(|\mathcal E(X)|=o(X)\) and numbers \(\epsilon_X\to0\) such that
\[
 |R_M(N)-M\mathfrak S_2(N)|\le \epsilon_X M
 \quad(N\in[X,2X]\cap2\mathbb Z\setminus\mathcal E(X),\ M_0\le M\le X).
\]

(b) For every fixed \(C>4\), uniformly in \(L^2\ell^C\le M\le X\),
\[
 E_M(X):=\#\{N\in[X,2X]\cap2\mathbb Z:R_M(N)=0\}
 \ll_C X F_X(M).
\]

(c) For \(0<\eta\le1\), write
\[
 E_M(X;\eta)=\#\{N\in[X,2X]\cap2\mathbb Z:
                       |R_M(N)-M\mathfrak S_2(N)|>\eta M\}.
\]
Take \(L^2\le M\le X\), \(\delta=\min(1/8,c_1\eta/\ell)\), \(D=1+\log(1/\delta)\),
\[
 W=\sqrt M D/8,\qquad Q=\lfloor c_2\eta\sqrt M/D\rfloor ,
\]
where \(c_1,c_2>0\) are sufficiently small absolute constants. Provided \(M^{-1}\le\delta\), \(Q\ge2\), \(D=o(\sqrt M)\), and \(P_X(M)+M^{-1}\le c_3\eta\) for a sufficiently small absolute \(c_3>0\), we have
\[
 E_M(X;\eta)\ll X\left[
 \eta^{-2}\mathcal B_X(M;Q,D)
 +\eta^{-1}\left(\frac{\log(2Q)}Q+\frac LX\right)\right].
 \tag{T1c}
\]
In particular, for fixed \(\eta,C\) this gives \(E_M(X;\eta)\ll_{\eta,C}X F_X(M)(1+\log\ell)\) throughout the range of (b). For \(\eta\to0\) the displayed bound retains its \(\eta\)-dependence. For example, \(\eta=(\log\ell)^{-1}\) gives a vanishing error tolerance and \(o(X)\) exceptions uniformly when \(L^2\ell^C\le M\le X\), \(C>4\).

**Theorem 2 (prescribed output window). Assuming Dirichlet GRH.** Throughout this theorem take \(1\le H\le X\) and \(M\le X\). The conclusion in either of the following regions is
\[
 R_M(N)=M\mathfrak S_2(N)+o(M)
\]
for all but \(o(H)\) even \(N\in[X,X+H]\), uniformly in the position of the window in the stated scale.

(a) The short-end projection region is
\[
 \frac{H}{L^6}\longrightarrow\infty,\qquad
 \frac{M}{\sqrt X L\ell^{3/2}}\longrightarrow\infty .
 \tag{5}
\]

(b) For the direct long-end region suppose \(M\le X/4\). Put \(J=H+M\), \(D=1+2\log\ell\), \(W=\sqrt M D/8\), \(Q=\lfloor\sqrt M/(8D)\rfloor\). It suffices that \(M/L^2\to\infty\), \(H/L\to\infty\), and
\[
 \frac{XL^2\log(2Q)}{HM}
 +\frac{J}{H}\frac{L^2}{\log(2J)}
 \left(\frac{(\log(2M))^2 D}{\sqrt M}
             +\frac{(\log\log(3Q))^2}{Q^2}\right)\longrightarrow0 .
 \tag{4}
\]
For \(H=X^\theta\), \(1/2<\theta<1\), this gives \(M=X^{1-\theta+\varepsilon}\) for every sufficiently small fixed \(\varepsilon>0\).

(c) In particular, for \(H=X^\theta\), \(0<\theta<1\), a sufficient power region is \(M=X^m\), \(\min(1/2,1-\theta)<m\le1\).

The restriction \(H\le X\) fixes the dyadic scale and is needed in some form. The statement with no upper restriction on \(H\) is false. For example, if \(H=\exp(X^2)\) and \(M=X\), the number of possible targets is at most \(\pi(X)\pi(X+H)=o(H)\).

**Proposition 2.1 (prime-gap implication, unconditional).** If some \(N\in[Y+M,Y+M+H]\) has a representation \(N=p+p'\) with \(p,p'\) prime and \(p\le M\), then \([Y,Y+H+M]\) contains a prime. Consequently an eventual every-window assertion of this form with \(H=(\log Y)^{6+\varepsilon}\) and \(M=o(H)\) gives a maximal prime-gap bound \(O((\log Y)^{6+\varepsilon})\).

**Corollary 2.2 (pointwise ternary Goldbach with two restricted primes). Assuming Dirichlet GRH.** Let \(N\) run through odd integers, write \(L=\log N\), \(\ell=\log L\), \(K=\log(2H)\), and set
\[
 T_{H,M}(N)=
 \sum_{\substack{p_1+p_2+p_3=N\\p_1\le H,\ p_2\le M}}
  (\log p_1)(\log p_2)(\log p_3),\qquad
 \mathfrak S_3(N)=\sum_{q\ge1}\frac{\mu(q)c_q(N)}{\varphi(q)^3}.
\]
All three variables are labelled true primes. Let \(1\le H\le N/4\), \(M\le (N-H)/4\), and suppose
\[
 \frac{H}{L^6K^2}\longrightarrow\infty,\qquad
 \frac{M}{\sqrt N\,L\ell^{3/2}\sqrt K}\longrightarrow\infty .
 \tag{25}
\]
Then for every sufficiently large odd \(N\), with no exceptional targets,
\[
 T_{H,M}(N)=HM\mathfrak S_3(N)+o(HM).
 \tag{26}
\]
For \(\log(2H)\asymp\ell\) the conditions are \(H/(L^6\ell^2)\to\infty\) and \(M/(\sqrt N L\ell^2)\to\infty\). Formula (26) also holds throughout \((N-H)/4<M\le N-H\) under (25), using the large-\(M\) branch of §4.2 wherever needed. For \(M>N-H\), existence follows by monotonicity. A formula with main mass \(HM\) cannot in general be extrapolated beyond the unclipped range.

For the interval \(Y<p_2\le2Y\) with \(2Y\le N-H\), assume (25) with \(Y\) in place of \(M\). Then
\[
 T_{H,2Y}(N)-T_{H,Y}(N)=HY\mathfrak S_3(N)+o(HY).
 \tag{27}
\]
In the polylogarithmic \(H\) range, the second condition here is \(Y/(\sqrt N L\ell^2)\to\infty\).

**Theorem 3 (classical global comparison, unconditional).** For every fixed \(\varepsilon>0\) and \(X^{2/15+\varepsilon}\le M\le X\), all but \(o(X)\) even \(N\in[X,2X]\) satisfy \(R_M(N)=M\mathfrak S_2(N)+o(M)\). Both little-oh statements are uniform over the indicated fixed-cutoff family. This proof does not use Dirichlet GRH.

In Theorems 1–2 and Corollary 2.2, Dirichlet GRH means that all nontrivial zeros of \(L(s,\chi)\) for primitive Dirichlet characters, including conductor one, lie on \(\Re s=1/2\). We keep the hypothesis in the statements to identify the analytic input. Alpöge released a Lean proof of the corresponding RH and Dirichlet GRH statements on 20 November 2026. The Lean community and Sutherland's independent reports document checks of the formal statements, standard axiom dependencies and independent kernels. Composing the analytic theorems with the verified Dirichlet statement gives unconditional consequences. No assumption about pair correlation is used. Theorem 3 has a separate proof chain. [Alpöge's announcement](https://alpo.ge/remark.pdf) · [Sutherland's verification](https://math.mit.edu/~drew/grh/) · [Lean community proof repository](https://github.com/leanprover-community/riemann-hypothesis)

### 1.1. Arithmetic estimates used in every proof

For \(k\ge1\),
\[
 \left(\frac{k}{\varphi(k)}\right)^2=\sum_{d\mid k}g(d),\qquad
 g(p)=(1-1/p)^{-2}-1,\quad g(p^j)=0\ (j\ge2),
\]
where \(g\) is multiplicative and nonnegative. The Euler product of \(\sum g(d)/d\) converges because \(g(p)\ll1/p\). Summing over \(k\le U\) gives \(O(U)\) for the sum of \((k/\varphi(k))^2\). Partial summation therefore gives
\[
 \sum_{q\le Q}\frac{q}{\varphi(q)}\ll Q,\qquad
 \sum_{q\le Q}\frac{q}{\varphi(q)^2}+\sum_{q\le Q}\frac1{\varphi(q)}
       \ll\log(2Q),\quad
 \sum_{k>t}\frac1{\varphi(k)^2}\ll\frac1{1+t},\quad
 \sum_{d>t}\frac1{d\varphi(d)}\ll\frac1t\ (t\ge1).
 \tag{6}
\]
The prime product and Mertens' estimate also give \(q/\varphi(q)\ll\log\log(3q)\). Indeed, the primes dividing \(q\) up to \(\log(3q)\) are covered by the corresponding full Mertens product. For larger prime factors \(\sum_{p\mid q,\ p>\log(3q)}p^{-1}=O(1)\), by \(\sum_{p\mid q}\log p\le\log q\).

For squarefree \(q=dk\) with \(d=(q,N)\), one has \(|c_q(N)|=\varphi(d)\). This follows by multiplicativity from \(c_p(N)=p-1\) for \(p\mid N\) and \(-1\) otherwise. Dropping the restrictions on \(k\) in the absolute tail, (6) bounds it by
\[
 C\sum_{d\mid N}\frac1{\varphi(d)}\min(1,d/Q).
 \tag{7}
\]
This proves absolute convergence for each \(N>0\). Summing (7) over \(N\in I\subset[X,2X]\), where \(I\) has length \(H\), use at most \(H/d+1\) multiples of \(d\). For the \(H/d\) part with \(d\le Q\) the bound is \(CHQ^{-1}\sum_{d\le Q}1/\varphi(d)\). For \(d>Q\) it is \(CH\sum_{d>Q}1/(d\varphi(d))\). For the \(+1\) part it is \(C\sum_{d\le2X}1/\varphi(d)\). Consequently
\[
 \sum_{N\in I}\sum_{q>Q}\frac{\mu(q)^2|c_q(N)|}{\varphi(q)^2}
     \ll \frac{H\log(2Q)}{Q}+L .
 \tag{3}
\]

Absolute convergence and the prime factors yield
\[
 \mathfrak S_2(N)=
 \begin{cases}
 2\displaystyle\prod_{p>2}(1-(p-1)^{-2})
           \prod_{p\mid N,\ p>2}(p-1)/(p-2),&2\mid N,\\
 0,&2\nmid N .
 \end{cases}
 \tag{8}
\]
The even lower bound is a positive absolute constant \(s_*\). Splitting the factors at \(\log(3N)\) as above gives \(\mathfrak S_2(N)\ll\ell\) on \([X,2X]\). For its mean, expand the second product as \(\sum_{d\mid N}b(d)\), where \(b\) is nonnegative and squarefree-supported on odd integers and \(b(p)=1/(p-2)\). Then \(\sum b(d)/d<\infty\) and \(\sum_{d\le2X}b(d)\ll L\), the latter by Mertens' product. Hence \(\sum_{N\in I}\mathfrak S_2(N)\ll H+L\).

Deleting high prime powers from a coefficient of \(\Lambda*\Lambda\) with first coordinate at most \(2M\), and with bounded weights, costs \(O(MP_X(M))\) uniformly for \(N\in[X,2X]\). For the short endpoint, \(\sum_{n\le2M}\Lambda_{\rm pp}(n)\ll\sqrt M\) by Chebyshev's prime bound summed over exponents \(k\ge2\); the partner weight is \(O(L)\). For the long endpoint when \(M\le X/4\), the interval of partners has length \(O(M)\) and is in \([X/2,2X]\). The mean-value theorem applied to \(t^{1/k}\) bounds its integer \(k\)-th powers by \(O(MX^{1/k-1}+1)\); the weight at such a prime power is at most \(O(L/k)\). Summing \(2\le k\ll L\) gives \(O(L(M/\sqrt X+\ell))\): the \(k=2\) term bounds the leading power of \(X\), and the \(k\ge3\) length terms are \(O(MX^{-2/3}\ell)\). Multiply by \(\log(2M)\). For \(M>X/4\), the total high-power Mangoldt mass up to \(2X\) is \(O(\sqrt X)\), giving \(O(L\sqrt X)\). These bounds also apply to smooth coefficients whose supports are subsets of the same pair region. Any fixed enlargement of the small regime can instead use the large-\(M\) estimate above a fixed multiple of \(X\).

### 1.2. Fourier and character conventions

Set
\[
 C_\chi(a,q)=\frac1{\varphi(q)}\sum_{r\bmod q}^{*}
                   e(ar/q)\overline{\chi(r)},\qquad
 d_\chi=\mathbf1_{\chi=\chi_0}.
\]
On units \(e(an/q)=\sum_\chi C_\chi(a,q)\chi(n)\); for reduced \(a\), \(C_{\chi_0}(a,q)=\mu(q)/\varphi(q)\). Parseval on the unit group gives \(\sum_\chi|C_\chi(a,q)|^2=1\). Orthogonality in the numerator gives the separate identity
\[
 \sum_{a\bmod q}C_\chi(a,q)\overline{C_{\chi'}(a,q)}
       =\frac q{\varphi(q)}\mathbf1_{\chi=\chi'}.
 \tag{9}
\]
For the latter, sum \(e(a(r-s)/q)\) first and then use character orthogonality. The distinction between summing all numerators in (9) and retaining only reduced numerators in a bound is harmless by nonnegativity. Contributions of \((n,q)>1\) from \(\Lambda(n)\) are confined to powers of primes dividing \(q\). In a bounded short sum their total mass is \(O(\omega(q)\log(2M))\); in the exponential sum on scale \(U\) it is \(O(\omega(q)\log(2U))\), by summing a geometric tail after \(U\). The same estimates remove Euler factors when a character is induced.

For an absolutely summable sequence \(b_n\), \(t=1/(2h)>0\), Gallagher's inequality in the convention used here is
\[
 \int_{-t}^t\left|\sum_n b_n e(n\beta)\right|^2\,d\beta
 \ll h^{-2}\int_{\mathbb R}\left|\sum_{u<n\le u+h}b_n\right|^2\,du .
 \tag{24}
\]
Indeed the moving sum is convolution with a translated interval indicator, whose transform has modulus \(|\sin(\pi h\beta)/(\pi\beta)|\gg h\) on \([-t,t]\). Plancherel then proves the estimate, with limits from finite sequences where necessary. The principal and nonprincipal short-interval variance inputs used with this inequality are stated separately in §4.3.

## 2. The short-prime sum

In this section assume Dirichlet GRH. Fix \(M\ge4\) and \(M^{-1}\le\delta\le1/4\). Choose a nondecreasing smooth step \(\rho\) with values in \([0,1]\), zero on \((-\infty,0]\) and one on \([1,\infty)\). On \(u\ge0\) take
\[
 w_-(u)=\rho((1-u)/\delta),\qquad
 w_+(u)=\rho((1+\delta-u)/\delta).
\]
The value of \(w_+\) at \(u=1\) is one. Extend them smoothly across zero, with compact support on the negative half-axis. On the positive half-axis they bracket \(\mathbf1_{[0,1]}\), have \(\|w\|_\infty+\|w'\|_1\ll1\) and \(\|w''\|_1\ll\delta^{-1}\). The useful lower support restriction for \(w_-\) is the upper endpoint \(u=1\). No artificial lower support restriction is needed. A fixed smooth bump \(0\le w\le1\) supported in \([1/4,3/4]\) with positive integral satisfies the same estimates for a fixed \(\delta\).

Write \(f(x)=w(x/M)e^{-x/X}\) for \(x\ge0\) and \(M\le X\). Multiplication by the exponential leaves
\[
 \|f\|_\infty+\|f'\|_1\ll1,\qquad \|f''\|_1\ll(\delta M)^{-1}
\]
For the undamped choice \(f(x)=w(x/M)\), the same bounds hold without a relation to \(X\). Let \(A_w(\alpha)=\sum_{n\ge1}\Lambda(n)f(n)e(n\alpha)\), \(V_w(\beta)=\sum_{n\ge1}f(n)e(n\beta)\) and
\[
 E_w^{\rm short}(a/q+\beta)=A_w(a/q+\beta)-\frac{\mu(q)}{\varphi(q)}V_w(\beta)
\]
for reduced \(a/q\). For \(T=M|\beta|\), \(D=1+\log(1/\delta)\), \(q\le M\), \(|\beta|\le1/2\), and \(M\le X\) in the damped case, we claim
\[
 |E_w^{\rm short}(a/q+\beta)|
 \ll \sqrt{qM}\log(2qM(1+T))\bigl(\sqrt{1+T}+D\bigr)
                   +\omega(q)\log(2M).
 \tag{1}
\]

**Dyadic explicit formula.** Start with a smooth partition of unity on \(x>0\), with each piece supported on \(Y/2\le x\le2Y\), \(Y\) dyadic. The pieces can be formed from a smooth cutoff at \(x/Y\) by taking differences at successive dyadic scales. Treat \(x\le4\) directly; this changes the sum and its integral model by \(O(1)\). There are no nonzero pieces with \(Y>4M\). With \(x=Yu\) the compactly supported amplitude on \([1/2,2]\), including \(u^{-1/2}\), has supremum and first \(L^1\) derivative \(O(1)\). Its second \(L^1\) derivative is \(O(1+\delta^{-1})\). For the \(w''\) term this follows from the change of variable \(Yu/M\), which gives a factor \(Y/M\) in its \(L^1\) bound. The other terms have bounded \(L^1\) norm on the fixed support.

For a primitive character the smooth explicit formula on this piece has principal term \(d_\chi\int f(x)\kappa_Y(x)e(\beta x)\,dx\) and zero terms
\[
 -Y^{1/2+i\gamma}
 \int_{1/2}^{2} b_Y(u)\exp(i(\gamma\log u+2\pi\beta Yu))\,du .
\]
We use the Mellin explicit formula for a smooth test function supported away from zero and one. The nontrivial zeros contribute minus their Mellin transforms with multiplicity, and the pole at one for the principal character supplies the integral. The \(s=0\) trivial zero, when present for a primitive even nonprincipal character, contributes at most \(O(1)\) on each dyadic piece by integrating \(dx/x\) in absolute value. There are \(O(\log(2M))\) such pieces. The other trivial zeros are at negative integers and contribute \(O(1)\) in total, by bounded overlap and the integral of \(\sum_{j\ge1}x^{-j-1}\) over \(x\ge2\). Thus the total trivial-zero remainder is \(O(\log(2M))\), uniformly in \(\beta\). For example, at \(\beta=0\) the \(s=0\) residue for the primitive even quadratic character modulo \(5\) involves \(\int_2^\infty f(x)\,dx/x\asymp\log M\) for either bracket \(w_\pm\). After character Cauchy–Schwarz the remainder is \(O(\sqrt q\log(2M))\), absorbed in (1). The bounded bottom interval was treated above. Induced characters are obtained by subtracting powers of primes dividing \(q\), at total cost \(O(\omega(q)\log(2M))\) per character before averaging. We use the standard unit-height zero count \(O(\log(2q(2+|\gamma|)))\), with multiplicity. [Helfgott v4, §4.1, Lemma 4.1](https://arxiv.org/pdf/1305.2897v4#page=31)

**Stationary band.** Put \(T_Y=Y|\beta|\). When \(T_Y\ge1\), use a fixed enlarged band \(cT_Y\le|\gamma|\le C T_Y\) containing every stationary point on \([1/2,2]\). Its constants can be taken to be \(c=\pi/2\), \(C=8\pi\). The phase has second derivative \(-\gamma/u^2\), of one sign and magnitude \(\gg T_Y\). Second-derivative van der Corput and partial summation in the amplitude give \(O(T_Y^{-1/2})\), independently of \(\delta\). Multiply by the count \(O((1+T_Y)\log(2q(1+T_Y)))\). When \(T_Y<1\), put all \(|\gamma|\le 8\pi\) into this band and use the absolute integral estimate. Thus the band's total contribution is
\[
 O\bigl(\sqrt{Y(1+T_Y)}\log(2q(1+T_Y))\bigr).
\]

**Complementary band.** Outside that band, \(|\gamma/u+2\pi\beta Y|\gg1+T_Y+|\gamma|\) when \(T_Y\ge1\); the same bound holds for \(|\gamma|>8\pi\) when \(T_Y<1\). Derivatives of the phase of orders two and three are \(O(1+T_Y+|\gamma|)\). Integrate by parts with the reciprocal of the first derivative. The endpoint terms vanish because the dyadic amplitude is smooth and compactly supported. One application uses \(\|b_Y\|_\infty+\|b_Y'\|_1\), and two use this quantity and \(\|b_Y''\|_1\). The resulting estimate is
\[
 O\bigl(\min(U^{-1},\delta^{-1}U^{-2})\bigr),\qquad U=1+T_Y+|\gamma|.
\]
To sum it, group by unit height. For \(U\le\delta^{-1}\), comparison with a harmonic sum gives \(O(D\log(2q(T_Y+\delta^{-1}+2)))\). For \(U>\delta^{-1}\), compare with the integral of \(U^{-2}\log(2q(2+U))\), starting at \(\max(1+T_Y,\delta^{-1})\); multiplication by \(\delta^{-1}\) bounds this part by \(O(\log(2q(T_Y+\delta^{-1}+2)))\). This costs \(D\) only in the complementary band. Multiplication by \(\sqrt Y\) and dyadic summation are legitimate since
\[
 \sum_{Y\le4M}\sqrt Y\ll\sqrt M,\qquad
 \sum_{Y\le4M}\sqrt{Y(1+Y|\beta|)}\ll\sqrt{M(1+M|\beta|)} .
\]
The logarithms are bounded by \(C\log(2qM(1+T))\) because \(\delta^{-1}\le M\).

**Discrete model and character weights.** The difference between \(\sum_{1\le n\le y}e(n\beta)\) and \(\int_0^y e(\beta u)\,du\) is \(O(1)\), uniformly for \(|\beta|\le1/2\): for integer \(y\) compare the geometric-sum denominator with \(2\pi i\beta\), then bound the remaining fractional interval by one. Partial summation costs the bounded variation of \(f\). This permits the discrete \(V_w\) as the pole model. By (9) and character Parseval, \(\sum_\chi|C_\chi|\le\sqrt{\varphi(q)}\le\sqrt q\). The induced-character losses multiplied by \(\sqrt q\) are included in the first term of (1), since \(\omega(q)\ll\log(2q)\ll\sqrt M\) for \(q\le M\), and \(\log(2M)\) is bounded by the logarithm there. Add the actual nonunit loss from §1.2 outside the expansion. This proves (1).

We will also use the elementary discrete bound
\[
 |V_w(\beta)|\ll\min(M,\|\beta\|^{-1}).
 \tag{10}
\]
Here \(\|\beta\|\) is the distance to the nearest integer. The trivial bound is by support; one summation by parts uses the total variation, including the jump from zero to the first term at the lower endpoint. In particular, (10) does not assert quadratic decay at zero frequency away from the center.

## 3. The global theorem

### 3.1. The long-end estimate and the arcs

Use \(S_X(\alpha)=\sum_{n\ge1}\Lambda(n)e^{-n/X}e(n\alpha)\) and \(V_X(\beta)=\sum_{n\ge1}e^{-n/X}e(n\beta)\). The prime number theorem or Chebyshev's upper bound gives \(\|S_X\|_2^2\ll XL\) by summing \(\Lambda(n)^2\le(\log n)\Lambda(n)\) over dyadic blocks. The geometric formula gives
\[
 |V_X(\beta)|\ll\min(X,\|\beta\|^{-1}),\qquad
 V_X(\beta)=(X^{-1}-2\pi i\beta)^{-1}+O(1)\quad(|\beta|\le1/2).
 \tag{11}
\]
Denote the long residual at \(a/q+\beta\) by \(E_a(\beta)=S_X(a/q+\beta)-\mu(q)V_X(\beta)/\varphi(q)\). Equation (25) of Languasco–Perelli, §5, under Dirichlet GRH bounds the character residual against the continuous model \(d_\chi(X^{-1}-2\pi i\beta)^{-1}\) by \(O(XL^2t)\) in squared \(L^2([-t,t])\), for \(t=1/(qR)\), \(q\le R\le X\). Replacing it by \(d_\chi V_X\) costs \(O(t)\) in squared norm. If the parameter is taken integral, monotonicity by enclosing arcs and an absolute factor in the bound give the real-parameter version in the range used here. By (9) and §1.2, on reduced numerators
\[
 \sum_{a\bmod q}^{*}\int_{-t}^t |E_a(\beta)|^2\,d\beta
   \ll qXL^2t.
 \tag{12}
\]
In fact the character term is at most \((q/\varphi(q))\sum_\chi O(XL^2t)\). The remaining contribution is \(O(qt\omega(q)^2L^2)\), absorbed in (12). This is the smoothed GRH estimate in §5, independent of the paper's extra pair-correlation hypothesis elsewhere. [Languasco–Perelli §5, (25)](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf)

Let \(W=\sqrt M D/8\) and initially \(Q=\lfloor\sqrt M/(8D)\rfloor\), with the option to reduce \(Q\) by a fixed or tolerance-dependent factor. All choices below have \(2\le Q\le W<M/4\) and \(2WQ\le M/32\) for sufficiently large \(X\). The major arc at reduced \(a/q\), \(q\le Q\), is \(|\beta|\le W/(qM)\), centered at \(a/q\). Distinct reduced fractions have torus distance at least \(1/(qq')\); the sum of radii times \(qq'\) is \(W(q+q')/M<1\). The arcs are therefore disjoint. Their complement is the minor arc set. Dirichlet approximation with integer \(K_0=\lceil M/W\rceil\) gives on it a reduced approximation with
\[
 Q<q\le K_0,\qquad |\beta|\le \frac1{qK_0}\le\frac W{qM}.
\]
The strict lower bound on \(q\) follows directly from the definition of a major arc.

### 3.2. Calculation of the residual budget

On each major arc put \(A_{\rm main}=\mu(q)V_w/\varphi(q)\), \(S_{\rm main}=\mu(q)V_X/\varphi(q)\). Use the exact identity
\[
 A_wS_X-A_{\rm main}S_{\rm main}
        = A_{\rm main}E_a+E_w^{\rm short}S_X .
 \tag{13}
\]
For the first term start the frequency partition with \(|\beta|\le1/M\), then use annuli \(t/2<|\beta|\le t\) with successive \(t=2^j/M\), ending at the arc radius. Using an enclosing dyadic interval at the final step costs at most a factor of two. The parameters of (12) obey \(R=1/(qt)\le M/q\le X\) at the first step and \(R\ge M/(2W)\ge q\) at the last one. In Gallagher's variable \(h=1/(2t)\) this means \(h\gtrsim M/W\gg1\). By (10), the initial integral summed in \(a\) is \(O(qXL^2M/\varphi(q)^2)\); on an annulus it is \(O(qXL^2/(\varphi(q)^2 t))\). Sum the geometric progression, then use (6). This gives \(O(XM L^2\log(2Q))\) in squared norm.

For the second term, and for the short residual on minor arcs using the Dirichlet approximation, (1) yields
\[
 |E_w^{\rm short}|^2
 \ll M(\log(2M))^2\bigl(q+qM|\beta|+qD^2\bigr)
 \ll M^{3/2}D(\log(2M))^2 .
 \tag{14}
\]
To check the last inequality, use \(q\le M/W+1\ll\sqrt M/D\), \(qM|\beta|\le W\), and \(W=\sqrt M D/8\). The square of the nonunit error is smaller in this range. Multiply (14) by \(\|S_X\|_2^2\ll XL\). On the minor arcs, the pole part of \(A_w\) is bounded by \(CM/\varphi(q)\) and hence has squared supremum \(O(M^2(\log\log(3Q))^2/Q^2)\); use the decreasing envelope \(\log\log(3q)/q\) for \(q\ge2\). This bound too is multiplied by \(XL\). Combining both arcs gives
\[
 \frac{\|A_wS_X-\mathbf1_{\rm major}A_{\rm main}S_{\rm main}\|_2^2}{XM^2}
 \ll \frac{L^2\log(2Q)}M+
      \frac{L(\log(2M))^2D}{\sqrt M}+
      \frac{L(\log\log(3Q))^2}{Q^2}
 =\mathcal B_X(M;Q,D).
 \tag{2}
\]
This derivation uses no Vaughan bound.

### 3.3. Discrete completion and fixed-cutoff bounds

In each arc integral for coefficient \(N\), extend the \(\beta\)-integration to \(\mathbb T\). By (10) and (11), the absolute integral omitted for one model before its arithmetic coefficient is \(O(qM/W)\). Summing reduced numerators with the factor \(\mu(q)^2/\varphi(q)^2\) gives total \(O((M/W)\sum_{q\le Q}q/\varphi(q))=O(MQ/W)\). This applies to both brackets, including the upper bracket with its boundary at zero.

The completed integral is exactly
\[
 \int_{\mathbb T}V_w(\beta)V_X(\beta)e(-N\beta)\,d\beta
      =e^{-N/X}\sum_{1\le m<N}w(m/M),
\]
by orthogonality of integer frequencies. The long geometric series converges uniformly and the short sum is finite, justifying the exchange. The phase at \(a/q\) contributes \(c_q(-N)=c_q(N)\), hence the summed coefficient is \(e^{-N/X}\mathfrak S_{\le Q}(N)\sum_{1\le m<N}w(m/M)\). For \(N\ge M\), the two bracket masses both equal \(M+O(\delta M+1)\), including \(M=X=N\). The coefficients of the true damped product have the common factor \(e^{-N/X}\), so multiplying back costs only an absolute factor on \([X,2X]\).

Let \(U_w(N)\) be the undamped two-\(\Lambda\) coefficient with short weight \(w\). By (2), Bessel's inequality and completion,
\[
 U_w(N)=\mathfrak S_{\le Q}(N)\sum_{1\le m<N}w(m/M)+r_w(N)+O(MQ/W),
 \quad
 \sum_{X\le N\le2X}|r_w(N)|^2\ll XM^2\mathcal B_X(M;Q,D).
 \tag{15}
\]
For a fixed bump \(0\le w\le1\) of integral \(c_w>0\) supported in \([1/4,3/4]\), use fixed \(\delta,D\) and reduce \(Q/\sqrt M\) by a fixed factor so that the completion error is at most \(c_ws_*M/8\). The mass is \(c_w M+O(1)\), by bounded variation and interval quadrature. Except when the series tail exceeds \(s_*/4\) or \(|r_w|>c_ws_*M/8\), its completed main term dominates each error and the prime-power loss for large \(X\) in the range of Theorem 1(b). Positivity then holds for the genuine prime coefficient, which is bounded above by \(R_M\). The exceptional count from (3) and (15) is
\[
 O\left(X\mathcal B_X(M;Q,D)+X\frac{\log(2Q)}Q+L\right).
\]
Here \(Q\asymp\sqrt M\), \(D\) is fixed, \(L/\sqrt M\le1\), and all displayed rows are \(\ll X F_X(M)\) for \(L^2\ell^C\le M\le X\). This proves (b).

For (c), use both brackets, with the parameters in (T1c). The choices imply \((\delta+M^{-1})\mathfrak S_2(N)=O(\delta\ell+\ell/M)\) and \(Q/W\ll c_2\eta\). The assumptions also absorb \(\ell/M\), since it is bounded by \(P_X(M)\) for large \(X\). Use \(c_1,c_2,c_3\) small enough in terms of the absolute constants of (8), (15) and the prime-power deletion. Outside the sets where \(|r_{w_\pm}|>c\eta M\) or the series tail exceeds \(c\eta\), (15) puts each true-prime bracket within \(\eta M\) of \(M\mathfrak S_2(N)\), for an appropriately chosen absolute \(c\). Nonnegative coefficients imply the exact inequalities between the true-prime lower bracket, \(R_M\), and the upper bracket. Bessel and (3) bound the excluded sets by (T1c). For fixed \(\eta\), \(D\ll_\eta1+\log\ell\) and \(Q\asymp_\eta\sqrt M/D\). The subsidiary rows are absorbed into \(F_X(M)(1+\log\ell)\) throughout the stated range. Taking \(\eta=(\log\ell)^{-1}\) adds fixed powers of \(\log\ell\); at the lower endpoint \(\ell^{2-C/2}\) absorbs them. The deterministic constraints also hold uniformly there and at larger \(M\).

### 3.4. Simultaneous cutoffs on one density-one set

For (a), \(F_X(M_0)\to0\). To verify it without assuming \(\log M_0\asymp\ell\), use monotonicity of \(F_X\) for large \(M\) and replace \(M_0\) by \(\min(M_0,L^3)\). The replacement still diverges relative to \(L^2\ell^4\), and its logarithm is comparable to \(\ell\). Choose \(D\to\infty\) with \(D F_X(M_0)\to0\), \(D\le\sqrt\ell\), and set \(\delta=e^{1-D}\). Use the original \(Q(M)=\lfloor\sqrt M/(8D)\rfloor\). This choice has \(\delta^{-1}\le M_0\), \(Q(M_0)\to\infty\), and \(Q(M)/W(M)\ll D^{-2}\). The proof of (2) gives \(\mathcal B_X(M;Q(M),D)\ll D F_X(M)\), uniformly for \(M\ge M_0\). This follows immediately for the first row from \(L/\sqrt M\le1\), and for the last row from \(Q(M)\gg\sqrt M/D\), \(D/\sqrt M=o(1)\). The function \(P_X(M)\) has supremum \(o(1)\) on this range by its three explicit terms.

Pick \(u_X\to0\) dominating each of
\[
 D F_X(M_0),\quad \frac{\log(2Q(M_0))}{Q(M_0)}+\frac LX,\quad
 D^{-1},\quad \sqrt\delta,\quad M_0^{-1},\quad
 \sup_{M\ge M_0,\ M\le X}P_X(M).
\]
Here and below domination may be taken with constant one by defining \(u_X\) as their sum. Discard the \(O(Xu_X^{1/8})\) targets with \(\mathfrak S_2(N)>u_X^{-1/8}\) by §1.1. Discard targets on which the positive absolute series tail from \(q>Q(M_0)\) is above \(u_X^{1/8}\). By the proof of (3) there are \(O(Xu_X^{7/8})\) such targets. This one tail test covers every \(M\) because \(Q(M)\) is increasing.

Let \(\tau=u_X^{1/4}\) and use the grid \(M_j=M_0(1+\tau)^j\) until \(X\), appending \(X\) as the last point if necessary. At each grid point discard targets with either \(|r_{w_\pm}|>u_X^{1/8}M_j\). For \(v=\log(2M_0)\ge8\), \(s=j\log(1+\tau)\), their budgets obey
\[
 \frac{F_X(M_j)}{F_X(M_0)}=(1+s/v)^2e^{-s/2}\le e^{-s/4}.
\]
Summing the geometric series costs \(O(\tau^{-1})\), and the appended endpoint costs at most one more initial budget. By (15) the total proportion discarded by this grid is \(O(u_X^{-1/4}\tau^{-1} D F_X(M_0))=O(u_X^{1/2})\). At every remaining grid point, the coefficient error is \(O(u_X^{1/8}M_j)\). Indeed, on the retained set the clipping term is \(O((\delta+1/M_0)u_X^{-1/8}M_j)\), the completion is \(O(D^{-2}M_j)\), and the prime-power error is \(O(u_XM_j)\). For \(M_j\le M\le M_{j+1}\), nonnegativity gives \(R_{M_j}\le R_M\le R_{M_{j+1}}\). Subtract \(M\mathfrak S_2(N)\) and use \(M_{j+1}/M_j\le1+\tau\). The additional relative error is at most \(O(\tau u_X^{-1/8})=O(u_X^{1/8})\). This proves the asserted common exceptional set.

For fixed \(C>4\), one can instead take \(\delta=\ell^{-2}\) directly, since the loss from clipping is then \(O(M/\ell)\) by (8). If the lower endpoint is only a fixed multiple of \(L^2\ell^4\), even the row \(F_X(M)\) with bounded \(D\) stays at constant order. Its present upper bound does not give a vanishing exceptional proportion for a vanishing tolerance. The fixed-multiple endpoint is left open by these estimates.

## 4. Prescribed windows

### 4.1. A Fourier projection on a fixed interval of target exponents

Let \(I\) be a real interval of length \(h\ge2\). Suppose \(F\in L^2(\mathbb T)\) satisfies \(\int_B|F|^2\le U\) on all cells of a mesh of lengths comparable to \(1/h\). Then for \(G\in L^2(\mathbb T)\),
\[
 \sum_{N\in I}|[FG]_N|^2\ll h\,U\|G\|_2^2.
 \tag{16}
\]
To see this, for \(D(\alpha)=\sum_{N\in I}d_Ne(N\alpha)\) with \(\sum|d_N|^2=1\), modulate the first exponent to zero. The absolute value does not change, and after modulation \(\|D'\|_2\ll h\|D\|_2\). Summing the bound of a function by its mean plus total variation on each cell gives
\[
 \sum_B\sup_B|D|^2\ll h\|D\|_2^2+2\|D'\|_2\|D\|_2\ll h .
\]
Thus \(|\int FG\overline D|^2\le\|G\|_2^2\sum_B\sup_B|D|^2\int_B|F|^2\ll hU\|G\|_2^2\). Taking the dual norm proves (16). The integrals exist by Cauchy–Schwarz.

### 4.2. Short-end projection and the large-sieve reconstruction

Assume (5). Choose, for example, \(\omega_0=\min(\ell,\sqrt{H/L^6})\) and \(H_0=L^6\omega_0\). Partition \([X,X+H]\) into subintervals of length \(h\in[H_0,2H_0]\) for all sufficiently large \(X\). Take each subwindow half-open except the last one, which is the closed interval \([U,U+h]\) ending at \(X+H\). The estimates below apply on the closed interval \([U,U+h]\) for every subwindow. This is possible by taking \(\lfloor H/H_0\rfloor\) equal intervals. Denote a left endpoint by \(U\), so \(X\le U\le2X\). All the logarithms and analytic parameters with base \(U\) are uniformly comparable to those with base \(X\). In particular \(h\ll L^7\) and \(h\ll ML^{-3}\). Put \(Q_0=\lfloor\sqrt h\rfloor\).

Use the exponentially damped short sum \(A(\alpha)=\sum_{m\ge1}\Lambda(m)e^{-m/M}e(m\alpha)\) and \(V_M(\beta)=(e^{1/M-2\pi i\beta}-1)^{-1}\). Partition the circle at consecutive Farey mediants of order \(Q_0\). If \(a/q\) and \(a'/q'\) are adjacent, their mediant is at distance \(1/(q(q+q'))\) from \(a/q\). Since \(Q_0<q+q'\le2Q_0\), both radii of its cell are between \(1/(2qQ_0)\) and \(1/(qQ_0)\). Its length is \(\gg1/Q_0^2\). Set \(A_{\rm main}=\mu(q)V_M(\beta)/\varphi(q)\) in that cell, \(E_A=A-A_{\rm main}\). The LP estimate (25) at scale \(M\) has parameter \(R=Q_0\) with \(q\le Q_0\le M\). By character Cauchy–Schwarz and §1.2, the squared residual energy per cell is
\[
 \ll \varphi(q)M(\log(2M))^2/(qQ_0)+(\omega(q)\log(2M))^2/(qQ_0)
 \ll M(\log(2M))^2/Q_0 .
\]
Every cell of a \(1/h\)-mesh meets \(O(1)\) Farey cells. This gives \(U\) in (16); here the letter \(U\) in (16) denotes the energy bound rather than the left endpoint.

First let \(M\le U/4\). Set \(\delta=L^{-3}\), and choose a smooth \(v\) on the line equal to one on \([2\delta,1-2\delta]\), supported on \([\delta,1-\delta]\), and between zero and one. Use scaled fixed step profiles, so \(\|v'\|_1\ll1\) and \(\|v''\|_1\ll\delta^{-1}\). Write \(f(n)=v((U-n)/M)\) and
\[
 B(\alpha)=\sum_n\Lambda(n)f(n)e^{-(n-U)/M}e(n\alpha).
\]
Its support is a fixed interval of length \(O(M)\) at size \(\asymp X\). Brun–Titchmarsh at modulus one gives \(O(M/\log(2M))\) primes there. The power count of §1.1 with squared weights gives \(O(L^2(M/\sqrt X+1))\) squared mass for high prime powers, since \(\sum_{k\ge2}k^{-2}<\infty\). As \(\log(2M)\asymp L\), Parseval yields \(\|B\|_2^2\ll ML\). Formula (16) therefore gives
\[
 \frac1{hM^2}\sum_{N\in[U,U+h]}|[E_AB]_N|^2
 \ll \frac{L(\log(2M))^2}{Q_0}\ll\frac{L^3}{\sqrt h}=o(1).
 \tag{17}
\]
In every coefficient of \(AB\) the two exponential factors combine to \(e^{-(N-U)/M}\), which is bounded away from zero. After removing it, the supported pairs have \(1\le m\le M\), because \(h<\delta M\). The weight can differ from one only in two shoulders with a total of \(O(\delta M+h+1)\) candidate integers \(m\). Each pair of Mangoldt factors is at most \(CL^2\), so the error in replacing this smooth coefficient by the sharply truncated two-\(\Lambda\) coefficient is \(O((\delta M+h+1)L^2)=o(M)\) pointwise.

For the model part, complete the \(V_M B\) integral on each cell to the whole circle. If the two radii are \(\xi_\pm\asymp1/(qQ_0)\), one has on the omitted portions
\[
 \left|\int_{\mathbb T\setminus[-\xi_-,\xi_+]}V_M(\beta)e(-k\beta)\,d\beta\right|
 \ll \min\!\left(\log(2M),\frac{qQ_0}{1+|k|}\right).
 \tag{18}
\]
The logarithmic bound is the integral of \(\min(M,|\beta|^{-1})\). For \(k\ne0\), integrate by parts on each omitted interval and use \(|V_M'(\beta)|\ll|\beta|^{-2}\) there, as follows by differentiating the geometric expression. The endpoints and the derivative integral cost \(O(qQ_0/|k|)\). For \(k=0\), the same displayed bound holds up to an absolute constant by integrating \(1/|\beta|\) from the radii. Now take \(k=N-n\) for each long partner. The long coefficient has magnitude \(O(L)\), and each \(k\) occurs at most once and has \(|k|\ll M+h\). The harmonic sum in (18) costs \(O(qQ_0L^2)\) per numerator before the factor \(|\mu(q)|/\varphi(q)\). Sum this factor over reduced numerators and then over \(q\le Q_0\). The total completion error is \(O(Q_0^3L^2)\), which is \(o(M)\) because \(h\ll L^7\) and (5) holds.

By Fourier orthogonality the completed coefficient, after removing the common damping, is exactly
\[
 \sum_{q\le Q_0}\frac{\mu(q)}{\varphi(q)}
       \sum_{a\bmod q}^{*} e(-aN/q)
         \sum_n\Lambda(n)f(n)e(an/q).
 \tag{19}
\]
There is no \(n<N\) restriction left inside the sum, since \(n\le U-\delta M<N\) already. In particular the long discrepancy has fixed coefficients as \(N\) varies in the subwindow.

For a primitive \(\chi\), use the smooth explicit formula for \(\sum_n\Lambda(n)\chi(n)f(n)\) against the principal integral. After writing \(x=U-Mu\), its zero Mellin integrals satisfy
\[
 |\mathcal M f(1/2+i\gamma)|
 \ll \frac M{\sqrt X}\min\left(
 1,\frac{X}{M|\gamma|},\delta^{-1}\left(\frac{X}{M|\gamma|}\right)^2
                         \right).
 \tag{20}
\]
The trivial bound is the support length times \(x^{-1/2}\). The phase \(\gamma\log(U-Mu)\) has derivative of magnitude \(\asymp|\gamma|M/X\). Two integrations by parts are justified by the compact support and bound the derivative terms using \(\|v'\|_1,\|v''\|_1\). This proves the other two bounds in (20). The zero count per unit height is \(O(\log(2q(2+|\gamma|)))\). Summing below \(X/M\), from \(X/M\) to \(X/(\delta M)\), and above that last height, the zero sum costs \(O(\sqrt X L(1+\log(1/\delta)))=O(\sqrt X L\ell)\). The first sum has \(O((X/M)L)\) zeros, the second is the weighted harmonic sum with ratio \(\delta^{-1}\), and the last is bounded by integrating the squared reciprocal kernel against the logarithmic zero count. The trivial zeros and induced-char corrections are smaller by the bounds of §1.2 and the support at \(\asymp X\). Replacing the principal integral by \(J_f=\sum_n f(n)\) costs \(O(1)\), by bounded variation. Also \(J_f=M+O(\delta M+1)\).

Write the additive long discrepancy as
\[
 R_{qa}=\sum_n\Lambda(n)f(n)e(an/q)-\frac{\mu(q)}{\varphi(q)}J_f.
\]
By (9), \(\sum_a^*|R_{qa}|^2\ll qXL^2\ell^2\). The frequencies in (19) are separated by \(\gg Q_0^{-2}\) on the circle. The additive large sieve on a length-\(h\) interval for coefficients \(b_{qa}=\mu(q)R_{qa}/\varphi(q)\) gives
\[
 \sum_{N\in[U,U+h]}\left|
 \sum_{q\le Q_0}\sum_a^* b_{qa}e(-aN/q)\right|^2
 \ll (h+Q_0^2)\sum_{q,a}^*|b_{qa}|^2
 \ll hXL^2\ell^2\log(2Q_0)\ll hXL^2\ell^3 .
 \tag{21}
\]
Here the additive large sieve is used in the form for separated real frequencies and a consecutive block of integer sample times. The remaining term of (19) is \(J_f\mathfrak S_{\le Q_0}(N)\). The squared relative budget from (21) is \(XL^2\ell^3/M^2=o(1)\), by (5). Apply (3) on the subwindow, use \(\delta\mathfrak S_2(N)=o(1)\) from (8), and use §1.1 to delete prime powers. Together with (17) and the deterministic errors, this proves the subwindow conclusion.

If \(M>U/4\), take instead \(f(n)=\mathbf1_{\max(1,\lceil U-M\rceil)\le n\le U+h}\) with the same exponential in \(B\). Again \(\|B\|_2^2\ll ML\), now from Chebyshev on a fixed dyadic scale. The supported convolution differs from the sharp coefficient in at most \(O(h+1)\) terms at the short endpoint, costing \(O((h+1)L^2)=o(M)\). Completion still satisfies (18). After removing the common damping its exact coefficient is (19) with the inner sum now over \(n<N\). Replace this endpoint by \(n<U\) at cost \(O(Q_0(h+1)L)=o(M)\), since the sum of \(|\mu(q)|/\varphi(q)\) over the reduced numerators is at most one for each \(q\). The remaining integer interval has length \(M+O(1)\) because \(U\ge X\ge M\). The usual Dirichlet GRH prefix estimate \(O(\sqrt X L^2)\) for each character, used at its two ends, gives a numerator \(L^2\) error \(O(qXL^4)\) by (9). Cauchy–Schwarz over the \(\varphi(q)\) numerators and (6) bound the sum of the absolute arithmetic contributions over \(q\le Q_0\) by \(O(\sqrt X L^2 Q_0)=o(M)\). This closes the large-\(M\) branch without a moving coefficient in the large sieve.

All bounds are uniform in \(U\in[X,2X]\). For example, the contribution of a nonnegative normalized squared-error budget \(b_X\to0\) can be removed at tolerance \(b_X^{1/4}\), losing \(O(hb_X^{1/2})\) targets. Likewise for (3) take the square root of its average bound. The final right endpoint \(X+H\) is included in the last subwindow's closed estimates. The uniform \(o(h)\) exceptional bounds on these closed intervals sum to \(o(H)\). This proves Theorem 2(a). [LP §5, (25)](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf) · [Helfgott v4, §4.1, Lemma 4.1](https://arxiv.org/pdf/1305.2897v4#page=31)

**Proof of Corollary 2.2.** Fix an odd \(N\), set \(X=N-H\), and use \(L=\log N\) in this proof. Since \(3N/4\le X\le N\), all bounds of §4.2 at scale \(X\) may use \(N,L,\ell\) in their upper estimates with absolute changes in constants. The output integer \(n=N-p_1\) is even for odd \(p_1\), and lies in \(I=[X,N]\subset[X,2X]\). If \(p_1=2\), the remaining sum \(p_2+p_3=N-2\) is odd, so exactly one of \(p_2,p_3\) equals 2. There are at most two ordered pairs. Their contribution is \(O(L\log(2M))=o(HM)\) in (25), and is zero if \(2>H\).

First we give the squared tail bound needed to use the entire reflected prime sequence. For \(1\le V\) and any interval \(I'\subset[X,2X]\) of length \(s\ge1\),
\[
 \left(\frac1s\sum_{n\in I'}
       \left|\mathfrak S_2(n)-\mathfrak S_{\le V}(n)\right|^2\right)^{1/2}
 \ll V^{-1/2}+\frac{L}{\sqrt s}.
 \tag{28}
\]
The divisor formula \(c_q(n)=\sum_{d\mid(q,n)}d\,\mu(q/d)\) follows by using Möbius inversion to impose coprimality in the finite Fourier sum. In particular, when \(\mu(q)^2=1\), put \(d=(q,n)\), \(k=q/d\), and use \(|c_q(n)|=\varphi(d)\). The tail estimate for \(\varphi(k)^{-2}\) in (6) then gives the nonnegative upper bound (7) with \(Q=V\). Take the normalized \(\ell^2\) norm and apply Minkowski to its finite divisor sum over \(d\le2X\). The norm of \(\mathbf1_{d\mid n}\) is at most \((d^{-1}+s^{-1})^{1/2}\le d^{-1/2}+s^{-1/2}\). With \(a(d)=(d/\varphi(d))^2\) and \(\sum_{d\le t}a(d)\ll t\), the \(d^{-1/2}\) portion is
\[
 \ll V^{-1}\sum_{d\le V} a(d)d^{-1/2}
         +\sum_{d>V}a(d)d^{-3/2}\ll V^{-1/2}.
\]
The other portion is at most \(s^{-1/2}\sum_{d\le2X}a(d)/d\ll L/\sqrt s\), by partial summation. This proves (28), including for intervals meeting the end of a partition.

We next retain the budget of §4.2 before any exceptions are removed. Put \(r=H/(L^6K^2)\), choose \(\omega_0=\min(\ell,\sqrt r)\), and put \(h_*=L^6 K^2\omega_0\). Then \(\omega_0\to\infty\), \(h_*\le H\) for large \(N\), and \(h_*\ll L^8\ell\). Partition \(I\) into \(\lfloor H/h_*\rfloor\) equal intervals of length \(h\in[h_*,2h_*]\), with \(Q_0=\lfloor\sqrt h\rfloor\) in each. For upper bounds on squared sums we may include both endpoints of each subwindow, so that no individual target is lost. In particular, \(h\asymp\min(H,L^6K^2\omega_0)\), \(h\ll ML^{-3}\), \(Q_0\ll L^4\sqrt\ell\), and \(q\le Q_0\le M\) throughout. The last two scale comparisons with \(M\) use (25). Thus all cell, smoothing, and completion steps of §4.2 apply. Their estimates depend on the subwindow length \(h\) and \(Q_0\), with the displayed dependence in (17) and (21), and apply here with \(h\ll L^8\ell\) as well as with the shorter choice used for Theorem 2(a). Specifically \(Q_0^3L^2/M\) times any fixed power of \(L\) tends to zero.

For a subwindow \(I'\) with left endpoint \(U\) and \(M\le U/4\), let \(\delta=L^{-3}\). After removing the common damping, the squared error in (17), normalized by \(hM^2\), is \(O(L^3/\sqrt h)\). The arithmetic discrepancy of the completed model has normalized squared error \(O(NL^2\ell^3/M^2)\) by (21), since \(\log(2Q_0)\ll\ell\). Its main term is \(J_f\mathfrak S_{\le Q_0}(n)\) with \(J_f=M+O(\delta M+1)\). Write \(J_f\mathfrak S_{\le Q_0}-M\mathfrak S_2=J_f(\mathfrak S_{\le Q_0}-\mathfrak S_2)+(J_f-M)\mathfrak S_2\), and use (28) and (8) respectively. The shoulder in the sharp cutoff, the completion in (18), and the prime-power removal of §1.1 contribute pointwise. Combining the estimates before taking any exceptional set gives
\[
 \begin{split}
 \mathcal E_{I'}&:=\frac1{hM^2}
       \sum_{\substack{n\in I'\\2\mid n}}
       |R_M(n)-M\mathfrak S_2(n)|^2\\
 &\ll \frac{L^3}{\sqrt h}+\frac{NL^2\ell^3}{M^2}
           +Q_0^{-1}+\frac{L^2}{h}\\
 &\quad+\left[
   \big(\delta+(h+1)/M\big)L^2+\frac{Q_0^3L^2}{M}
        +(\delta+1/M)\ell+P_X(M)\right]^2 .
 \end{split}
 \tag{29}
\]
The factor \(e^{(n-U)/M}\) used to undo the damping is bounded by \(e^{h/M}\). The least length in the partition makes \(K L^3/\sqrt h\ll\omega_0^{-1/2}\), and the second term times \(K\) tends to zero by (25). The terms \(K/Q_0+KL^2/h\) tend to zero by \(h\ge h_*\). In the bracket of (29) the smoothing term \(\delta L^2=L^{-1}\) is \(o(K^{-1/2})\) since \(K\ll L\). The other terms are \(o(K^{-1/2})\) by \(M\gg\sqrt N\), \(h,Q_0\) polylogarithmic, the displayed formula for \(P_X(M)\) in §1, and \(\ell L^{-3}=o(K^{-1/2})\).

If \(U/4<M\le X\), use the sharp long interval of §4.2. Here \(M\asymp N\) and \(M\le U\). The same first row in (29) from (17) remains valid. For the analogue of the second row's long arithmetic discrepancy, the deterministic bound from the GRH prefixes is \(O(\sqrt N L^2Q_0)\) before division by \(M\). The change of the sharp support costs \(O((h+1)L^2)\), and fixing the moving endpoint costs \(O(Q_0(h+1)L)\). After dividing by \(M\), these three bounds and the completion and power deletion are \(o(K^{-1/2})\). The discrete model interval has mass \(M+O(1)\), and (28) still treats its truncated series. Thus \(K\mathcal E_{I'}=o(1)\) also in this branch, uniformly in \(U\). Both branches give, by summing the nonnegative errors over the partition,
\[
 \mathcal E=\frac1{HM^2}\sum_{\substack{n\in I\\2\mid n}}
       |R_M(n)-M\mathfrak S_2(n)|^2,\qquad K\mathcal E=o(1).
 \tag{30}
\]
For \(M>X\), monotonicity of \(T_{H,M}\) and (26) at \(M=X\) give existence. The allowable length of the second coordinate for fixed \(p_1\) is at most \(\min(M,N-p_1)\); this is the boundary issue for the main term with \(M>X\).

By Chebyshev's bound for the prime Chebyshev function,
\(\sum_{p\le H}(\log p)^2\le(\log H)\sum_{p\le H}\log p\ll HK\).
The map \(p\mapsto N-p\) is injective on the odd primes. Consequently
\[
 \left|\sum_{\substack{p\le H\\p\ {\rm odd}}}(\log p)
       \big(R_M(N-p)-M\mathfrak S_2(N-p)\big)\right|
 \ll HM\sqrt{K\mathcal E}=o(HM).
 \tag{31}
\]
The factor \(K^{1/2}\) is required here because the average over output integers is then tested against the log-weighted prime subsequence.

It remains to compute \(A=\sum_{p\le H,\ p\ {\rm odd}}(\log p)\mathfrak S_2(N-p)\). Use a new denominator \(Q=\lceil K^2\rceil\), independent of \(Q_0\). The former is for averaging over outer primes and the latter for (29). By (28) on \(I\) and the same Cauchy–Schwarz argument,
\[
 A=\sum_{q\le Q}\frac{\mu(q)^2}{\varphi(q)^2}
       \sum_{\substack{p\le H\\p\ {\rm odd}}}(\log p)c_q(N-p)
    +O\!\left(H\sqrt K\left(Q^{-1/2}+L/\sqrt H\right)\right).
\]
The error is \(o(H)\) by (25). For \(q\le Q\), the standard GRH prefix estimate is
\(\sum_{n\le H}\Lambda(n)\chi(n)=d_\chi H+O(\sqrt H\log^2(2qH))\), with \(d_\chi\) as in §1.2. Character orthogonality for a reduced residue \(b\) gives
\[
 \sum_{\substack{p\le H,\ p\ {\rm odd}\\p\equiv b\bmod q}}\log p
    =\frac H{\varphi(q)}+O(\sqrt H\,K^2).
\]
Indeed \(\log(2qH)\ll K\) in this range, the prime powers contribute \(O(\sqrt H)\) by the Chebyshev bound in §1.1, and omission of 2 costs \(O(1)\). The total error from these reduced progressions after weighting the \(q\)-sum is \(O(Q\sqrt H\,K^2)\), since \(|c_q(u)|\le\varphi(q)\) and there are \(\varphi(q)\) reduced residues. The odd primes that divide \(q\) contribute at most \(O(\log q/\varphi(q))\) for each \(q\), giving \(O(\log^2(2Q))\) by (6). Both errors are \(o(H)\) as \(H\to\infty\), since \(Q\asymp(\log(2H))^2\).

The required complete shift identity is
\[
 \sum_{b\bmod q}^{*}c_q(N-b)
 =\sum_{a\bmod q}^{*}e(aN/q)\sum_{b\bmod q}^{*}e(-ab/q)
 =\mu(q)c_q(N).
 \tag{32}
\]
The inner sum equals \(c_q(-a)=\mu(q)\) for a reduced \(a\), including the convention at \(q=1\). Since \(\mu(q)^3=\mu(q)\), the weighted main term is \(H\sum_{q\le Q}\mu(q)c_q(N)/\varphi(q)^3\). The omitted ternary tail is \(O(H/Q)\) uniformly in \(N\), by \(|c_q(N)|\le\varphi(q)\) and (6). Thus \(A=H\mathfrak S_3(N)+o(H)\). Combining this evaluation with (31) and the case \(p_1=2\) proves (26). Absolute convergence gives for odd \(N\)
\[
 \mathfrak S_3(N)
   =2\prod_{\substack{p>2\\p\mid N}}\left(1-\frac1{(p-1)^2}\right)
       \prod_{\substack{p>2\\p\nmid N}}\left(1+\frac1{(p-1)^3}\right)
   \ge 2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)>0 .
 \tag{33}
\]
This also bounds \(\mathfrak S_3(N)\) above by an absolute constant using the full product of the plus factors. Formula (27) follows by subtracting (26) at \(M=2Y\) and \(M=Y\), equivalently by testing \(R_{2Y}-R_Y\) over the odd outer primes. If in the polylogarithmic \(H\) regime one also restricts \(p_3\) to \(N-2Y<p_3\le N-Y\), only \(p_2\)'s within \(H+1\) of \(2Y\) can be lost. For each \(p_1\) the two inner log weights are \(O(L^2)\), and \(\sum_{p_1\le H}\log p_1\ll H\). The loss is \(O(H(H+1)L^2)=o(HY)\), so this extra window leaves (27) unchanged on the comparison scales of §6.

### 4.3. Direct transport to a long partner envelope

Assume the range of Theorem 2(b) and put \(\delta=\ell^{-2}\). Take a smooth envelope \(v\) equal to one on \([X-(1+\delta)M,X+H]\), bounded by one and supported in an enlargement by \(cJ\) at each end, \(J=H+M\), with \(c>0\) a sufficiently small fixed constant. Then the support is in \([X/2,3X]\) for large \(X\), and \(\|v'\|_\infty\ll J^{-1}\), \(\|v'\|_1\ll1\). Use this envelope on the long prime sum, with no exponential needed on either side. On the required coefficients the envelope is one wherever either short bracket is supported. By Brun–Titchmarsh and the high-power squared-mass calculation in §4.2,
\[
 \|S_v\|_2^2\ll JL^2/\log(2J),\qquad
 S_v(\alpha)=\sum_n v(n)\Lambda(n)e(n\alpha).
 \tag{22}
\]
For the powers the term \(L^2(J/\sqrt X+1)\) is absorbed here since \(2\le J\le 2X\). The same bounded variation argument as (10) bounds the long discrete model \(V_v\) by \(C\min(J,|\beta|^{-1})\).

We give the mean-square transport, since a bound for the sharper support does not follow by changing \(X\) to \(J\) in LP (25). The character Selberg estimate in the form used here is
\[
 \int_0^{4X}|\psi(u+s,\chi)-\psi(u,\chi)-d_\chi s|^2\,du
 \ll X(s+1)L^2,\qquad 0\le s\le X,\quad q\le X.
 \tag{23}
\]
For \(\chi\ne\chi_0\) use Ikeda–Suriajaya v4, Lemma 2.4 (2.18), with base \(4X\). For the primitive principal character and \(1\le s\le X\), use the RH Selberg bound in Goldston–Yang, Lemma 6 (6.4), again with base \(4X\). For \(0\le s<1\) a moving interval contains at most one integer and each integer contributes for a set of \(u\) of measure at most \(s\). Hence the squared integral of the uncentered increment is at most \(s\sum_{n\le4X+1}\Lambda(n)^2\ll sXL\), and subtracting \(d_\chi s\) adds \(O(Xs^2)\). For a principal character modulo \(q\) and \(s\ge1\), the difference from the primitive principal increment is supported on powers of primes dividing \(q\). Its interval supremum is \(O(\omega(q)L)\), and its integral of absolute value is \(O(s\omega(q)L)\), since each such power occurs for at most \(s\) units of \(u\). The squared integral is \(O(s\omega(q)^2L^2)\), absorbed in (23). The interval count of integers differs from \(s\) by \(O(1)\), so (23) also bounds the squared norm with that discrete centering. [Goldston–Yang, Lemma 6 (6.4)](https://arxiv.org/pdf/1601.06902v1#page=6) · [Ikeda–Suriajaya v4, Lemma 2.4 (2.18)](https://arxiv.org/pdf/2405.04315v4#page=7)

Let \(r_\chi(n)=\Lambda(n)\chi(n)-d_\chi\), and \(D_s(u)=\sum_{u<n\le u+s}r_\chi(n)\). For \(t\) in the major-arc dyadic range \(1/M\le t\le 2W/(qM)\), put \(h'=1/(2t)\). Then \(1\ll M/W\le O(h')\), \(h'\le M/2\le J\). Gallagher's inequality (24) bounds the squared Fourier norm over \([-t,t]\) by \(C(h')^{-2}\int|\sum_{u<n\le u+h'}v(n)r_\chi(n)|^2du\). By Abel summation the inner expression is
\[
 v(u+h')D_{h'}(u)-\int_0^{h'}v'(u+s)D_s(u)\,ds .
\]
The nonzero terms have \(u\) in the range of (23), because the support is away from zero and \(h'\le M/2\). Minkowski and (23) give \(L^2\) norm
\[
 \ll L\sqrt{X(h'+1)}+
       J^{-1}L\sqrt X\int_0^{h'}(s+1)^{1/2}ds
 \ll L\sqrt{X h'} .
\]
Thus the character squared Fourier norm is \(O(XL^2t)\). Combining with (9) and the nonunit bound gives (12) with \(S_v,V_v\) replacing \(S_X,V_X\). This step retains the long scale \(X\) in the energy. [Languasco–Perelli §5](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf)

The calculation in §3.2 now applies with this transported energy and (22). Bessel is restricted to the target interval \([X,X+H]\) and normalized by \(HM^2\). The \(A_{\rm main}E^{\rm long}\) term gives the first row of (4), and the other terms use (14) and (22), giving its second row. The same absolute tail bound \(O(MQ/W)\) applies to the Fourier models. After completion the model coefficient is
\[
 \mathfrak S_{\le Q}(N)\sum_{m\ge1}w(m/M)v(N-m)
       =\mathfrak S_{\le Q}(N)\sum_{m\ge1}w(m/M).
\]
The equality uses the support of \(w\) and the one plateau of \(v\). The weight mass is \(M+O(\delta M+1)\). By (3), \(\delta\ell\to0\), \(Q/W\ll D^{-2}=o(1)\), §1.1 and the sharp sandwich, (4) implies the claimed error outside \(o(H)\) even integers. The condition \(M/L^2\to\infty\) here ensures \(P_X(M)=o(1)\). For its last term, \(L\log(2M)\ell/M\) decreases for large \(M\) and is \(O(\ell^2/L)\) already at \(M=L^2\).

If \(H=X^\theta\), \(1/2<\theta<1\), take \(1-\theta<m\le1/2\). Then \(J\asymp H\); the first row of (4) is \(O(X^{1-\theta-m}L^3)=o(1)\) and the second is \(o(1)\) by the positive power of \(M\) in its denominators. This gives \(M=X^{1-\theta+\varepsilon}\) for \(0<\varepsilon\le\theta-1/2\). For \(m>1/2\), all polynomial windows are covered by (5), including larger values of \(\varepsilon\) for which \(M\le X\). The union proves Theorem 2(c).

Finally, for Proposition 2.1 one simply has \(p'=N-p\ge Y+M-M=Y\) and \(p'\le N\le Y+M+H\). When \(M,H\) depend on the left endpoint of the output window, let \(P\) be a large prime and take the output left endpoint \(X=P+\lceil H(P)\rceil+2\). Then \(H(X)\sim H(P)\), \(M(X)=o(H(P))\), and the partner interval \([X-M(X),X+H(X)]\) lies strictly inside any gap after \(P\) of length \(>3H(P)\) for large \(P\). The asserted every-window existence excludes that gap. This deduction uses only the finite interval implication. The square-root scale of classical RH bounds for maximal prime gaps explains why the region \(M=o(H)\) with polylogarithmic \(H\) is not a consequence of the estimates proved here. [Grenié–Molteni–Perelli](https://arxiv.org/abs/1602.02906)

## 5. The unconditional branch

Fix \(0<\varepsilon<1/15\); a larger \(\varepsilon\) follows by restriction. Use the common damping of §3 with the sharp weight \(1\le m\le M\). Let \(P\) be a large constant, to be chosen in terms of the requested log saving, and put \(Q=L^P\), \(W=L^{2P}\). Quotients and upper bounds on integer variables are interpreted with floors. For all sufficiently large \(X\), \(2WQ<M\), \(Q\le W<M/4\), and the disjointness and approximation in §3.1 apply. We prove the required long major-arc estimate first.

### 5.1. The two ranges of the density argument

For \(M/(4W)\le h\le M\), set \(T=XL^B/h\), where \(B\) is fixed and may be arbitrarily large. Uniformly for \(q\le Q\) we have \(T\to\infty\) and
\[
 \log(qT)/L\le 13/15-\varepsilon/2                                             \tag{34}
\]
for sufficiently large \(X\). Indeed \(h\ge X^{2/15+\varepsilon}/(4L^{2P})\), and all added logarithms are \(O_{B,P}(\ell)\). For each primitive character of conductor \(q_*\mid q\) write \(N(\sigma,U,\chi)\) for the number, with multiplicity, of nontrivial zeros with \(\operatorname{Re}\rho\ge\sigma\), \(|\operatorname{Im}\rho|\le U\). We claim that for every \(A>0\), uniformly in the stated ranges,
\[
 \sum_{|\operatorname{Im}\rho|\le 2T}X^{-2(1-\operatorname{Re}\rho)}
 \ll_{A,P,B,\varepsilon} L^{-A}.                                               \tag{35}
\]

For \(1/2<\sigma\le4/5\), Chen–Gupta–Li, Theorem 1.2, gives the bound for the family at a fixed modulus \(q_*\)
\[
 (q_* U)^{o(1)}
   \big((q_*^{7/3}U^2)^{1-\sigma}
        +(q_*U)^{(30/13)(1-\sigma)}\big).
\]
It bounds each member as well. Take \(U=2T\) and absorb the extra \(q_*^{1/3}\) in the first base and the factor 2 in the time into an arbitrarily small fixed loss in (34). Both bases have logarithm at most \((2-c_\varepsilon)L\), since
\[
 2-\frac{30}{13}(1-m)=\frac{30}{13}\left(m-\frac{2}{15}\right),
 \qquad m>2/15 .
\]
The term \((q_*U)^{o(1)}\) is absorbed in the saving using \(1-\sigma\ge1/5\). For precision, group \(\lambda=(1-\operatorname{Re}\rho)L\) into intervals \([j,j+1)\). The group has \(O(X^{o(1)}e^{(2-c_\varepsilon)(j+1)})\) zeros if its lower real-part threshold is above \(1/2\) and at most \(4/5\), and its contribution is bounded by this quantity times \(e^{-2j}\). The group intersecting \(4/5\) is bounded using the lower real-part threshold. The group intersecting \(1/2\), and the zeros with \(\operatorname{Re}\rho\le1/2\), are bounded by the standard \(O(T\log(2q_*T))\) total and weight \(O(X^{-1})\). This gives a power saving for the part with \(\operatorname{Re}\rho\le4/5\). [Chen–Gupta–Li, Theorem 1.2](https://arxiv.org/html/2507.08296v2)

For \(4/5<\sigma<1\), use Jutila's log-free density estimate
\[
 N(\sigma,2T,\chi)\ll_\xi
     \big(q_*^{\,2}(2T+2)\big)^{(2+\xi)(1-\sigma)}
 \quad(\xi>0).
\]
This classical input remains sufficient with any fixed power of \(\log(2q_*T)\) multiplying the right side. The fixed-conductor form with \(q_*^2\) also follows by enlarging to the family of primitive characters of conductors at most \(q_*\). The additional conductor power costs \(O_P(\ell)\) in the logarithm of the base. Taking \(\xi=1/10\), the effective exponent in units of \(L\) is bounded strictly below 2 by (34). For primitive conductors \(q_*\ge3\) at heights \(|\gamma|\ge10\), apply Khale's Dirichlet Vinogradov–Korobov region. For conductor one at \(|\gamma|\ge10\), use the zeta region of Ford. There is no primitive character of conductor 2. The two large-height regions give an inverse width \(O(\log(2q_*)+(\log(3+|\gamma|))^{2/3}(\log\log(10+|\gamma|))^{1/3})=o(L^{3/4})\) in the range at hand. At \(|\gamma|<10\) use the classical zero-free region, with Siegel's bound \(1-\beta\gg_\nu q_*^{-\nu}\) for a possible exceptional real zero, taking \(\nu<1/(2\max(1,P))\). Thus every zero counted here satisfies \((1-\beta)L\gg_P L^{1/4}\). The \([j,j+1)\) argument now gives \(O(\sum_{j\gg L^{1/4}}e^{-c j})\), which proves (35). Constants involving Siegel's theorem can be ineffective. [Jutila, Theorem 1](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Khale, Theorem 1.1](https://doi.org/10.1093/qmath/haae010) · [Ford v5, Theorem 5](https://arxiv.org/pdf/1910.08205v5#page=3)

### 5.2. From (35) to the long major-arc variance

For a character \(\chi\bmod q\) let \(\kappa_\chi=1\) for the principal character and \(0\) otherwise. Put
\[
 B_\chi(x,h)=\sum_{\substack{x<n\le x+h\\n\ge1}}
             e^{-n/X}(\Lambda(n)\chi(n)-\kappa_\chi).
\]
For \(M/(4W)\le h\le M\), we show
\[
 \int_{\mathbb R}|B_\chi(x,h)|^2\,dx\ll_A Xh^2L^{-A}                             \tag{36}
\]
for every \(A>0\), uniformly when \(q\le L^P\).

First suppose \(h\le XL^{-K}\), with \(K\) large in terms of \(A\). On \(-h\le x\le XL^{-K}\) the trivial bound \(O(hL)\) gives \(O(Xh^2L^{2-K})\). For \(x>XL^K\) the squared exponential weight gives an arbitrarily large log saving, even after integration against \((h+1)^2\log^2(2x+2h)\). The range \(x<-h\) contributes zero. Cover the remaining range by dyads \(x\asymp Y\) with \(XL^{-K}\ll Y\ll XL^K\), \(h\ll Y\).

For the primitive character underlying \(\chi\), choose a good height \(T_\chi\in[T,2T]\) separated from positive and negative ordinates by \(\gg1/\log(2qT)\). The unit-height zero count gives such a choice by deleting intervals of length a sufficiently small constant times \(1/\log(2qT)\). The truncated Perron explicit formula on \(y\asymp Y\), \(y\ge2\), has main term \(\kappa_\chi y\), zero terms \(-\sum_{|\gamma|\le T_\chi}(y^\rho-1)/\rho\) and a term constant in \(y\). Its variable remainder is \(O(YL^{c}/T+L^{c})\) for an absolute \(c\). In this form the term from truncation at the nearest integer is at most \(O(\log(2y))\). Subtracting 1 in the numerator only changes the constant, including when a real zero is near 0. Using the inducing character changes a prefix by at most \(O(\omega(q)\log(2y))\). These bounds follow from the usual truncated explicit formula with good height and from \(\sum_{p\mid q}\sum_{p^k\le y}\log p\le\omega(q)\log y\). Since \(h\ge X^{2/15+\varepsilon}/(4L^{2P})\), take \(B>K+c+A'\) to bound every variable remainder by \(O(hL^{-A'})\), with \(A'\) arbitrarily large. For the principal discrete unit term, replacing the sum of unit masses by the interval integral has weighted error \(O(e^{-x/X})\) by summation by parts. Subtract the two prefix formulas and integrate by parts against the damping. Uniformly on each dyad this gives
\[
 B_\chi(x,h)=
 -\sum_{|\gamma|\le T_\chi}\int_0^h e^{-(x+u)/X}(x+u)^{\rho-1}\,du
       +O(e^{-x/X}hL^{-A'}).                                                   \tag{37}
\]
The bound for the error follows from endpoint differences and the total variation of the exponential on \([x,x+h]\). [Montgomery–Vaughan, Multiplicative Number Theory I](https://doi.org/10.1017/CBO9780511618314)

To square the zero sum for fixed \(u\), majorize the dyad characteristic function by a nonnegative smooth bump of scale \(Y\). Two integrations by parts in \(v=\log(x+u)\), with the trivial bound for \(|\gamma-\gamma'|\le1\), bound each pair kernel by
\[
 \ll e^{-cY/X}Y^{\beta_\rho+\beta_{\rho'}-1}
                         (1+|\gamma-\gamma'|)^{-2}.
\]
Here \(\beta_\rho=\operatorname{Re}\rho\). The bump and its first two derivatives in \(v\) are bounded uniformly since \(x+u\asymp Y\). Derivatives of the exponential produce at most \(O((1+Y/X)^2)\), absorbed in the displayed exponential. The zero count gives every row of the kernel \((1+|\gamma-\gamma'|)^{-2}\) sum \(O(L)\). The inequality \(2ab\le a^2+b^2\) bounds the squared norm of the sum by
\[
 \ll e^{-cY/X}Y L\sum_{|\gamma|\le T_\chi}Y^{-2(1-\beta_\rho)}.
\]
Moving \(X\) to \(Y\) costs at most \(O(L^{2K})\) in (35). Minkowski in \(u\) in (37), followed by squaring, adds \(h^2\). The sum of \(e^{-cY/X}Y\) over all dyads is \(O(X)\). Choosing the saving in (35) and \(A'\) sufficiently large proves (36) for \(h\le XL^{-K}\).

If \(h> XL^{-K}\), use Siegel–Walfisz. For \(0\le y\le 2XL^K\), all the prefix sums of \(\Lambda(n)\chi(n)-\kappa_\chi\) are \(O_{A''}(XL^{-A''})\) for any \(A''\). For \(y\le XL^{-K'}\) use the trivial bound with \(K'\) large. For larger \(y\), \(\log y\asymp L\) and \(q\) is a bounded power of \(\log y\), so the assertion follows by choosing a large log saving in Siegel–Walfisz. Abel summation gives the same bound for the damped differences for \(-h\le x\le XL^K\), and the length and the conversion \(X\le hL^K\) cost only fixed powers of \(L\). The outer tail is treated as above. This proves (36) for the remaining \(h\).

Apply Gallagher's inequality (24) to (36) with \(h=1/(2t)\), \(1/M\le t\le 2W/(qM)\). This gives
\[
 \int_{-t}^t\left|\sum_{n\ge1}e^{-n/X}
               (\Lambda(n)\chi(n)-\kappa_\chi)e(n\beta)\right|^2d\beta
 \ll_A XL^{-A}.
\]
On the additive major arcs, expand the units in characters and add the nonunits, with the coefficient norm and bounds of §1.2. The number of fractions, the factors \(q\), and the \(O(\log(2W))\) dyadic intervals from the central piece \(t=1/M\) to an arc endpoint are all bounded by fixed powers of \(L\). In particular, using \(|A_0|\ll M\) and choosing the saving in (36) after \(P\) gives
\[
 \int_{\mathfrak M}|A_0(S_X-S_0)|^2\ll_A XM^2L^{-A}.                            \tag{38}
\]
Nonunits have size \(O(\omega(q)L)\) pointwise, which gives (38) with room to spare because the desired bound contains a factor \(X\). This proof of (38) uses no hypothesis on zero locations.

### 5.3. The short factor, completion and deletion

On a major arc, Siegel–Walfisz gives, uniformly for \(y\le M\) and \(q\le Q\), the unit-prefix approximation with an error \(O_A(ML^{-A})\) for any \(A\). For \(y\le ML^{-K'}\) use a trivial bound with large \(K'\), and for larger \(y\) use \(\log y\asymp L\). Partial summation against \(e^{-y/X}e(\beta y)\) costs at most \(O(1+M|\beta|)\le O(1+W)\), and contributes the discrete unit model of §3. Nonunits cost \(O(\omega(q)L)\). Thus \(A-A_0\ll_A ML^{-A}\) for any \(A\), and the long energy estimate (11) treats the other major term.

On the complementary arcs use the approximation of §3.1 with \(Q<q\le K_0=\lceil M/W\rceil\) and \(|\alpha-a/q|\le1/(qK_0)\le q^{-2}\). The classical Vaughan bound on every prefix \(u\le M\),
\[
 \left|\sum_{n\le u}\Lambda(n)e(n\alpha)\right|
 \ll (u/\sqrt q+u^{4/5}+\sqrt{uq})(\log(2u))^4 ,
\]
and summation by parts give
\[
 \sup_{\mathfrak m}|A|\ll M L^4(Q^{-1/2}+W^{-1/2}+M^{-1/5}).
\]
The bound holds also when some initial prefixes are shorter than \(q\), since then \(\sqrt{uq}\ge u\) and the trivial estimate suffices. Choose \(P\) large enough for the error desired in the product with \(S_X\), whose energy is \(O(XL)\). [Vaughan, The Hardy–Littlewood Method](https://doi.org/10.1017/CBO9780511470929)

The completion argument of §3.3 applies to the sharp weights by bounded variation. Its pointwise cost \(O(MQ/W)\) is \(O(ML^{-P})\). The exact discrete mass \(\min(\lfloor M\rfloor,N-1)\) differs from \(M\) by at most 1. Replacing the truncated series by the full one costs \(O(X\log(2Q)/Q+L)\) in summed absolute series error by (3). Correct the common damping after passing to coefficients. For each fixed \(A\) the Fourier error has squared sum \(O_A(XM^2L^{-A})\) on choosing \(P\) first and the savings in (35)–(38) afterwards. The pointwise prime-power bounds of §1.1, the mass discrepancy \(O(\ell)\), Fourier Chebyshev, and Markov in (3) give a uniform \(o(X)\) exceptional count with a uniform \(o(M)\) error. For example, fix \(P\) large, arrange a saving \(L^{-10}\) in the Fourier square, and use tolerance \(L^{-1}M\); the remaining errors divided by \(M\) are smaller than \(L^{-1}\) or contribute \(o(X)\) exceptions at this tolerance. This proves Theorem 3.

## 6. Prior work and limits of the conclusions

In the binary comparisons the output-window length is \(H\), a bound on the first prime is \(M\), and an interval restriction \((Y,2Y]\) on one summand is a choice of summand support. A lower bound for the number of representations can establish existence on that support. A Hardy–Littlewood asymptotic also needs an upper estimate with the same singular series and the correct interval mass.

| Original work and precise reference | Comparison with the present assertions |
|---|---|
| Friedlander–Goldston, *Sums of Three or More Primes*, (1.15) | The earlier pointwise GRH input is \(O(\sqrt{qM}\log(2M)(\log(2M)+\sqrt{M\lvert\beta\rvert}))\) in the comparable Farey range. In the calculation of §3 its additive nonstationary factor would be \(\log(2M)\). Balancing \(W\asymp\sqrt M\log(2M)\) and \(Q\asymp\sqrt M/\log(2M)\) gives \(L(\log(2M))^3/\sqrt M\) in the principal residual budget. Thus the older pointwise estimate combined with the present arrangement already points to a logarithmic cutoff with \(C>6\). The paper's main representation results concern three or more summands. [Friedlander–Goldston](https://doi.org/10.1090/S0002-9947-97-01652-8) |
| Languasco–Perelli, *A Pair Correlation Hypothesis and the Exceptional Set in Goldbach's Problem*, §5, (25) | The GRH character mean square is an input to §§3–4. The unrestricted short-output argument supplies the framework for the first part of §4. The present application projects the damped short factor, then completes the discrete model against a fixed long weight and estimates its arithmetic residuals. The companion paper on unrestricted Goldbach numbers in output windows is *On Linnik's Theorem on Goldbach Numbers in Short Intervals and Related Problems*, Ann. Inst. Fourier 44 (1994), 307–322. [LP, §5](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf) · [LP, *On Linnik's Theorem*](https://www.numdam.org/articles/10.5802/aif.1399/) |
| Mikawa, *On the Exceptional Set in Goldbach's Problem*, §3, especially (3.22) | The proof takes \(Y=x^{7/12+\varepsilon}\), a small prime in \((2Y,4Y]\), and an output scale slightly above \(Y^{1/4}\). Its positive lower bound gives restricted existence for almost all targets in these windows, recovering the \(7/48\) output exponent with an arbitrarily small power loss. This is an unconditional short-summand precedent. [Mikawa](https://tsukuba.repo.nii.ac.jp/records/15674) |
| Perelli–Pintz, *On the Exceptional Set for Goldbach's Problem in Short Intervals*, and Halupczok's progression results | Halupczok's Theorem 2.3 extends Perelli–Pintz's Theorem 3 by allowing an additional summand interval. Halupczok's Theorem 3.1 follows the Kawada approach and uses a summand interval of width at least the \(2/3+\varepsilon\) power of the principal scale, with progression averaging. For the ternary reduction, Halupczok's proofs of Theorems 1.1 and 1.2 restrict the binary targets to \(2k_1=n-p_1\). The latter proof also weights by \(\log p_1\) and averages a truncated binary singular series over residue classes. [Perelli–Pintz](https://doi.org/10.1112/jlms/s2-47.1.41) · [Halupczok, pp. 338–344](https://www.numdam.org/item/10.5802/jtnb.839.pdf) |
| Baker–Harman–Pintz, *The Exceptional Set for Goldbach's Problem in Short Intervals* | The sieve refinements address the output exceptional set. Their small-support ingredients and positivity estimates belong to the unconditional local existence line. Their (2.10)–(2.16) already use frequency intervals at scale \(1/H\) and reduce their local \(L^2\) energy to the intersecting Farey cells. This is a precedent for the local energy input to (16), whose proof here uses duality and the target polynomial's Sobolev bound. The related Baker–Harman–Pintz exponent \(0.525\) concerns a prime in a short interval, a different statistic from a Goldbach asymptotic. [Baker–Harman–Pintz, (2.10)–(2.16)](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf) · [Prime intervals paper](https://doi.org/10.1112/plms/83.3.532) |
| Tolev, *The Binary Goldbach Problem with Arithmetic Weights Attached to One of the Variables*, Lemma 1 | This result explicitly maximizes over the interval placed on a labelled prime and has the correct singular-series main term. At modulus one its \(L^1\) error \(O_A(X^2L^{-A})\) already implies the global sharp-cutoff asymptotic for \(M\ge X/L^B\), for any fixed \(B\), by taking \(A\) large before applying Markov. [Tolev, Lemma 1](https://www.impan.pl/shop/en/publication/transaction/download/product/83974) |
| Grimmelt, *Goldbach Numbers in Short Intervals*, v2, §5 | The sieve weights can place the short prime in \((Y,2Y]\) with \(Y=X^{21/40+\varepsilon}\), for output length above \(Y^{1/9}\) with an \(\varepsilon\)-loss. Proposition 2.1 and Lemma 5.1 give almost-all existence there with the indicated partner support. This is a one-sided statement and does not give the coefficient asymptotic of Theorem 2. [Grimmelt, §5](https://arxiv.org/pdf/1910.05187v2) |
| Runbo Li, *The Number of Primes in Short Intervals and Numerical Calculations for Harman's Sieve*, §7, Theorem 6 | Version 8 states an unrestricted almost-all Goldbach result at \(H=X^{13/225}\), using the \(0.52\) scale in the prime-interval argument. We do not infer a signed restricted-representation asymptotic from this result. A restricted adaptation of the sieve proof requires its character-prefix inputs on the retained support. The later every-window binary existence statement in *Primes in Almost All Short Intervals III* is likewise unrestricted. [Li, v8 §7](https://arxiv.org/html/2308.04458v8) · [Li, III, §8](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_III.pdf) |
| Granville–van de Lune–te Riele, *Checking the Goldbach Conjecture on a Vector Computer*, §5 | Their minimal-partition computation and probabilistic conjecture concern the least unrestricted partner across every even target. The pointwise heuristic scale is \(O((\log N)^2\log\log N)\). Theorem 1 has a density-one quantifier and gives a weighted asymptotic. [Granville–van de Lune–te Riele, §5](https://ir.cwi.nl/pub/1570/1570D.pdf) |
| Chen–Gupta–Li, *Large Value Estimates for Dirichlet Polynomials with Characters and Zero Density of Dirichlet \(L\)-Functions*, Theorem 1.2 and Corollaries 1.3–1.5, and Gafni–Tao, *On the Number of Exceptional Intervals to the Prime Number Theorem in Short Intervals* | The fixed-modulus Dirichlet density input in §5 is from the first paper. Its Goldbach corollary treats a least unrestricted Goldbach number in a progression. Gafni–Tao explicitly attribute the \(2/15\) almost-all threshold for the untwisted prime number theorem to Guth–Maynard's zero-density estimate. Passing to additive major arcs requires the character variance, and a sharp small-summand asymptotic requires the minor arcs and discrete completion proved here. [Chen–Gupta–Li](https://arxiv.org/html/2507.08296v2) · [Gafni–Tao](https://doi.org/10.2140/ent.2026.5.221) |
| Michael Harm (2026), *On the Goldbach Problem with Restricted Primes*, Theorem 2.6 and Lemma 5.4 | Version 1 states the unweighted order of magnitude for the cumulative tiny cutoff and an unweighted asymptotic with a dyadic tiny interval. Lemma 5.4 states the weighted asymptotic for \(p_1\le U,\ y<p_2\le2y,\ N-2y<p_3\le N-y\), after relabelling the primes. It takes \(\sqrt N L^{2+\varepsilon_1}\le y\le N/2\), \(L^{4+\varepsilon_1}\le U\le y/L^{\varepsilon_1}\), and gives a relative \(O(L^{-\varepsilon_0})\) remainder for \(0<4\varepsilon_0<\varepsilon_1\). Corollary 2.2 of the present paper gives the weighted asymptotic on those same interval supports on its comparison scales, with the different trade-off detailed below. [Harm v1, §§2.2, 3.1, 5.3](https://arxiv.org/html/2605.19566v1) |
| Zhan (1995), *A Generalization of the Goldbach–Vinogradov Theorem*, Theorems 1–2 | Theorem 1 gives an unconditional unweighted asymptotic with \(p_1\le U,\ p_2\le y,\ N-y<p_3\le N\) for \(y=N^{7/12+\varepsilon}\), \(U=y^{1/6+\varepsilon}\), and hence a first-prime asymptotic exponent \(7/72\) with an arbitrarily small loss. The separate sieve result in Theorem 2 gives existence with \(U=N^{7/120+\varepsilon}\). [Zhan, pp. 95–96](https://doi.org/10.4064/aa-71-2-95-106) |
| Pan, Pan–Pan, and Jia | Pan's 1959 one-small-prime existence argument gives \(U=N^{1/4+\varepsilon}\) from the classical zeta bound, as recorded in Zhan's introduction. Pan–Pan's short prime exponential sums, Parts II–III, feed the almost-equal-summands line. Jia (1994), Part VII, gives existence for all three primes in \(N/3\pm N^{7/12+\varepsilon}\). Jia's 1996 almost-all prime-interval lower bound for length \(x^{1/20+\varepsilon}\) is a different input. Harm's introduction credits the resulting \(7/240+\varepsilon\) first-prime existence scale to Jia's work. [Zhan, introduction](https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7121.pdf) · [Jia, Part V references on Pan–Pan](https://doi.org/10.1007/BF02633945) · [Jia, Part VII](https://doi.org/10.1007/BF02582033) · [Jia (1996)](https://doi.org/10.4064/aa-76-1-21-84) · [Harm v1, introduction](https://arxiv.org/html/2605.19566v1) |
| Baker–Harman (1998), *The Three Primes Theorem with Almost Equal Summands*, Theorems 1.1–1.2 | Theorem 1.1 gives unconditional existence for all three primes in \(N/3\pm N^{4/7}\). Its binary input in Theorem 1.2 is an almost-all asymptotic with sieve weights. In §1 after (1.5)–(1.6), they restrict the good binary targets to \(2n=N-p_3\) to deduce ternary existence. The geometry is three similar primes, whereas Corollary 2.2 gives a weighted true-prime count with two bounds of different sizes. [Baker–Harman](https://doi.org/10.1098/rsta.1998.0184) |
| Languasco–Zaccagnini, *Cesàro Average in Short Intervals for Goldbach Numbers*, Theorem 1, and *Sum of One Prime and Two Squares of Primes in Short Intervals* | The first theorem assumes ordinary RH and gives a Cesàro-weighted short-output explicit formula for the unrestricted binary Mangoldt convolution, with a zeta-zero correction. The second paper's RH existence result at \(H\gg(\log N)^4\) concerns a prime and two prime squares for some output in an interval. Corollary 2.2 concerns three true primes at each prescribed odd target with two sharp summand restrictions. [Cesàro average, v2](https://arxiv.org/html/1606.00869v2) · [Prime and two prime squares](https://arxiv.org/abs/1406.3441) |

For the Harm comparison let \(\omega=\omega(N)\to\infty\) sufficiently slowly that \(\log\omega=O(\ell)\), and take \(H=L^6\ell^2\omega\), \(Y=\sqrt N L\ell^2\omega\). The second-prime threshold is smaller than the stated \(\sqrt N L^{2+\varepsilon_1}\) scale in Harm by the factor \(L^{1+\varepsilon_1}/(\ell^2\omega)\). The first-prime cutoff is \(L^6\ell^2\omega\) here and \(L^{4+\varepsilon_1}\) at Harm's lower threshold. This is a trade-off between the two cutoffs. The shoulder estimate after (33) permits the comparison on the same third-prime window. Here the remainder is \(o(HY)\) under divergent scale ratios. Harm's stated error has a fixed log-power saving under its hypotheses.

The proof of (26) uses the full-cell LP estimate, Fourier projection, and the additive large sieve in §4.2 independently of Harm's Lemma 3.11. In the displayed Gallagher argument of Harm v1 the moving sum of the coefficients cut to \((x-h,x]\) can be nonzero for right endpoints \(t>x\) up to \(x+qQ/2\). At the other endpoint the cutoff changes the moving sums compared with the untruncated discrepancy \(\Delta(t,qQ/2,a/q)\). In the unrestricted parameter range of the stated lemma, take \(q=a=1\), \(Q=4\), \(h=1\), and \(x=p\) for arbitrarily large primes \(p\equiv5\bmod6\). The left side is \((\log p-1)^2/2\), whereas for almost all \(t\in[p-1,p]\) the moving interval \((t-2,t]\) contains only the composite integers \(p-2,p-1\). The claimed right side is \(O(1)\). This counterexample concerns the stated lemma. Its use in a narrower application would need a separate boundary estimate. [Harm v1, Lemma 3.11](https://arxiv.org/html/2605.19566v1)

Helfgott v4, §4.1, Lemma 4.1 supplies the general Mellin explicit-formula framework. Languasco–Zaccagnini's *Sums of Many Primes*, Lemma 6, already gives the GRH bound \(O(\sqrt{qM}\log M(1+\sqrt{M|\beta|}))\) on its Farey cells for the pure exponential weight \(e^{-n/M}\), with pole model \(\mu(q)/(\varphi(q)z)\), \(z=M^{-1}-2\pi i\beta\). The technical increment in (1) is uniformity for the smooth cutoff brackets \(w_\pm\), including the optional common damping on scale \(X\). The stationary-band cost is \(\sqrt{1+M|\beta|}\) and the transition-width loss \(D=1+\log(1/\delta)\) enters additively through the nonstationary estimate. This separation is what is used in balancing the two arc regimes in (2). [Helfgott v4, Lemma 4.1](https://arxiv.org/pdf/1305.2897v4#page=31) · [Languasco–Zaccagnini, Lemma 6](https://arxiv.org/pdf/1101.3489#page=8)

The original statements above do not supply the joint conclusion of Theorem 1(a) at its logarithmic scale. The comparison concerns the identified statements and the quantitative deductions described in the table. The paper makes no claim of optimality for \(C=4\), the phase boundary, or the unconditional exponent. In the other direction, the elementary bound \(\pi(M)\pi(2X)\) on the number of representable targets excludes density one if \(M=o(L\ell)\). This follows directly from Chebyshev's bound for \(\pi\) and monotonicity. The distance from that counting bound to the cutoff in Theorem 1 is genuine. The square-root terms in (4)–(5) also leave an unresolved regime in prescribed polylogarithmic windows, and Proposition 2.1 identifies a necessary prime-gap consequence in part of it.

## Appendix A. Lean 4.36.0 declaration blueprint

The future entry point is **lean/FareyGoldbach/AsymmetricGoldbach.lean**, with toolchain **leanprover/lean4:v4.36.0** and a compatible pinned Mathlib revision. The declarations below specify a proof graph and its public theorem statements. The mathematical proofs above provide the paper certificate. A kernel certificate additionally requires Lean proofs of, or proof imports for, the analytic inputs in A.4.

### A.1. Data, quantifiers and public statements

Use natural numbers for integer variables, real numbers for scales and cutoff, and \(\mathbb C\) for Fourier integrands. A single coercion convention sends an integer \(n\) first to \(\mathbb R\) for interval predicates. Define **weightedPrime** \(n=\log n\) for **Nat.Prime n** and zero otherwise. Define **rCut M N** on **Finset.range (N + 1)** by filtering \(1\le p<N\), \((p:\mathbb R)\le M\) and using the summand **weightedPrime p * weightedPrime (N-p)**. Define **evenTargets X H** by filtering **Finset.range (⌊X+H⌋₊ + 1)** for the two closed real inequalities and **Even N**. A half-open version is used for nonfinal cells of the subwindow partition in §4.2.

Define **ramanujan q N** first by the integer divisor formula, then prove equality after coercion with the finite complex exponential sum over reduced residues for \(q\ge1\). Define **seriesTerm** with the real cast of the divisor formula and strictly positive \(q\), and define **seriesCut** and **seriesFull** by the finite sum and **tsum** respectively. For the binary series, **series_abs_summable** requires \(N\ge1\), and any analytic use of **seriesFull** or its tails carries this guard. At \(N=0\) the prime terms are \(1/(p-1)\) and their sum diverges. The tail lemmas establish summability before evaluating a **tsum**. Define **bad X H M eta** by filtering **evenTargets X H** for \(|\mathrm{rCut}\ M\ N-M\,\mathrm{seriesFull}\ N|>\eta M\). Define **badZero** by filtering for \(\mathrm{rCut}\ M\ N=0\).

For Corollary 2.2 define **ternaryCut H M N** as a sum over \(p_1<N\) with \((p_1:\mathbb R)\le H\), weighting \(\mathrm{rCut}(M,N-p_1)\) by **weightedPrime p₁**. Define **seriesThree N** as the real **tsum** of \(\mu(q)c_q(N)/\varphi(q)^3\) over \(q\ge1\). Use **Filter.atTop** on the subtype of odd naturals via the natural cast or its induced filter. All arguments of Ramanujan sums in the finite shift identity are computed in \(\mathbb Z\) or **ZMod q**, including \(N-b\) for a residue \(b>N\).

Use **Filter.atTop** on the real base scale for eventual quantifiers, and **Filter.Tendsto** for all limiting assertions. In particular a theorem with uniform cutoff has its universal quantifier over real \(M\) inside the eventual statement. For implementations via choices of grid and tolerance, the exception may be represented by a function \(X\mapsto\mathrm{Finset}\ \mathbb N\). The statements expose the following results.

| Planned theorem name | Mathematical signature |
|---|---|
| **theorem1_global_of_grh** | Given a proof of the local **DirichletGRH** proposition and eventual \(M_0(X)\le X\), with \(M_0/(L^2\ell^4)\to\infty\), there are \(\mathcal E,\epsilon\) with \(\mathcal E(X)\subseteq\mathrm{evenTargets}\ X\ X\), \(\#\mathcal E(X)/X\to0\), \(\epsilon(X)\to0\), and eventually for every retained \(N\) and every real \(M\in[M_0(X),X]\) the absolute error is at most \(\epsilon(X)M\). |
| **theorem1_fixed_of_grh** | Given Dirichlet GRH and \(C>4\), there is a constant \(K>0\) such that eventually for every \(M\in[L^2\ell^C,X]\), \(\#\mathrm{badZero}(X,X,M)\le K X F_X(M)\). |
| **theorem1_tolerance_of_grh** | Under Dirichlet GRH and \(L^2\le M\le X\), with the remaining guards on \((M,Q,W,D,\eta)\) in Theorem 1(c), **bad** satisfies (T1c) with an absolute constant for all sufficiently large bases, taking \(4W<M\) as the finite form of the eventual size guard. |
| **theorem2_projection_of_grh**, **theorem2_transport_of_grh** | Given Dirichlet GRH, \(1\le H(X)\le X\), \(M(X)\le X\) eventually, and the corresponding limits (5) or (4) with the extra guards in the latter, there is a tolerance tending to zero for which \(\#\mathrm{bad}(X,H,M,\eta)/H\to0\). |
| **theorem2_power_phase_of_grh** | Specialize to \(H=X^\theta,M=X^m\) and \(0<\theta<1\), \(\min(1/2,1-\theta)<m\le1\). |
| **corollary2_ternary_of_grh** | Given local Dirichlet GRH and scales \(H,M:\mathbb N\to\mathbb R\) satisfying (25) along odd \(N\to\infty\) with \(1\le H\le N/4\), \(M\le N-H\), prove \(\lvert\mathrm{ternaryCut}\ H\ M\ N-HM\,\mathrm{seriesThree}\ N\rvert/(HM)\to0\) along that filter. The eventual bound holds at every odd target. |
| **corollary2_ternary_dyadic_of_grh** | Given local Dirichlet GRH and scales \(H,Y:\mathbb N\to\mathbb R\) satisfying (25) with \(Y\) in place of \(M\), assume eventually \(1\le H\le N/4\) and \(2Y\le N-H\) along odd \(N\to\infty\). Then the absolute error in (27), with \(\mathrm{ternaryCut}(H,2Y,N)-\mathrm{ternaryCut}(H,Y,N)\) and main term \(HY\,\mathrm{seriesThree}(N)\), divided by \(HY\), tends to zero along that filter. |
| **corollary2_ternary_large_cutoff_exists_of_grh** | Given local Dirichlet GRH and scales \(H,M:\mathbb N\to\mathbb R\) satisfying (25), assume eventually \(1\le H\le N/4\) and \(M>N-H\) along odd \(N\to\infty\). Then eventually every such odd \(N\) admits \(p_1,p_2,p_3\in\mathbb N\), all prime, with \(p_1+p_2+p_3=N\), \((p_1:\mathbb R)\le H\), and \((p_2:\mathbb R)\le M\). |
| **theorem3_classical** | For each \(\varepsilon>0\) there are functions \(\eta(X)>0\) and \(b(X)\ge0\), both tending to zero, such that for all sufficiently large \(X\) and every \(M\in[X^{2/15+\varepsilon},X]\), \(\#\mathrm{bad}(X,X,M,\eta(X))\le Xb(X)\). The exceptional set is allowed to depend on \(M\). The same \(\eta,b\) work for all cutoffs. The signature has no Dirichlet GRH argument. |

### A.2. Arithmetic and geometric reduction statements

The declaration **arc_disjoint** takes positive \(M,W\), \(q,q'\le Q\), distinct reduced fractions and \(2WQ<M\). It proves their centered torus arcs of radii \(W/(qM),W/(q'M)\) are disjoint. Prove the integer determinant lower bound on the torus first, then multiply the sum of radii by \(qq'\). The declaration **dirichlet_minor_rep** takes the complement of the finite union, applies Dirichlet approximation at \(K_0=\lceil M/W\rceil\), retains \(|\beta|\le1/(qK_0)\), and rules out \(q\le Q\) by the major radius inequality.

In **balance_short_budget**, use \(D\ge1\), \(2\le \lfloor\sqrt M/(8D)\rfloor\), \(W=\sqrt M D/8\) and \(Q\le\lfloor\sqrt M/(8D)\rfloor\). Establish the disjointness guard, \(q(1+M|\beta|)\le q+W\), \(qD^2\ll\sqrt M D\) on both ranges, and
\[
 \frac{(M/W+1)D^2+W}{M}\ll\frac D{\sqrt M}.
\]
Use \(D\ge1\) and \(D\ll\sqrt M\) given by the floor guard. For the tolerance version also prove \(Q/W\ll\eta/D^2\). The two variable costs being balanced are \(W/M\) and \(D^2/W\); **balance_proxy_lower** follows from their geometric mean \(D/\sqrt M\) for every \(W>0\). This algebra concerns that budget, with constants independent of \(Q\) when the prescribed floor guards hold.

In **global_budget_bound**, combine the squared estimates of the two major-arc summands and minor-arc summands, with an explicit universal constant, to obtain (2). The theorem **global_budget_vanishes** uses the derivative of \((\log(2M))^2 M^{-1/2}\) for monotonicity, reduces the lower endpoint to \(\min(M_0,L^3)\), and chooses a common slowly increasing \(D\) with \(D F_X(M_0)\to0\) by taking a minimum of diverging positive functions. The floor bounds are proved before taking the limits. The lemmas **fixed_existence_of_budget** and **tolerance_of_budget** give the conversion from squared and positive \(L^1\) bounds by finite-set Chebyshev and Markov. Use the even-series lower bound for the former, and check the four small deterministic quantities for the latter: clipping, integer mass, completion, and prime-power deletion.

The lemma **bracket_rCut** derives both directions of inequality by termwise nonnegativity. The finite lemma **interp_rCut** takes \(s\ge0\), \(0<u\le M\le v\le(1+\tau)u\), and errors bounded by \(\eta u,\eta v\) at \(u,v\), and concludes
\[
 |\mathrm{rCut}(M,N)-Ms|\le ((1+\tau)\eta+\tau s)M.
\]
Use monotonicity of the filtered finite sum in the real cutoff and expand each difference. In **uniform_exception_grid**, split off the upper endpoint, define the geometric mesh up to the last point \(\le X\), and bound the sum of \(F_X\) on the geometric part using \(M F'_X(M)/F_X(M)\le-1/4\) for sufficiently large \(M\). For each grid point union its exception with the single bad series-marker set. Bound the cardinality by the sum of cardinalities. The same proof works as an abstract lemma for any nonnegative monotone statistic with the finite normalized error bounds in §3.4.

### A.3. Series, completion and phase statements

In **series_abs_summable**, assume \(N\ge1\) and group positive squarefree \(q\) by \(d=(q,N)\), apply (6) to the remaining \(k\), and sum the upper bound over the finite divisor set. In **series_window_tail**, start with a finite upper cutoff on \(q\), exchange the finite sums in (7), and use the bound \(H/d+1\) for the count of multiples of \(d>0\) in a real interval. Verify the resulting expression is bounded by a constant times \(H\log(2Q)/Q+\log X\). Pass to the limit by nonnegative summability. **series_euler_even** takes finite products first, proves the Ramanujan factor identity using multiplicativity and the \(p=2\) term, and passes to the absolutely convergent product. Its corollaries supply \(s_*>0\), the pointwise upper bound, and the divisor expansion for the bounded mean.

The statement **geometric_model_coeff** takes a finitely supported real \(w_m\), real \(X>0\) and integer \(N\ge1\), and shows
\[
 \left[\left(\sum_{m\ge1}w_m e^{-m/X}e(m\beta)\right)
             \left(\sum_{n\ge1}e^{-n/X}e(n\beta)\right)\right]_N
      =e^{-N/X}\sum_{1\le m<N}w_m .
\]
First truncate both factors, prove the identity by integrating each monomial and using \(m+n=N\), then remove the geometric cutoff by uniform convergence. **completed_ramanujan_model** multiplies the finite arithmetic coefficients and uses the sign symmetry of \(c_q(N)\). Together with the single-derivative discrete decay and (6), **completed_model_tail** gives the deterministic \(O(MQ/W)\) bound. Keep the exact \(m<N\) condition in the coefficient theorem, including at \(M=N=X\).

The statement **phase_union** is a finite real inequality. If \(m>\min(1/2,1-\theta)\), then \(m>1/2\) or \(1/2<\theta<1\), \(1-\theta<m\le1/2\), assuming \(0<\theta<1\). Its proof splits at \(m>1/2\), then applies the defining inequalities of **min**. Convert the power savings to the limits in (4)–(5) by the domination of all fixed log powers by a positive real power. Separately **classical_density_margin** proves
\[
  2-(30/13)(1-m)=(30/13)(m-2/15)>0\quad(m>2/15)
\]
by **ring** and **linarith**, keeping the two \(\sigma\) ranges of §5.1 separate in the final density reduction.

The following is the proposed standalone finite proof of the prime-gap implication. The manuscript uses its weak arithmetic form with the primality of the right summand as a premise. The real-scale companion casts only the integer equation, so it preserves the real window endpoints and cutoff.
```lean
import Mathlib

namespace FareyGoldbach

theorem prime_gap_obstruction {Y H M N p r : ℕ}
    (lo : Y + M ≤ N) (hi : N ≤ Y + M + H)
    (small : p ≤ M) (hs : p + r = N) (prime : Nat.Prime r) :
    ∃ p' : ℕ, Nat.Prime p' ∧ Y ≤ p' ∧ p' ≤ Y + H + M := by
  refine ⟨r, prime, ?_, ?_⟩ <;> omega

theorem prime_gap_obstruction_real {Y H M : ℝ} {N p r : ℕ}
    (lo : Y + M ≤ (N : ℝ)) (hi : (N : ℝ) ≤ Y + M + H)
    (small : (p : ℝ) ≤ M) (hs : p + r = N) (prime : Nat.Prime r) :
    ∃ r' : ℕ, Nat.Prime r' ∧ Y ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ Y + H + M := by
  have hsum : (p : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hs
  have hp : 0 ≤ (p : ℝ) := by positivity
  refine ⟨r, prime, ?_, ?_⟩ <;> linarith

end FareyGoldbach
```

The public **consecutive_prime_gaps_of_eventual_windows** declaration takes \(\varepsilon>0\), \(H(X)=(\log X)^{6+\varepsilon}\) for \(X>1\), and \(M(X)\ge0\) eventually with \(M(X)/H(X)\to0\). Its remaining premise quantifies over every sufficiently large real \(X\): there exist \(N,p,r\in\mathbb N\) with \(p,r\) prime, \(p+r=N\), \((p:\mathbb R)\le M(X)\), and \(X\le(N:\mathbb R)\le X+H(X)\). Its conclusion is that there are \(C>0\) and \(P_0\in\mathbb N\) such that every pair of consecutive primes \(P<P'\) with \(P\ge P_0\) satisfies \((P':\mathbb R)-(P:\mathbb R)\le C(\log(P:\mathbb R))^{6+\varepsilon}\). Take \(X=P+\lceil H(P)\rceil+2\), for which \(H(X)\sim H(P)\), and apply **prime_gap_obstruction_real** with \(Y=X-M(X)\). The supplied prime lies in \((P,P+3H(P))\) eventually, which bounds the next prime. Both gap declarations are independent of Dirichlet GRH.

For **series_window_l2_tail**, assume the window targets are positive integers, prove the finite Ramanujan divisor identity by Möbius inversion, apply Minkowski to the divisor-majorant norm in (28), and use the bounds for \(\sum_{d\le t}(d/\varphi(d))^2\) from (6) in the two split partial sums. This yields the explicit norm bound \(O(Q^{-1/2}+\log N/\sqrt H)\) with no GRH input. In **ramanujan_shift_units_sum** prove (32) by exchanging two finite sums and using multiplication by a unit as a permutation of reduced residues. Then **ternary_series_pos_of_odd** uses the absolutely convergent Euler product of (33) to get a positive bound independent of the odd target.

In **ternary_projected_variance**, retain the squared Fourier budget from §4.2 on every even integer in each subwindow. Formalize the partition with \(Q_0=\lfloor\sqrt h\rfloor\) to prove \(K\mathcal E\to0\) from (25); no exceptional-set argument is used. The theorem **ternary_outer_cs** bounds the reflected-prime sum by \(O(HM\sqrt{K\mathcal E})\) from the square budget and the second moment of the outer weights, with parity and the prime 2 handled separately. Finally **ternary_series_prime_average** applies (28) with \(Q=\lceil K^2\rceil\), the GRH character prefix estimate, the finite shift identity, and the uniform \(O(1/Q)\) ternary tail. These declarations give the arithmetic reduction to **corollary2_ternary_of_grh**. They use the same proof-import discipline as the other analytic statements. To prove **corollary2_ternary_dyadic_of_grh**, apply the cumulative result at \(Y\) and \(2Y\) and subtract, using \(2Y\le N-H\) to retain the sharp mass in both applications. For **corollary2_ternary_large_cutoff_exists_of_grh**, apply the cumulative result at \(M_*=N-H\). It satisfies the second limit of (25) since \(M_*\asymp N\) and \(\sqrt N L\ell^{3/2}\sqrt{\log(2H)}=o(N)\) for \(H\le N/4\). The uniform positive lower bound of (33) and monotonicity in \(M\) give the claimed prime triple.

### A.4. Analytic imports and final certificate

Use named theorem arguments for the analytic reductions during development. Every argument has its full quantifier ranges and constant dependencies, as in the indicated formulas, and is eventually discharged by a Lean theorem. The required proof imports include Mellin and truncated character explicit formulas, unit-height Dirichlet zero counts, the second-derivative estimate and integrations by parts for (1) and (20), the smoothed character norm in LP (25), the character Selberg variance (23), the large sieve used in (21), Brun–Titchmarsh, the classical densities (35) together with their stated zero-free and Siegel inputs, Siegel–Walfisz, and Vaughan's minor-arc bound. Bessel, the moving-sum estimate (24), divisor arithmetic and monotone interpolation can be established without any zero-location premise.

Define **DirichletGRH** in the local analytic interface by the predicate on primitive characters and zeros used in §1, and prove a bridge from the upstream statement by matching character induction, the conductor-one case, the definition of the strip, and exclusion of the pole at one. In the bridge, use the Dirichlet theorem, including the zeta case, and the functional equation if the imported statement is formulated only as a zero-free half-strip. Sutherland records both the original compiler and separate checks with Lean 4.36.0. The source release and the independent checker runs have different toolchain roles. Pin and replay the bridge before exporting the corollaries with no Dirichlet GRH argument. [Independent Lean checks](https://math.mit.edu/~drew/grh/) · [Upstream proof](https://github.com/leanprover-community/riemann-hypothesis)

The certificate acceptance target is a clean Lean 4.36.0 build of the entry point with a pinned dependency manifest. Run **#print axioms** on each public theorem, the bridge, and the prime-gap theorem. Its permitted logical dependencies are the standard Lean axioms **propext**, **Classical.choice**, and **Quot.sound**, where they occur. In particular a **sorryAx** dependency or any user-defined axiom fails the certificate. The checked theorem names and types, including the unconditional prime-gap implication and classical Theorem 3, are the artifacts to audit. This appendix is a declaration blueprint and the displayed Lean fragment has not been kernel-checked as part of this draft.
