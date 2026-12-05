# The Poisson–Dirichlet Law for Goldbach Complements

## Abstract

Let $N$ tend to infinity through the even integers, and let $p$ be uniform among the primes less than $N$. We prove, conditional on the four preprint inputs listed for Theorem A in Aquila's [§2.2][Aquila] and a zero-free half-plane for Dirichlet $L$-functions, that the decreasing list of logarithms of the prime factors of $N-p$, with multiplicity and divided by $\log N$, converges in law in $\ell^1$ to $\mathrm{PD}(1)$. The convergence is uniform in the factorization of the center. A box of large prime factors admits exact principal-character centering by the Chinese remainder theorem. A positive sieve and reflected graph comparisons then transfer this centering to the unweighted prime average. The half-plane $\Re s>11/12$ suffices after a local change in the logarithmic-derivative argument. Aquila's hypotheses RE1 and RE2 are unnecessary.

<a id="sec-p26-1"></a>
## 1. Introduction, Main Theorem, and Exact Dependency Architecture

Ford, Konyagin and Luca conjectured in *Prime chains and Pratt trees* that the large prime factors of $p-1$, viewed on the logarithmic scale, have the Poisson–Dirichlet law of parameter one. The September 2026 preprint [33] proves the conjectured convergence of the finite joint distributions. The reflected problem places $N-p$ in place of the predecessor and keeps the center $N$ fixed throughout each average. The difference between the two arguments is essential. A fixed-shift estimate whose constants depend on the shift gives no control here. [Ford–Konyagin–Luca, Conjecture 5][FKL] [OpenAI][PP].

In the reflected setting, Gorodetsky and Grimmelt proved an Erdős–Kac law under the weight $2^{\omega(N-p)}$. Their Corollary 1.4 identifies $\mathrm{PD}(2)$ as the parameter any Poisson–Dirichlet limit of that weighted ensemble must have. Aquila's Theorem A and Corollary A.1 give uniform reflected averages of $\tau_k$ for fixed $k\ge3$, respectively with von Mangoldt weights and over primes. The result below concerns the equally weighted probability measure for each even $N\ge4$, and resolves the joint distribution of the ordered factors on the full logarithmic scale under the stated inputs. [Gorodetsky–Grimmelt][GG] [Aquila][Aquila].

For an integer $u\ge1$, write $p_1(u)\ge p_2(u)\ge\cdots$ for its prime factors with multiplicity, and pad the sequence with ones. Write $P^-(u)$ for the least prime factor, with $P^-(1)=+\infty$. All logarithms are natural. The law $\mathrm{PD}(1)$ is the decreasing rearrangement of $V_i\prod_{k<i}(1-V_k)$, where the $V_i$ are independent uniform variables on $(0,1)$.

**Theorem 1.** Assume the four external inputs listed for Theorem A in Aquila's [§2.2][Aquila], specified below. Assume also that for every primitive Dirichlet character, its $L$-function has no zero in $\Re s>7/8$. The same conclusion holds with $\Re s>11/12$, by the radius-$1/64$ refinement in [Section 2](#sec-p26-2). For each even $N\ge4$, let $p$ be uniform among the primes $p<N$. Then
<a id="eq-1"></a>

$$
 X_N=\left(\frac{\log p_i(N-p)}{\log N}\right)_{i\ge1}
 \ \Longrightarrow\ \mathrm{PD}(1)\qquad\text{in }\ell^1
 \tag{1}
$$
uniformly as $N$ tends to infinity through the even integers. In particular, if $d_{\mathrm{BL}}$ is the bounded-Lipschitz distance for the $\ell^1$ metric and $\nu_N$ is the law of $X_N$, then
<a id="eq-2"></a>

$$
 \lim_{T\to\infty}\ \sup_{\substack{N\ge T\\2\mid N}}
 d_{\mathrm{BL}}\bigl(\nu_N,\mathrm{PD}(1)\bigr)=0.
 \tag{2}
$$
This includes centers of the form $2q$ with $q$ prime, primorial multiples, and arbitrary even sequences mixing the two. The theorem uses neither RE1 nor RE2 of Aquila §2.3.

The zero-free assertion includes the Riemann zeta function, viewed as the primitive conductor-one case, and concerns zeros, with the pole at $s=1$ treated separately. Dirichlet GRH supplies the $7/8$ input. The public announcement of Alpöge's Dirichlet GRH proof and independent checks by the Lean kernel, nanoda, con-leche and lean4lean supply one route to that input. Alternatively one may take the half-plane asserted in OpenAI's 30 September 2026 preprint. One may instead take the weaker half-plane asserted by OpenAI on 5 October 2026 and apply [Section 2](#sec-p26-2). The graph inputs are accepted in precisely the cited versions. Treating the theorem as conditional keeps these dependencies explicit. [Alpöge][GRH] [independent Lean checks][GRH-CHECK] [30 September half-plane][QRH7] [5 October half-plane][QRH11].

The four preprint inputs below are those listed for Theorem A, with Aquila's numbering. The separate input by G. Lü, Z. Wang and J. Wu ([28] in Aquila) is listed only for Theorems B–D. The table identifies the two estimates in the Theorem A inventory that the box argument replaces. [Aquila, §2.2 and Appendix A.1][Aquila].

| External inputs in Aquila §2.2 | Box estimates deduced under the listed inputs |
| --- | --- |
| [33] OpenAI, *The Poisson–Dirichlet law for prime predecessors*, 24 September 2026. Lemmas 2.1–2.6 and the determinant-graph part of Theorem 3.1 in §§3–4, including Lemmas 3.2–3.4, Proposition 4.1 and (3.12)–(4.64). We use Aquila's reflected Proposition 3.13 and the block-sieve lemma. | Core Lemma 1 ([Section 3](#sec-p26-3)). Principal-character CRT cancellation with exact box reciprocal density, and a positive truncation bound uniform in the center. |
| [35] OpenAI, *Weighted dilation graphs, smooth shifted primes and totient fibers*, 24 September 2026. Lemma 2.9, Definitions 3.1–3.3, Lemmas 3.4 and 3.6–3.10, Theorems 3.5 and 4.1. Aquila's Proposition 3.20 supplies the large displacement extension of the norm comparison. | Core Lemma 2 ([Section 4](#sec-p26-4)). Reflected box progression remainders and block-sieve extraction for positive box and constant sums. |
| [42] M. N. Walsh, *Shifted convolutions of divisor functions*, arXiv v1. Lemmas 2.1–2.3, 5.2, 6.2 and 7.1 with (7.1)–(7.14). We use the moment and comparison parts, including Lemma 2.3 through its proof on punctured banks. Core Lemma 1 replaces Walsh's Lemma 5.2 by exact principal-character centering. | Core Lemma 3 ([Section 5](#sec-p26-5)). Reflected graph correlation for the box test, the rough-convolution replacement, and selection of active groups by uniform one- and two-group estimates. |
| [21] Hu–Lü–Wang–Wu, *On the higher-order Titchmarsh divisor problem*, arXiv v1. Lemmas 2.1–2.2, divisor progression estimate (3.2), the convolution algebra of §§3 and 5, and selection and damping removal in §§5–6 with (2.7). The elementary progression estimate [(18)](#eq-18) in Core Lemma 2 replaces Hu et al. (3.2), using Core Lemma 1. | Core Lemma 4 ([Section 6](#sec-p26-6)). De-weighting under the prime probability measure with uniform control of the variance and endpoints. |

**Scope of the hypotheses.** Core Lemma 1 and the progression part [(18)](#eq-18) of Core Lemma 2 use elementary counting and standard prime estimates. The rough endpoint part [(19)](#eq-19) additionally uses the common block sieve in [33, Lemma 2.6][PP] and [35, Lemma 2.9][WDG]. The graph comparison in Core Lemma 3 uses [35][WDG], [42][Walsh] and [21][Hu], with the zero-free hypothesis of Theorem 1, in the reflected form proved by [Aquila, §§3.5–3.6][Aquila]. The prime-to-rough convolution replacement invokes [33][PP] through [Aquila, Proposition 3.13][Aquila], with the same zero-free hypothesis. Core Lemma 4 combines these inputs to reach the unweighted prime measure. Uses of the weaker half-plane are justified in [Section 2](#sec-p26-2); RE1 and RE2 play no role.

The bounded statistic, marking and de-weighting have a predecessor in [33, §§6–7][PP]. Other standard ingredients are Mertens' estimates, the prime number theorem, fixed-order divisor moments, character identities and local logarithmic derivatives. The final identification uses the criterion of Arratia, Kochman and Miller as recorded by [Bharadwaj–Rodgers v4][BR4].

<a id="sec-p26-2"></a>
## 2. Restricted Inner-Box Factorial Functions, Global Clamping, and Aquila Proposition 3.13 Compatibility

Put $L=\log N$. Fix a dimension $d\ge1$ and a labeled closed box $B=\prod_{i=1}^d[a_i,b_i]$, where $0<a_i<b_i$ and $\beta=\sum_i b_i<1$. Set $a_*=\min_i a_i$ and $\mathcal I_i=\{q\text{ prime}:N^{a_i}\le q\le N^{b_i}\}$. Let $\mathcal D_N$ be the set of ordered tuples $\mathbf q=(q_1,\dots,q_d)$ with $q_i\in\mathcal I_i$, all $q_i$ distinct and $q_i\nmid N$. Write $D(\mathbf q)=\prod_i q_i$ and define on the positive integers
<a id="eq-3"></a>

$$
 f_N^*(u)=\sum_{\mathbf q\in\mathcal D_N}1_{D(\mathbf q)\mid u},\qquad
 C_N=\sum_{\mathbf q\in\mathcal D_N}\frac1{D(\mathbf q)},\qquad
 G_N(u)=f_N^*(u)-C_N .
 \tag{3}
$$
The sum is over tuples throughout, even when two tuples have the same product. We have $D\le N^\beta$ and $\#\mathcal D_N\le N^\beta$ by counting each slot among all positive integers.

Suppose $M=M_B(u)$ distinct prime factors of $u$ belong to the union of the slots. An admissible tuple is an injection from the $d$ labeled slots into these $M$ factors. Thus, including the case $M<d$,
<a id="eq-4"></a>

$$
 f_N^*(u)\le (M)_d=d!\binom Md,\qquad
 M\le\left\lfloor\frac{\log u}{a_*L}\right\rfloor .
 \tag{4}
$$
If the slots are pairwise disjoint, the count equals $\prod_i M_i$, where $M_i$ counts eligible primes in slot $i$. The same bound holds with the deletion of $q\mid N$ omitted. On $u\le N^2$, in particular on the comparison supports $u\asymp Y_*$ with $Y_*=N^{1+o(1)}$, one can take $M\le\lfloor2/a_*\rfloor$.

If a tuple omitted from $\mathcal D_N$ would have been counted at $u=N-p$, one of its primes $q\mid N$ also divides $N-p$, so $p=q$. Formula [(4)](#eq-4) bounds the whole count at each such prime. The total omitted count over $p<N$ is $O_B(\omega(N))=o(N/L)$, uniformly, since $\omega(N)\le L/\log 2$. This argument also bounds the error with a bounded smoothing factor.

Mertens' theorem bounds $C_N$ by a constant depending on $B$. Fix $B_B\ge1$ so that $|G_N(u)|\le B_B$ for $1\le u\le N^2$ for every sufficiently large $N$. Define
<a id="eq-5"></a>

$$
 F_N(u)=\max\{-1,\min(1,G_N(u)/B_B)\}\quad (u\ge1).
 \tag{5}
$$
Every prime $\ell<N^{a_*}$ is coprime to every $D$ in [(3)](#eq-3), so $f_N^*(\ell u)=f_N^*(u)$ for every positive integer $u$. The same identity holds for $G_N$ and $F_N$. Formula [(5)](#eq-5) therefore agrees with $G_N/B_B$ at the relevant scales and is an admissible globally bounded invariant test for Aquila Proposition 3.13. A hard factor $1_{u<N}$ would destroy this identity when multiplication crosses $N$. The smooth cutoff in $mn/N$ is kept outside the invariant test. In subsequent graph comparisons we may use $\bar G_N=B_B F_N$ globally. All evaluations at the original and comparison scales agree with $G_N$ by [(4)](#eq-4).

For fixed $K$ and $1/10<\alpha_1<\cdots<\alpha_K<1/5$, use the inert banks
<a id="eq-6"></a>

$$
 \mathcal B_i=\{\ell\text{ prime}:e^{L^{\alpha_i}}<\ell\le e^{2L^{\alpha_i}},\ \ell\nmid N\},
 \qquad V_i=\sum_{\ell\in\mathcal B_i}\ell^{-1}.
 \tag{6}
$$
They are disjoint for sufficiently large $N$, below $Z=e^{L^{0.24}}$, and below $N^{a_*}$. Active banks in [Section 5](#sec-p26-5) are above $Z$ and below $y=e^{L^{2/5}}$, hence also below $N^{a_*}$. For either kind of bank the reciprocal mass deleted is at most
<a id="eq-7"></a>

$$
 \sum_{\substack{\ell\mid N\\\ell\text{ in a bank}}}\ell^{-1}
 \le \omega(N)e^{-L^{1/10}} .
 \tag{7}
$$
The same bound applies to the union. For inert banks $V_i=\log 2+o(1)$ uniformly in the center for fixed exponents, by Mertens' theorem and [(7)](#eq-7).

**The radius refinement.** We record the analytic detail that permits use of the weaker half-plane. Fix polynomial bounds $q,P\le N^B$, heights $|t|\le N^D$, and a lower bound $P\ge e^{L^a}$ with $a>0$. Suppose $\Re\rho\le11/12$ for the zeros of primitive Dirichlet $L$-functions. In the local logarithmic-derivative formula of Aquila §3.4 take $C=2$ and $\varepsilon=1/32$, so the radius is $\varepsilon/2=1/64$ around $s=\sigma+iv$ for $15/16\le\sigma\le2$. The closed disk is in $\Re w\ge59/64>11/12$, with clearance $1/192$. The local finite zero sum is empty. The formula for the zeta function includes its pole, and passing from a primitive to an induced character introduces Euler factors at primes dividing the modulus. Their logarithmic derivatives are $O(\sum_{\ell\mid q}\log\ell)=O(\log q)$ on this strip. Consequently
<a id="eq-8"></a>

$$
 -\frac{L'}{L}(s,\chi)-\frac{1_{\chi=\chi_0}}{s-1}
 =O\bigl(\log(q(|v|+3))\bigr)
 \qquad (15/16\le \sigma\le2).
 \tag{8}
$$
The difference on the left continues across the pole. Equivalently one can use the usual local partial-fraction expansion at height $v$. Each nontrivial zero has horizontal distance at least $1/48$ from the strip and there are $O(\log(q(|v|+3)))$ zeros within unit distance in height. This gives the same estimate. The radius $1/32$ would reach to the left of $11/12$ at the contour used here. [Aquila, Lemma 3.10 and §3.4][Aquila] [Tao, local logarithmic derivative][Tao].

For $w$ smooth on a fixed compact subinterval of $(0,\infty)$, put $g_P(x)=w(x)/\log(Px)$ and $\widehat g_P(z)=\int_0^\infty g_P(x)x^{z-1}\,dx$. Mellin inversion on $\Re z=2$, initially with an absolutely convergent Dirichlet series, gives
<a id="eq-9"></a>

$$
 \frac1P\sum_{n\ge1}\Lambda(n)\chi(n)w(n/P)\frac{n^{it}}{\log n}
 =\frac1{2\pi iP}\int_{(2)}
 \widehat g_P(z)P^z\left(-\frac{L'}{L}(z-it,\chi)\right)\,dz .
 \tag{9}
$$
The summand at $n=1$ is interpreted as zero. Move the contour to $\Re z=15/16$. The residue at $z=1+it$ yields $1_{\chi=\chi_0}P^{it}\widehat g_P(1+it)$. For the integral on the new line, the transform is $O(L^C(1+|\Im z|)^{-2})$, by two integrations by parts with the assumed log-power bounds on $w$ and its derivatives. The logarithm in [(8)](#eq-8) is bounded by $O_{B,D}(L+\log(|\Im z|+3))$. The principal polar term is bounded on the new line. The horizontal integrals vanish by these same bounds on contours tending to infinity, and the new vertical contribution is $O(P^{-1/16}L^C)$. The powers $p^\nu\asymp P$, $\nu\ge2$, contribute $O(P^{-1/2}L^C)$. This proves
<a id="eq-10"></a>

$$
 \frac1P\sum_p\chi(p)p^{it}w(p/P)
 =1_{\chi=\chi_0}P^{it}\int_0^\infty\frac{w(x)x^{it}}{\log(Px)}\,dx
   +O(P^{-1/16}L^C).
 \tag{10}
$$
To use a sharp bank endpoint, trim with smooth strips of width $PL^{-B_1}$ and count at most $O(PL^{-B_1}+1)$ integers in a strip. In estimates over characters, this strip weight is accounted for after the character mean squares, so the count pays no factor for the number of characters. Partial summation gives the harmonic form and [(7)](#eq-7) handles the puncturing.

For clarity, the form of Aquila's Lemma 3.12 used here is as follows. Fix $A,B,\delta>0$, take $N^\delta\le M\le N^{1-\delta}$ and an interval $I\subset[M,2M]$, a Dirichlet character $\psi$ modulo $q\le L^B$, and $|t|\le L^B$. Then
$$
 \sum_{m\in I}\psi(m)m^{it}
 \left(1_{m\ {\rm prime}}-\frac{1_{P^-(m)>Z}}{V(Z)\log m}\right)
 \ll_{A,B,\delta} ML^{-A}.
$$
One may insert $1_{(m,N)=1}$ in this sum. To see the comparison, all prime factors of $q$ are below $Z$ for large $N$. CRT and the positive truncation in [Section 3](#sec-p26-3) give $Z$-rough density $V(Z)/\varphi(q)$ in each reduced residue class, with arbitrary log savings on partial intervals. Partial summation absorbs the log-power variation of $m^{it}/\log m$. The character sum kills the nonprincipal density, and the principal contribution is $\int_I x^{it}\,dx/\log x$, also the main term on the prime side by [(10)](#eq-10) and endpoint smoothing. For the optional coprimality mask, a deleted rough integer is divisible by a prime divisor $\ell\mid N$ with $\ell>Z$. For each such $\ell$ there are $O(M/\ell+1)$ candidates, so the rough deletion costs $O(\omega(N)(M/Z+1))$ since $1/(V(Z)\log m)=O_\delta(1)$. The prime deletion costs $O(\omega(N))$. Both bounds are smaller than $ML^{-A}$ for fixed parameters. The uses of the half-plane in Proposition 3.13 and the large-character comparison therefore continue to apply. [Aquila, Lemmas 3.10–3.12 and Propositions 3.13, 3.16, 3.22][Aquila].


<a id="sec-p26-3"></a>
## 3. Principal-Character Bonferroni–CRT Centering and Primorial Stress-Test Bounds

**Core Lemma 1.** At scale $Y=N^{1+o(1)}$ and on a progression whose modulus is coprime to every $D$ in [(3)](#eq-3), the box sum with small-prime marks has principal term exactly $C_N$ times that for the constant function. This holds for the mark and residue conditions described below. For $G_N$ the principal term is consequently zero. The resulting errors are $O_A(YL^{-A})$ per auxiliary condition on the graph comparison scales and $O_A(NL^{-A})$ after summing over all $r\le N^{c_0}$ at $Y=N$, for $0<c_0<\min(a_*,1-\beta)$.

Let $C_N^{\mathrm{all}}$ denote the sum defining $C_N$ with distinctness retained and no deletion of primes dividing $N$. There are at most $1/a_*$ such primes in the slots, and each is at least $N^{a_*}$. Summing their reciprocals in one slot and using Mertens in the others gives
<a id="eq-11"></a>

$$
 0\le C_N^{\mathrm{all}}-C_N=O_B(N^{-a_*}),\qquad
 C_N=\prod_i\log(b_i/a_i)+o_B(1).
 \tag{11}
$$
For the second assertion, the unrestricted slot product has this limit by Mertens. Forcing the primes in any two slots to agree costs at most $\sum_{n\ge N^{a_*}}n^{-2}$ times bounded reciprocal sums in the remaining slots. Sum over pairs of slots. This also proves uniformity in $N$.

For a squarefree selected product $E$, the conditions $E\mid u$ and $r\mid N-u$ are compatible exactly when $(E,r)\mid N$ and then define one class modulo $[E,r]=\operatorname{lcm}(E,r)$. With general assigned residues use agreement modulo $(E,r)$. For weights $\Psi_Y$ supported at scale $Y$ with supremum and variation $O(L^C)$, put $I_Y=\int\Psi_Y$. Sampling the integral on adjacent intervals of length $m$ gives
<a id="eq-12"></a>

$$
 \sum_{u\equiv a\ ({\rm mod}\ m)}\Psi_Y(u)
  = I_Y/m+O(\|\Psi_Y\|_\infty+\operatorname{Var}(\Psi_Y)),\qquad
 I_Y/(D[E,r])-\frac1D\,I_Y/[E,r]=0 .
 \tag{12}
$$
Indeed the condition $D\mid u$ multiplies the modulus of a compatible class by $D$, since $(D,Er)=1$. An incompatible pair contributes zero in both terms. Prime-power conditions of log-power modulus can be kept exactly in the same CRT. Their prime divisors are smaller than the primes in $D$.

Consider mark expressions of the form
<a id="eq-13"></a>

$$
 \sum_{\mathcal L}c(\mathcal L)1_{E_0(\mathcal L)\mid u}
       \prod_{\ell\notin\mathcal L}(1-g_\ell(u\bmod\ell)),\qquad
 R_0=\sum_{\mathcal L}|c(\mathcal L)|/E_0(\mathcal L).
 \tag{13}
$$
All sites $\ell$ are at most $y=e^{L^{2/5}}$, and $O(\log L)$ distinct primes are forced in a selected list. Resolve forced residues before forming the product. For exact-count graph lists, $t_g=O(1)$ primes in each bank $g$ are prescribed and the others are forbidden. Their reciprocal sum, with the bank normalization $V_g^{-t_g}$, is at most one per bank by the product expansion of $V_g^{t_g}$. A bounded tuple test can be included in $c(\mathcal L)$. Even a choice of ordering convention costs at most $\prod_g t_g!=L^{O(1)}$. [Section 4](#sec-p26-4) treats inert marks and their products. Repeated avoidance factors at the same prime combine to one factor $1-\theta_\ell1_{\ell\mid u}$, with $1-\theta_\ell$ the product of their multipliers. The small reflected sieve adds the residue $u\equiv N\pmod\ell$. If $\ell\nmid N$ the two residues are disjoint. If $\ell\mid N$ avoiding both uses just one residue. Thus $0\le g_\ell\le1$, with at most two residue classes of total mean at most $2/\ell$.

Adjacent Bonferroni truncations of a product of numbers $1-g_\ell$ bracket it, as is seen by applying inclusion–exclusion to independent events of probabilities $g_\ell$. Their gap is the elementary symmetric sum of degree $J+1$. In the CRT model its mean over unforced sites is bounded by $S^{J+1}/(J+1)!$, where $S=\sum_\ell\mathbb E g_\ell\le 2\sum_{\ell\le y}1/\ell=(4/5)\log L+O(1)\le\log L$. Thus for $J=\lceil\kappa\log L\rceil,\ \kappa>e$, the positive remainder, before multiplication by the scale integral, is bounded by
<a id="eq-14"></a>

$$
 R_0 S^{J+1}/(J+1)!\ \le\ R_0 L^{-\kappa\log(\kappa/e)} .
 \tag{14}
$$
This uses $(J+1)!\ge((J+1)/e)^{J+1}$. In the $f_N^*$ model multiply the same bound by $C_N$, since each finite term satisfies [(12)](#eq-12). For a signed smooth weight use its absolute value when estimating the remainder. For a signed list coefficient use its absolute value in $R_0$. Extra exact residue conditions can be held fixed before evaluating the model.

For a sum over general $r\le R$, group by $g=(E,r)$, write $r=gk$, and use $[E,r]=Ek$. This gives
<a id="eq-15"></a>

$$
 \sum_{\substack{r\le R\\(E,r)\mid N}}\frac1{[E,r]}
 \le \frac{1+\log R}{E}\tau((E,N))
 \le \frac{1+\log R}{E}2^{\omega(E)}.
 \tag{15}
$$
For assigned residues other than zero the same bound with all $g\mid E$ allowed suffices. The factor $2^{\omega(E)}$ increases the mass of selected sites by at most $2^{O(\log L)}$ and replaces $S$ by at most $2S$ for added sites. Increasing $\kappa$ in [(14)](#eq-14) absorbs these costs and $1+\log R$, with $R\le N^{c_0}$. The factorial denominator in the elementary symmetric bound prevents a factor of the form $(\log L)^{O(\log L)}$. Each site is counted only once. This applies also when $N/\varphi(N)\asymp\log L$ at primorial centers.

The number of choices of sites, lists and assigned residue classes to degree $J+1$, including their bounded or log-power coefficients, is $y^{O(\log L)}=N^{o(1)}$. The rounding errors from [(12)](#eq-12), including those in the adjacent positive bounds, total $N^{\beta+o(1)}$ for a single condition and $N^{\beta+c_0+o(1)}$ for the whole sum over $r$. This proves the lemma by [(14)](#eq-14) and [(15)](#eq-15).

Finally, a source weight of supremum $O(L^{C_w})$ on a support of length $O(Y_*)$ permits deletion of the part of the unit mask coming from $\ell\mid N,\ \ell>y$, at absolute cost
<a id="eq-16"></a>

$$
 O\bigl(L^{C_w}\omega(N)(Y_*/y+1)\bigr).
 \tag{16}
$$
This follows by counting multiples of each $\ell$, and is $O_A(Y_*L^{-A})$ when $Y_*=N^{1+o(1)}$. All remaining primes in the mask are handled by [(13)](#eq-13)–[(14)](#eq-14). In particular no division by a density that decays with the number of center primes is needed. $\square$


<a id="sec-p26-4"></a>
## 4. Reflected Box Progression Remainder and Block-Sieve Extraction

Fix $0<c_0<\min(a_*,1-\beta)$. Write $V(x)=\prod_{\ell\le x}(1-1/\ell)$ over primes. For one inert system [(6)](#eq-6) put $X_\ell(u)=1_{\ell\mid u}$, $k_i=\sum_{\ell\in\mathcal B_i}X_\ell$, and use
<a id="eq-17"></a>

$$
 W(u)=\prod_{i=1}^K V_i^{-1}k_i(u)\varpi^{k_i(u)-1},\qquad\varpi=1/2.
 \tag{17}
$$
A factor with $k_i=0$ is zero. Since $\sup_{n\ge1}n\varpi^{n-1}<\infty$, fixed mark weights and their pairwise products are bounded independently of $u,N$.

**Core Lemma 2 (progression and sifted remainders).** The progression estimate uses only the elementary Bonferroni–CRT argument and standard prime estimates. For $M$ equal to one, a fixed inert mark weight, or a product of two such weights, and for $\Phi\in C_c^\infty((0,1))$, one has
<a id="eq-18"></a>

$$
 \sum_{r\le N^{c_0}}\left|
    \sum_{r\mid N-u}\Phi(u/N)G_N(u)M(u)\right|\ll_A NL^{-A}
 \tag{18}
$$
for every $A>0$, without a reflected-graph or zero-free hypothesis. For the rough endpoint estimate, assume the common block-sieve input [33, Lemma 2.6][PP] or equivalently [35, Lemma 2.9][WDG]. For sufficiently large fixed even $h$, set $\gamma=c_0/(4h+3)$, $z=N^\gamma$, and let $m_W$ be the mean of $W$ under independent Bernoulli marks with probabilities $1/\ell$ at retained sites. Then
<a id="eq-19"></a>

$$
 \limsup_{\substack{N\to\infty\\2\mid N}}
 \frac{L}{Nm_W}
 \left|\sum_u \Phi(u/N)G_N(u)W(u)1_{P^-(N-u)>z}\right|
 \ll_{B,\Phi}e^{-h}/\gamma .
 \tag{19}
$$
The leading constant is independent of $h,K$, the mark systems, and the factorization of $N$.

For a single bank the identity
<a id="eq-20"></a>

$$
 k_i\varpi^{k_i-1}
 =\sum_{\ell\in\mathcal B_i}X_\ell
     \prod_{\substack{v\in\mathcal B_i\\v\ne\ell}}
                       (1-(1-\varpi)X_v)
 \tag{20}
$$
follows by counting occupied sites. In a product of two marks merge repeated forced sites by $X_\ell^2=X_\ell$, replace avoidance factors at forced sites by constants, and combine the remaining factors as in [(13)](#eq-13). Two prescribed sites in one bank contribute reciprocal mass at most $V_i^2+V_i$ before normalization, using distinct choices and the diagonal separately. For two banks that overlap only in part the same argument uses the reciprocal mass of the intersection for the diagonal. Thus $R_0=O_K(1)$. For $1$ use the empty list. The condition $(D,r)=1$ in [Section 3](#sec-p26-3) holds because $r\le N^{c_0}<N^{a_*}$. Equations [(12)](#eq-12)–[(15)](#eq-15) give [(18)](#eq-18).

In the progression $u\equiv N\pmod r$ the occupancy at a retained mark prime is fixed at zero if $\ell\mid r$, and at the other mark sites it has independent parameter $1/\ell$. Omitting the fixed-zero restriction changes the mean by at most $O_{K,b}(\omega(r)e^{-L^{1/10}})$, with $b$ fixed systems. Under the condition of no reflected divisor at most $y$, each retained mark probability is $1/(\ell-1)$, because one nonzero residue is excluded at that site. These coordinates are still independent. In this case the disagreement probability in the coupling with the unconditioned mark model, also allowing comparison with the original unpunctured banks, is at most
<a id="eq-21"></a>

$$
 \sum_{\ell\ge e^{L^{1/10}}}\frac1{\ell(\ell-1)}
     +\sum_{\substack{\ell\mid N\\\ell\ {\rm in\ an\ original\ bank}}}\frac1\ell
 \ll L e^{-L^{1/10}} .
 \tag{21}
$$
Couple using the same uniform variable for each Bernoulli pair. The first sum can be bounded by its sum over integers. Renormalizing the bank masses changes the mean by the same order by [(7)](#eq-7), with a constant depending on $K,b$. In all these comparisons the marks and their products are bounded for fixed $K,b$. The exact conditioned mean $m_W^{(y)}$ in the small-prime-sifted model is therefore $m_W+O_K(L e^{-L^{1/10}})$. To see that $m_W\asymp_K1$, note that the probability of exactly one hit in a bank is $\prod_{\ell\in\mathcal B_i}(1-1/\ell)\sum_{\ell\in\mathcal B_i}1/(\ell-1)$, bounded below, and the banks are independent in the model.

For $r$ supported on $y<\ell\le z$, adjoin $1_{P^-(N-u)>y}$ to the weight by the small reflected sieve in [(13)](#eq-13). The local density of this condition is $V(y)$. Its sites are independent of the CRT condition $r\mid N-u$, which has density $1/r$, including at primes of $r$ dividing $N$. Thus the principal terms for the sums with $f_N^*$ and with $1$ are respectively
<a id="eq-22"></a>

$$
 \frac{N}{r}\Bigl(\int_0^1\Phi\Bigr)V(y)M^{(y)}C_N,\qquad
 \frac{N}{r}\Bigl(\int_0^1\Phi\Bigr)V(y)M^{(y)},
 \tag{22}
$$
where $M^{(y)}$ is the conditional mean just described. The summed error is $O_A(NL^{-A})$ for $r\le z^{4h+2}$. Indeed the truncation in [(14)](#eq-14) uses products at most $y^{O(\log L)}$, and $z^{4h+2}y^{O(\log L)}<N^{c_0}$ at fixed $h$, since $(4h+2)\gamma=c_0-\gamma$. The tails in [(22)](#eq-22) have the factor $1/r$ exactly, so $\sum r^{-1}\ll L$ suffices to sum them. The rounding bounds are those of [Section 3](#sec-p26-3).

The upper and lower block-sieve polynomials from [33, Lemma 2.6], equivalently [35, Lemma 2.9], are supported on squarefree products of primes in $y<\ell\le z$ with $r\le z^{4h+2}$. Their coefficients have modulus at most one and they sandwich the remaining roughness indicator. The local density is $g(\ell)=1/\ell\le1/2$. The bound $\sum_{w<\ell\le w^2}g(\ell)\ll1$ holds with an absolute constant for $w>1$. This follows from the difference of the two Mertens estimates for $w\ge2$, with $1<w<2$ covered by the finite sum up to $4$. The block-sieve mean gap is
<a id="eq-23"></a>

$$
 \sum_r(\lambda_r^+-\lambda_r^-)/r
       \ll e^{-h}V(z)/V(y).
 \tag{23}
$$
The constant is absolute. The full set of primes in that range can be used, since at each one the reflected condition excludes exactly one residue. [OpenAI, Lemma 2.6][PP] [OpenAI, Lemma 2.9][WDG] [Aquila, Lemma 3.9][Aquila].

Take $\Phi\ge0$. Apply the sieve separately to $\Phi f_N^*W$ and $\Phi C_NW$, two nonnegative sequences. Their principal terms coincide by [(22)](#eq-22), so subtraction of the two sandwiches and [(23)](#eq-23) give the absolute bound
<a id="eq-24"></a>

$$
 O_B\biggl(N\biggl(\int_0^1\Phi\biggr)e^{-h}V(z)m_W^{(y)}\biggr)+O_A(NL^{-A}).
 \tag{24}
$$
The displayed leading constant comes from the absolute block gap and $C_N=O_B(1)$. Cutoff derivatives enter only through the summable error, with $\Phi$ fixed. Since $V(z)\asymp(\gamma L)^{-1}$ with an absolute leading constant and $m_W^{(y)}/m_W\to1$ for fixed marks, this proves [(19)](#eq-19). Any real $\Phi$ is a difference of nonnegative smooth cutoffs on a compact interior set. $\square$


<a id="sec-p26-5"></a>
## 5. Reflected Box Graph Correlation and Rough-Convolution Active-Group Selection

Use the two active families of [21, (4.6)] in the form of Aquila §3.6. There are $\asymp\log L$ banks of each type, with uniformly bounded upper and positive lower harmonic masses. Their ranges are $[e^{L^{0.245}},e^{L^{0.249}}]$ and $[e^{L^{0.34}},e^{L^{0.39}}]$. Delete primes dividing $N$. For each resulting bank $g$ set $V_g=\sum_{\ell\in g}1/\ell$. Formula [(7)](#eq-7) preserves the two-sided mass bounds. The banks in the two families are pairwise disjoint, and each is disjoint from every inert bank. For a subfamily $\mathcal P$, use the same symbol for its union of primes, and write $v_{\mathcal P'}$ for $v$ with its full $\mathcal P$-part removed. Set
<a id="eq-25"></a>

$$
 \Omega_{\mathcal P}(u)=\prod_{g\in\mathcal P}
       V_g^{-1}1_{\#\{\ell\in g:\ell\mid u\}=1}.
 \tag{25}
$$
Here and below $g\in\mathcal P$ indexes the selected banks.

**Core Lemma 3 (graph estimate).** Assume the weighted dilation graph estimates of [35][WDG], Walsh v1's complete-list moment bound, Fourier multiplier estimate and separated comparison coefficients [42, Lemmas 2.3, 6.2 and 7.1][Walsh], used via [Aquila's reflected adaptation, §3.6][Aquila], the active-bank construction of [21][Hu], and the absence of zeros of primitive Dirichlet $L$-functions in $\Re s>7/8$ or, using [Section 2](#sec-p26-2), in $\Re s>11/12$. Select at least $c\log L$ banks of each type for a fixed $c>0$. If $T(v)$ is invariant under the selected primes, supported on $P^-(v)>Z$, and $|T(v)|\le C_T L^C\tau_j(v_{\mathcal P'})$ for a fixed $j$ and common fixed constants $C_T,C$, then for every $A>0$,
<a id="eq-26"></a>

$$
 \sum_{0<u<N}\Phi(u/N)W(u)G_N(u)T(N-u)
             \Omega_{\mathcal P}(u)\Omega_{\mathcal P}(N-u)
       \ll_A NL^{-A}.
 \tag{26}
$$
The estimate is uniform in the selection, the center and the permitted $T$, with the other parameters fixed. The source parameters and the bounding constants $C_T,C$ are held fixed throughout this estimate.

**Graph comparison.** Impose the unit masks at both endpoints. If a prime dividing $N$ divides a nonzero target term, it exceeds $Z$. The union of those target multiples has size $O(\omega(N)(N/Z+1))$. The bank weights cost at most a fixed power of $L$, and Cauchy–Schwarz with the fixed second divisor moment makes the omitted sum $O_A(NL^{-A})$. Put $a(u)=W(u)\bar G_N(u)1_{(u,N)=1}$ and $t_0(v)=T(v)1_{(v,N)=1}$. Both are invariant under the selected primes, including the unit masks, since the banks have been punctured.

Here are the details allowing the comparison argument of Aquila Lemmas 3.18–3.21 for these endpoints. For any fixed moment order $s$, any padded product $P_0$ of distinct list primes, and any comparison interval $u\asymp U$, $U=N^{1+o(1)}$, the source moment on $P_0\mid u$ is $O(U/P_0)$ by boundedness. On the target, $P_0\mid v$ gives $\tau_j(v_{\mathcal P'})\le\tau_j(v/P_0)$, and the classical fixed-order divisor moment bounds the corresponding moment by $(U/P_0)L^{O_{s,j,C}(1)}$. Here $P_0=N^{o(1)}$. Normalizing each list by its bank mass gives reciprocal list sum at most one, exactly as in Lemma 3.18. In particular the moment exponents are independent of the padded list length. Lemma 3.19 gives the ideal comparisons on punctured banks, and Proposition 3.20 compares the physical and ideal operators at displacement $-N$. Its coprimality hypothesis is satisfied at every selected prime, and $\log D_{\max}=O(L^{0.39}\log L)=o(L^{0.52})$ at any fixed padded length. Reflect the target coordinate to the negative side for the operator pairing. Its cutoff restricts its absolute value to a size comparable to the positive source coordinate by the interior support of $\Phi$. The same moment bounds apply there.

To use Lemma 3.21, write $\Psi(x)=x\Phi(x)$. Its initial term is $1/N$ times the sum in [(26)](#eq-26) with the unit masks. Each comparison expands into auxiliary big-bank draws $D_1,D_2$, with both products nonempty and with boundedly many draws per bank. Stripping a product $D_R$ of shared lists uses the exact invariance of $a,t_0$, and $\Psi(u/(ND_RD_1D_2))/u$ at $u=D_Rw$ then gives the harmonic factor $1/D_R$. The normalization turns the stripped draws into independent harmonic choices. Inside each comparison, list tests depend only on big banks, and a small bank has exactly one occupied site at each endpoint. For completeness, the square and coincidence exclusions in the stripping use $P_0=N^{o(1)}$, the moment bounds above and the maximal harmonic atom $e^{-L^{0.245}}$. A selected prime dividing both comparison endpoints must divide $ND_1D_2$, hence $D_1D_2$, and is handled by the same divisibility bound. The total coefficient mass and number of separated comparisons are $L^{O(1)}$, with exponent independent of padding. These are the inputs to the proof of Lemma 3.21, whose exact comparison identity now holds for $a,t_0$. Accuracy is chosen first in the graph norm, then in the ideal comparisons. The probe bound precedes the padding choice. [Aquila, Lemmas 3.18–3.19, Proposition 3.20 and Lemma 3.21][Aquila] [Walsh, Lemmas 2.3 and 7.1][Walsh].

**Fourier and character estimates.** Restrict $D_i$ to dyads $[H_i,2H_i)$, put $H=H_1H_2$, $Y_*=NH$, and separate the cutoff by Mellin inversion. There are log-power many dyads, and the discarded Mellin tails save any prescribed log power against the moment bounds. In the notation of Aquila's display 34, the functions $f_1,f_2$ have $L^2$-norm squared $O(Y_*L^C)$, include their respective exact-count list factors, and are supported at scale $Y_*$. The source is a smooth amplitude times $a(u)$ and the source list factor. The Fourier multiplier for the auxiliary products is $m(\vartheta)=\mathbb E[a_1(D_1)b_1(D_2)e(-\vartheta D_1D_2)]$, with $e(x)=e^{2\pi ix}$, where the expectation is with the harmonic laws. Walsh Lemma 6.2, in the form used in Aquila's Fourier reduction, makes it $O_A(L^{-A})$ off $\vartheta=a/q+\lambda/H$ with $q,|\lambda|\le L^{C'}$. Parseval and Cauchy–Schwarz bound the off-arc part. On an arc, averaging over all $N$ lifts of $\vartheta=N\kappa\pmod1$ restricts $u+v$ to multiples of $N$. The differential on that arc is $d\lambda/H$. The comparison normalization $1/Y_*$ then gives $N/Y_*^2$. It suffices, with arbitrary accuracy $A'$, to show
<a id="eq-27"></a>

$$
 \sum_{N\mid u+v} f_1(u)f_2(v)
    e\bigl(a(u+v)/(Nq)+\lambda(u+v)/Y_*\bigr)
       \ll_{A'} (Y_*^2/N)L^{-A'} .
 \tag{27}
$$
The number and integration lengths of the arcs cost only fixed log powers. [Aquila, displays 34–35][Aquila] [Walsh, Lemma 6.2][Walsh].

Absorb the $\lambda$-phase into the cutoffs. Decompose $q=q_0q_1$, where all prime factors of $q_0$ divide $N$ and $(q_1,N)=1$, and put $Q=Nq_0$. Factor the exponential using the coprime denominators $Q,q_1$. For the $Q$ part the identity, for units $X_1,X_2$ modulo $N$, is
<a id="eq-28"></a>

$$
 1_{N\mid X_1-X_2}e(a_0(X_1-X_2)/Q)
   =\frac1{\varphi(Q)}\sum_{\chi\bmod Q}
        \chi(X_1)\overline{\chi(X_2)}
        \sum_{b\bmod q_0}\overline{\chi(1+Nb)}e(a_0bX_2/q_0).
 \tag{28}
$$
Orthogonality forces $X_1\equiv(1+Nb)X_2\pmod Q$, for a unique $b$ precisely when $N\mid X_1-X_2$. This proves the formula with the character sum over $Q$. Use $X_1=u,X_2=-v$. The inner function of $X_2$ can be expanded in characters modulo $q_0$, with coefficient magnitudes at most $q_0$. For the $q_1$-part, split the source by $d_0=(u,q_1)$ and expand on units $u/d_0$ modulo $q_1/d_0$. Its bound and number of terms are log powers. The remaining target $q_1$-phase is included in its coefficients. After these operations use normalized source and target sums $F_\chi,G_\chi$, each divided by $Y_*$. The source twist is $\chi(u)\psi(u/d_0)$, where $\psi$ is modulo $q_1/d_0$. The target twist may include a fixed extra character modulo $q_0$, absorbed in its coefficients. It suffices to bound $\sum_{\chi\bmod Q}|F_\chi G_\chi|$ by any inverse log power, because $N/\varphi(Q)\ll\log\log(3N)$. Here $q_0$ involves only primes already dividing $N$, so $\varphi(Nq_0)=q_0\varphi(N)$.

Choose a selected small bank, which has one source prime and whose labels the tuple tests do not use. Remove squares from that bank. They occur on a set of size $O(Y_*\sum_{\ell\ {\rm in\ bank}}\ell^{-2}+e^{L^{0.249}})$. The source is pointwise log-power bounded. The mean square of this error over characters is therefore negligible by orthogonality, as $Y_*\gg Q$, and Cauchy–Schwarz against the target mean square bounds the error in [(27)](#eq-27). For the remaining source write $u=d_0\ell m$ with $\ell$ the unique prime in the small bank. The variables $d_0$ and $\ell$ are coprime. The condition $(u,q_1)=d_0$, the other list tests, and the invariant source coefficient can all be imposed on $m$ independently of $\ell$. In a dyad $\ell\asymp P$ put $T_*=Y_*/(d_0P)$. Then $T_*/Q=H/(d_0Pq_0)$ exceeds every fixed log power by the separation of the big and small banks.

Mellin separation on this dyad produces a log-power integral of products of a bank-prime sum normalized by $P$ and an $m$-sum normalized by $T_*$, with twists $\chi\psi$ and with harmless factors from $d_0,V_g$. The bank-prime sum has the form in [(10)](#eq-10). The $m$-coefficients have second moment $O(T_*L^C)$. For any coefficients $c_n$ in an interval of length $O(U)$,
<a id="eq-29"></a>

$$
 \sum_{\chi\bmod Q}\left|U^{-1}\sum_n c_n\chi(n)n^{it}\right|^2
 \ll \frac{\varphi(Q)+U}{U^2}\sum_n|c_n|^2 .
 \tag{29}
$$
This follows by grouping $n$ in residue classes and bounding their lengths by $O(1+U/Q)$. Apply it at $T_*$ and $Y_*$, holding $\psi$ and the Mellin heights fixed. For nonprincipal $\chi\psi$, [(10)](#eq-10) bounds the bank factor by any inverse log power. Take that bound outside Cauchy–Schwarz in $\chi$. A sharp bank or dyadic boundary can be trimmed with relative width $L^{-B_1}$. Its factor has supremum $O(L^{-B_1}+P^{-1})$ in the same mean-square argument. Choose $B_1$ after the log-power losses. The conductor $Q(q_1/d_0)$ and the retained heights meet the bounds of [(10)](#eq-10).

The product character is principal only for principal $\chi$ and principal $\psi$, by coprimality of the two moduli. In this stratum the source uses the cutoff, the factor $W\bar G_N$, the exact-count list tests, $(u,N)=1$, and $d_0\mid u,\ (u/d_0,q_1/d_0)=1$. Use the original source sum in this stratum before splitting off $\ell$. The $d_0$-conditions are exact conditions of log-power modulus, all below $N^{a_*}$, and can be incorporated in [(12)](#eq-12). Delete the part of $(u,N)=1$ above $y$ by [(16)](#eq-16), then impose its remaining sites by [(13)](#eq-13). The bounds on the cutoff and its variation are log powers. Punctured active lists and the inert mark are disjoint, so their local products meet [(13)](#eq-13) and [(14)](#eq-14). On this scale $\bar G_N=G_N$, and [(12)](#eq-12) supplies exact cancellation in every finite term. Core Lemma 1 thus gives $F_{\chi_0}=O_A(L^{-A})$ and the target is $O(L^C)$. This is the replacement for Walsh Lemma 5.2. Together the character estimates prove [(27)](#eq-27). With the coefficient losses in the comparison chosen first they prove [(26)](#eq-26). No use of RE1 or RE2 is made in this argument. $\square$


**Rough composite extraction.** Let $z=N^\gamma$ and fix $h$, hence $\gamma>0$. On the support of $\Phi(u/N)$ the complementary variable $v=N-u$ is comparable to $N$. A $z$-rough composite $v$ that is squarefree has $j$ prime factors, $2\le j\le\lfloor1/\gamma\rfloor$, with exactly $j!$ ordered factorizations. The nonsquarefree exceptions have cardinality at most $N\sum_{n>z}n^{-2}=O(N^{1-\gamma})$. Even the convolution multiplicities on these exceptions cost $N^{o(1)}$ by the fixed-order divisor bound. With $\alpha(m)=1_{m>z}1_{m\text{ prime}}$, this gives
<a id="eq-30"></a>

$$
 \sum_{p<N}\Phi((N-p)/N)W(N-p)G_N(N-p)
   = {\sum}_{u}\Phi(u/N)W(u)G_N(u)1_{P^-(N-u)>z}
       -\sum_{j=2}^{\lfloor1/\gamma\rfloor}\frac{S_j(\alpha)}{j!}
       +O(N^{1-\gamma+o(1)}),
 \tag{30}
$$
where $S_j(a)=\sum_u\Phi(u/N)W(u)G_N(u)a^{*j}(N-u)$, and $*$ denotes Dirichlet convolution. The interior support removes primes $p\le z$ for all sufficiently large $N$.

Put $a(m)=1_{m>z}1_{P^-(m)>Z}/(V(Z)\log m)$. In the convolution telescope each prime coefficient in turn to $a$. Group the other $j-1$ factors by product $n$, and split the singled-out factor $m$ and $n$ into dyads. On contributing dyads $MR\asymp N$, $M,R\gg N^\gamma$, and $n$ is $Z$-rough. The coefficient $\beta_n$ has size at most $L^{O_j(1)}\tau_{j-1}(n)$. Truncate this coefficient at $L^C$. Since $\sum_{n\asymp R}|\beta_n|^2\ll R L^{C_j}$, its omitted absolute sum is $O(R L^{C_j-C})$. Multiplication by the trivial absolute $m$-sum and the bounded source costs $O(N L^{C_j-C+O(1)})$ per dyad. Choose $C$ large enough first. The remaining dyadic sums have the form of Aquila Proposition 3.13 (using [33][PP] and the chosen zero-free hypothesis), with $\delta=\gamma/2$ since $M,R\gg N^\gamma$, the interval condition $m>z$, $F=F_N$, $\varpi=1/2$ and the smooth product cutoff $\Phi(1-mn/N)$. The globally invariant test is required on positive arguments only, by the convention in that proposition. There are at most $O(L^2)$ dyadic pairs because each factor range has $O(L)$ dyads. Use the proposition at accuracy $A+3$ to absorb this count, then take $K$ sufficiently large in terms of $\gamma$ and the chosen accuracy. The choice is independent of the mark exponents. It follows, for each prescribed accuracy with the corresponding choice of $K$, that $S_j(\alpha)=S_j(a)+O_A(NL^{-A})$. [Aquila, Proposition 3.13 and §3.7][Aquila].

**Removing the active prime parts from each coefficient.** Let $\mathcal C$ be the union of all active banks and put
<a id="eq-31"></a>

$$
 \widetilde a(m)=
 \frac{1_{P^-(m)>Z}\,1_{m_{\mathcal C'}>z}}
             {V(Z)\log m_{\mathcal C'}} ,
 \tag{31}
$$
interpreted as zero off the two indicated conditions. This is invariant under the primes in $\mathcal C$. For any contributing tuple $\prod m_i\asymp N$ all $m_i>z$. Cover the tuples by $O_j(L^{j-1})$ full dyadic boxes $m_i\in[M_i,2M_i)$, $M_i\ge z/2$, $\prod M_i\asymp N$. Indeed the sums of the dyadic indices range over $O_j(1)$ integers. Choosing $j-1$ indices determines the others up to $O_j(1)$.

At a single dyad of length $\asymp M$, the number of $Z$-rough integers is $O(MV(Z))$. Apply the positive truncation of [(14)](#eq-14) to residues $0\pmod\ell$, $\ell\le Z$, with $r=1$. The floor cost is $Z^{O(\log L)}=N^{o(1)}$, negligible compared to $MV(Z)$. Thus each box has $O(NV(Z)^j)$ rough tuples. The bound for each nonzero coefficient in [(31)](#eq-31) and for $a$ is $(\gamma LV(Z))^{-1}$, so the total absolute weighted tuple mass is $O_{j,\gamma}(N/L)$.

For the tail of the removed part $m_{\mathcal C}=m/m_{\mathcal C'}$, put $\lambda_0=1/\log y$. The function $m_{\mathcal C}^{\lambda_0}$ has a nonnegative divisor expansion with coefficients supported on primes $\le y$, since the increments at each active prime power are nonnegative. Summing each divisor with the bound $2M/d$ gives
<a id="eq-32"></a>

$$
 \#\{m\asymp M:m_{\mathcal C}>e^{\sqrt L}\}
 \ll M e^{-\lambda_0\sqrt L}\prod_{\ell\le y}
                     (1-\ell^{-1+\lambda_0})^{-1}
 \ll M L^C e^{-L^{1/10}} .
 \tag{32}
$$
The last product bound follows from $\ell^{\lambda_0}\le e$ and Mertens. Dropping all other roughness conditions on a box and using its volume shows that these tail tuples, with the indicated coefficient bounds, have mass $O_A(NL^{-A})$ even after summing boxes. Off the tail the difference between $\log m$ and $\log m_{\mathcal C'}$ is at most $\sqrt L$. When both cutoffs hold, the relative weight change is $O_\gamma(L^{-1/2})$, hence costs $O(NL^{-3/2})$ by the total absolute mass bound. A cutoff crossing forces one $\log m_i$ into $[\gamma L,\gamma L+\sqrt L]$. At most $O_j(L^{j-3/2})$ boxes meet this interval for $j\ge2$. Choose the crossing dyadic index in $O(\sqrt L)$ ways, $j-2$ other indices in $O(L^{j-2})$ ways, and the last from the product-scale constraint. Such boxes also cost $O(NL^{-3/2})$. Therefore $S_j(a)=S_j(\widetilde a)+o(N/L)$, uniformly with the fixed marks and $h$.

**Selection in the rough tuples.** In one active bank call it a success when there is exactly one distinct bank prime at each of the endpoints $u=N-\prod m_i$ and $v=\prod m_i$. At an active prime $\ell\nmid N$, a uniformly random vector in $(\mathbb Z/\ell\mathbb Z)^j$ has source and target hit probabilities
<a id="eq-33"></a>

$$
 \alpha_\ell=(\ell-1)^{j-1}/\ell^j,\qquad
 \beta_\ell=1-(1-1/\ell)^j .
 \tag{33}
$$
For the source hit, the first $j-1$ entries are units and the final entry is uniquely determined. For the target hit, at least one entry is zero. The events are disjoint. Different sites are independent in the CRT model.

We give the uniform comparison to this model on the full dyadic boxes. For an active modulus $Q_1$ consisting of a fixed number of sites, and any assignment of residue vectors there, each coordinate constrained to one residue modulo $Q_1$ has, after $Z$-sifting, count
<a id="eq-34"></a>

$$
 \frac{|I_i|}{Q_1}V(Z)
     +O_A\bigl(M_i Q_1^{-1}L^{-A}+N^{o(1)}\bigr).
 \tag{34}
$$
Here $I_i=[M_i,2M_i)$, $|I_i|$ is its length, and $Q_1$ is coprime to all primes up to $Z$. The proof is [(12)](#eq-12) for one coordinate and the two positive adjacent truncations over the small primes. Their local tails have the factor $1/Q_1$, and the raw choices have cardinality $N^{o(1)}$. This estimate also holds when $Q_1$ uses $O(\log L)$ active sites, all $\le y$. Taking products and summing over residue vectors gives the CRT probability times $(\prod_i |I_i|)V(Z)^j$, with relative-to-density error $O_A(L^{-A})$ and absolute rounding $N^{1-\gamma+o(1)}$. For the first bound multiply the per-coordinate relative errors at the same permitted residue assignment before summing. For rounding there are at most $Q_1^j=N^{o(1)}$ assignments and the smallest side is $\gg N^\gamma$.

For success in one or two specified banks, prescribe one source and one different target site per bank, and forbid either hit at the remaining sites in those banks. Adjacent Bonferroni truncations at any fixed degree $J_0$ involve finitely many extra sites. The total prescribed mass is $O_j(1)$ by [(33)](#eq-33) and the harmonic bank bounds. The sum of exclusion probabilities in the one or two banks is bounded by a constant depending on $j$. Formula [(34)](#eq-34), summed over all prescribed labels and over terms in these truncations, has summed rounding $N^{1-\gamma+o(1)}$. Its relative log-power errors are multiplied only by the sums of products of the local densities, bounded at fixed $J_0$. The degree $J_0+1$ model tail is $O_j(C_j^{J_0+1}/(J_0+1)!)$. First letting $N$ grow and then $J_0$ grow proves uniform $o(1)$ error in the success probabilities of one or two specified banks among the rough tuples. In particular the total number of rough tuples is $(1+o(1))(\prod_i|I_i|)V(Z)^j$.

The probability of success in bank $g$ in the independent model is
<a id="eq-35"></a>

$$
 \prod_{\ell\in g}(1-\alpha_\ell-\beta_\ell)
 \sum_{\substack{p,q\in g\\p\ne q}}
 \frac{\alpha_p\beta_q}
 {(1-\alpha_p-\beta_p)(1-\alpha_q-\beta_q)}
 =jV_g^2e^{-(j+1)V_g}+o(1).
 \tag{35}
$$
Indeed $\alpha_\ell=\ell^{-1}+O_j(\ell^{-2})$, $\beta_\ell=j\ell^{-1}+O_j(\ell^{-2})$, and $\sum_{\ell\in g}\ell^{-2}=o(1)$ uniformly. This is bounded below by a positive constant depending on $j$. The two-bank model factors exactly, so actual distinct-bank covariances are $o(1)$ uniformly. In each family, if $n_g\asymp\log L$ denotes the number of banks, the mean number of successes is $\gg_j n_g$, and its variance is $O(n_g)+o(n_g^2)$. Chebyshev shows that all but $o(1)$ of the rough tuples have at least $c\log L$ successes in each family, for a fixed $c>0$ depending on $j$. The exceptional fraction is uniform over the dyadic boxes. Multiplying by the box coefficient bound, by bounded $W,G_N,\Phi$, and summing the $O_j(L^{j-1})$ boxes shows their total contribution is $o(N/L)$.

It remains to bound the sum retaining the successful tuples. Write $I_g(u,v)$ for the indicator of success in bank $g$. For a family of size $n_g$, the condition of at least $r_0$ successes equals
<a id="eq-36"></a>

$$
 \sum_{\substack{J\subseteq\{1,\ldots,n_g\}\\ |J|\ge r_0}}
   \prod_{g\in J}I_g\,\prod_{g\notin J}(1-I_g).
 \tag{36}
$$
Expansion bounds the total absolute coefficient by $\sum_{|J|\ge r_0}2^{n_g-|J|} \le \sum_{J\subseteq[n_g]}2^{n_g-|J|} =3^{n_g}$, where $[n_g]=\{1,\ldots,n_g\}$. Collecting like terms gives the Boolean expansion of [Hu et al., (5.18)][Hu]. Every surviving monomial keeps at least $r_0$ banks. Apply this in each family, with total mass $3^{O(\log L)}$.

For the evaluation of a monomial select its $r$ banks $\mathcal P$. Discard active-prime squares at either endpoint. For the unexpanded convolution the number of exceptional $u$'s or $v$'s is $O(N\sum_{\ell>Z}\ell^{-2}+y)$, and their weighted contribution is smaller than every log power by the pointwise mark bound and Cauchy–Schwarz with the fixed-order divisor moment. The same proof applies to the stripped convolution multiplied by the normalized exact-count marks, even after all log-power coefficient losses. Within the monomial, on squarefree selected records each unique target prime can be assigned to any of the $j$ ordered factors. Removing the selected primes from the factors gives a factorization of $v_{\mathcal P'}$. Conversely any factorization of $v_{\mathcal P'}$ and any assignment gives one original tuple. By [(31)](#eq-31) the coefficient product is identical for all $j^r$ assignments. Hence on this event
<a id="eq-37"></a>

$$
 \widetilde a^{*j}(v)=j^r T(v),\qquad
 T(v)=\widetilde a^{*j}(v_{\mathcal P'}),\qquad
 \prod_{g\in\mathcal P}I_g=
 \Bigl(\prod_{g\in\mathcal P}V_g^2\Bigr)
             \Omega_{\mathcal P}(u)\Omega_{\mathcal P}(v).
 \tag{37}
$$
In particular $T$ is invariant under the selected primes, vanishes unless $P^-(v)>Z$, and is bounded by $(\gamma LV(Z))^{-j}\tau_j(v_{\mathcal P'})$. This is an invariant stripped convolution. Use [(26)](#eq-26) for each monomial. The factors $j^r$, the products of bank masses and the total Boolean coefficient mass cost fixed powers of $L$, all absorbed by the arbitrary accuracy in [(26)](#eq-26). This shows $S_j(\widetilde a)=o(N/L)$ after restoring the failure and square errors. Together with [(30)](#eq-30) and [(19)](#eq-19) we obtain for each fixed suitable $h$ and $K$
<a id="eq-38"></a>

$$
 \limsup_{\substack{N\to\infty\\2\mid N}}
 \frac{L}{Nm_W}
 \left|\sum_{p<N}\Phi((N-p)/N)W(N-p)G_N(N-p)\right|
 \ll_{B,\Phi}e^{-h}/\gamma .
 \tag{38}
$$
This leading constant is the one from the rough endpoint sieve. The estimates for the composite terms vanish in the displayed limit even after division by $m_W\asymp_K1$.


<a id="sec-p26-6"></a>
## 6. Uniform Reflected De-Weighting across Arbitrary Even Sequences

**Core Lemma 4 (uniform de-weighting).** Assume all hypotheses of Core Lemma 3 ([Section 5](#sec-p26-5)). Assume also the common block sieve [33, Lemma 2.6][PP] and [35, Lemma 2.9][WDG], the determinant input of [33][PP] via Aquila's Proposition 3.13, and the convolution input of [21][Hu]. Then for every fixed inner box $B$,
<a id="eq-39"></a>

$$
 \sum_{p<N}G_N(N-p)=o_B(N/L)
 \qquad(N\to\infty,\ 2\mid N),
 \tag{39}
$$
with a uniform threshold among even integers.

Take a smooth interior cutoff $0\le\Phi\le1$. For fixed $h$ choose $K$ for [(38)](#eq-38). For any fixed positive integer $b$ choose $b$ disjoint systems of $K$ exponent bands in $(1/10,1/5)$, all exponents distinct, and form their weights $W_a$ and unconditioned means $m_a$, for $1\le a\le b$. They are disjoint for all sufficiently large $N$. Set
<a id="eq-40"></a>

$$
 \mathcal W_b(u)=b^{-1}\sum_{a=1}^b W_a(u)/m_a,\qquad
 H_b(u)=(\mathcal W_b(u)-1)^2.
 \tag{40}
$$
In the independent Bernoulli model the normalized weights have mean one, are independent, and have uniformly bounded second moments for fixed $K$. Hence $\mathbb E H_b=O_K(b^{-1})$. In the model conditioned by the small reflected sieve its expectation has the same bound with an added $O_{K,b}(L e^{-L^{1/10}})$, by [(21)](#eq-21). This uses comparisons of the means of $1,W_a,W_aW_c$, including the case $a=c$.

To transfer this variance to primes with a constant independent of the main sieve depth $h$, apply [(22)](#eq-22)–[(23)](#eq-23) to the nonnegative sequence $\Phi H_b$, with a separate fixed admissible even depth $h_0$ and $\gamma_0=c_0/(4h_0+3)$. Its progression main term is obtained by expanding [(40)](#eq-40) as a linear combination of the three types of sequences in [(22)](#eq-22), with $f_N^*$ absent. The upper sieve is applied to $H_b$ itself. The upper polynomial in the model has mean $\le (1+O(e^{-h_0}))V(N^{\gamma_0})/V(y)$ by its sandwich and [(23)](#eq-23). Every prime in the support exceeds $N^{\gamma_0}$ for sufficiently large $N$. The resulting bound is
<a id="eq-41"></a>

$$
 \limsup_{\substack{N\to\infty\\2\mid N}}
     \frac{L}{N}\sum_{p<N}\Phi((N-p)/N)H_b(N-p)
       \ll_{B,\Phi,K} b^{-1}.
 \tag{41}
$$
The fixed $\gamma_0$ enters the constant, which is independent of the main $h$ at fixed $K$. The signs in the expansion of $H_b$ cause no loss, since its positive sieve sees their common model combination and the finitely many remainder terms vanish at fixed $b$.

Bound $|G_N|$ by $B_B$ on the prime support. Cauchy–Schwarz and $\pi(N-1)\ll N/L$ show from [(41)](#eq-41) that the limsup error in replacing the unweighted average by its $\mathcal W_b$-weighted version is $O_{B,\Phi,K}(b^{-1/2})$ in $L/N$ units. For the weighted average apply [(38)](#eq-38) separately to each $W_a/m_a$. Thus
<a id="eq-42"></a>

$$
 \limsup_{\substack{N\to\infty\\2\mid N}}
 \frac{L}{N}\left|\sum_{p<N}\Phi((N-p)/N)G_N(N-p)\right|
 \ll_{B,\Phi}e^{-h}/\gamma+O_{B,\Phi,K}(b^{-1/2}).
 \tag{42}
$$
Take the limsup over all even $N$ with $h,K,b,\Phi$ fixed, then $b\to\infty$ at fixed $K,h$, and then $h\to\infty$. Each finite collection of systems has a common $N$-threshold independent of factorization. The leading bound from [(38)](#eq-38) is independent of $K$ and $h$, so $e^{-h}/\gamma=(4h+3)e^{-h}/c_0$ tends to zero.

Finally, for $0<\eta<1/4$ choose a smooth $\Phi\in[0,1]$ supported in $(0,1)$ and equal to one on $[\eta,1-\eta]$. The omitted primes have $p\le\eta N$ or $(1-\eta)N\le p<N$. For fixed $\eta$, the prime number theorem gives $\limsup_{N\to\infty,\,2\mid N}(L/N)\#\{\text{omitted primes}\}\le 2\eta$. The box test is bounded, so after [(42)](#eq-42) take $\eta\downarrow0$ to prove [(39)](#eq-39). All bounds before the $N$-limit are uniform over its factorization. In particular the common thresholds apply along even sequences with arbitrarily interspersed prime and primorial-rich centers. $\square$

<a id="sec-p26-7"></a>
## 7. From Inner-Box Factorial Lower Limits to Full $\ell^1$ Weak Convergence to $\mathrm{PD}(1)$

For a summable vector $x=(x_i)_{i\ge1}$ of nonnegative numbers let $\mathcal F_B(x)$ count ordered choices of distinct indices $i_1,\ldots,i_d$ satisfying $x_{i_k}\in[a_k,b_k]$. This treats occurrences of a prime factor as different indices. In the distinct-prime count of [(3)](#eq-3) after reinstating primes dividing $N$, a difference from the occurrence count can arise only if some $q\ge N^{a_*}$ has $q^2\mid u=N-p$. The injection $p\mapsto u$ and the uniform bound in [(4)](#eq-4), equally valid with multiplicity on $u<N$, yield
<a id="eq-43"></a>

$$
 \frac1{\pi(N-1)}\sum_{p<N}
       \left|\mathcal F_B(X_N)-f^{\rm dist}_N(N-p)\right|
 \ll_B\frac{\sum_{n\ge N^{a_*}}\lfloor (N-1)/n^2\rfloor}{\pi(N-1)}
 \ll_B\frac{N^{1-a_*}}{\pi(N-1)}=o(1).
 \tag{43}
$$
Here $f_N^{\rm dist}$ denotes the count allowing primes dividing $N$, and $X_N$ inside the sum is evaluated at the indicated $p$. By the deletion bound in [Section 2](#sec-p26-2), [(11)](#eq-11), [(39)](#eq-39), and the prime number theorem,
<a id="eq-44"></a>

$$
 \mathbb E\mathcal F_B(X_N)\ \longrightarrow\ \prod_{i=1}^d\log(b_i/a_i).
 \tag{44}
$$
This proof gives the statement with overlapping as well as disjoint slots.

For $u>1$ define the full-mass vector $Y_N=(\log p_i(u)/\log u)_i$. At $u=1$ take $Y_N=(1,0,\ldots)$. Then $\|Y_N\|_1=1$, and for every fixed $\delta>0$
<a id="eq-45"></a>

$$
 \Pr(u<N^{1-\delta})\le N^{1-\delta}/\pi(N-1)=o(1),\qquad
 \|X_N-Y_N\|_1=1-\log u/L.
 \tag{45}
$$
The norm identity also holds at $u=1$. Thus the expected norm difference tends to zero by bounding it by $\delta+\Pr(u<N^{1-\delta})$. Choose $\epsilon>0$ small enough for the box $B_\epsilon=\prod_i[a_i+\epsilon,b_i-\epsilon]$ to be nonempty. If $\delta>0$ satisfies $\delta\max_i b_i\le\epsilon$, then on the good event $u\ge N^{1-\delta}$, a log-$N$ factor in a slot of $B_\epsilon$ lies in the corresponding slot of $B$ after rescaling by $L/\log u$. The bad-event loss is bounded by [(4)](#eq-4) times its probability. Using [(44)](#eq-44) first on $B_\epsilon$, then sending $\epsilon\downarrow0$, proves
<a id="eq-46"></a>

$$
 \liminf_{\substack{N\to\infty\\2\mid N}}\mathbb E\mathcal F_B(Y_N)
 \ \ge\ \prod_{i=1}^d\log(b_i/a_i).
 \tag{46}
$$

For clarity we show why the open-simplex lower bounds leave no missing probability in size-biased sampling. Let $s_i=t_1+\cdots+t_i$, $s_0=0$, and $\Delta_d=\{t_i>0,\ s_d<1\}$. Sample $d$ indices successively without replacement from a mass-one vector, with probability proportional to the remaining masses. If the mass is exhausted, complete the observation by zeros. At an ordered tuple in $\Delta_d$ the selection probability is
<a id="eq-47"></a>

$$
 w_d(t)=\prod_{i=1}^d \frac{t_i}{1-s_{i-1}} .
 \tag{47}
$$
The lower bounds [(46)](#eq-46) are the box integrals of the factorial density $\prod_i dt_i/t_i$ on $\Delta_d$ for pairwise disjoint slots. Multiplication by $w_d$ gives a probability density, since the change of variables $v_i=t_i/(1-s_{i-1})$ is a bijection from $\Delta_d$ to $(0,1)^d$, with triangular inverse $t_i=v_i\prod_{k<i}(1-v_k)$ and Jacobian $\prod_i(1-s_{i-1})$. Accordingly
<a id="eq-48"></a>

$$
 \int_{\Delta_d} w_d(t)\prod_i\frac{dt_i}{t_i}
   =\int_{\Delta_d}\prod_i\frac{dt_i}{1-s_{i-1}}
   =\int_{(0,1)^d}dv_1\cdots dv_d=1 .
 \tag{48}
$$
The limiting density gives zero mass to coordinate diagonals and to the simplex boundary.

To turn the calculation into a lower bound for size-biased laws, take any continuous nonnegative test compactly supported in $\Delta_d$ away from the diagonals. Approximate its product with $w_d$ from below using a finite grid of separated closed subboxes lying in $\Delta_d$, each with disjoint coordinate intervals. Use small gaps between subboxes so their indicators are disjoint. The test and density are continuous on this compact set, so lower Riemann sums tend to the integral as the mesh and then the gaps tend to zero. Formula [(46)](#eq-46) bounds the liminf of the expectation of each weighted box count from below by its integral. For a nonnegative continuous function on the full closed simplex, approximate its restriction by such compactly supported tests. Equation [(48)](#eq-48) then shows that the lower bound for the integral of the constant one already accounts for the full probability. More explicitly every weak subsequential limit on the compact closed simplex dominates the density on the open simplex off the diagonals, and both have mass one, so they coincide. There is no residual mass on the boundary or at zero. The variables $v_i$ under this density are independent uniforms.

The hypotheses of Bharadwaj–Rodgers v2 Lemma 11, equivalently v4 Lemma 13, are now satisfied. The vector $Y_N$ is in descending order, has exact mass one, and [(46)](#eq-46) holds in every dimension for disjoint closed slots with positive lower endpoints and upper sum less than one. Their criterion gives convergence of all finite-dimensional descending marginals to $\mathrm{PD}(1)$. The size-biased calculation explains the mass saturation underlying the criterion. [Bharadwaj–Rodgers v2, Lemma 11][BR2] [v4, Lemma 13][BR4].

Let $Y$ have law $\mathrm{PD}(1)$, and let $P_m$ retain the first $m$ coordinates and set the others to zero. The stick-breaking sequence has total one almost surely, since its residual after $m$ breaks decreases and has expectation $2^{-m}$. For every bounded 1-Lipschitz function $F$ on $\ell^1$,
<a id="eq-49"></a>

$$
 \left|\mathbb EF(Y_N)-\mathbb EF(P_mY_N)\right|
 \le 1-\sum_{i=1}^m\mathbb EY_{N,i}
 \ \longrightarrow\ \mathbb E\|Y-P_mY\|_1 .
 \tag{49}
$$
Here the expectation in the middle converges by finite-dimensional convergence of the bounded coordinates. For fixed $m$, $P_mY_N$ converges in law to $P_mY$. The right-hand side of [(49)](#eq-49) tends to zero as $m\to\infty$. This yields weak convergence in $\ell^1$. By [(45)](#eq-45) the log-$N$ vectors have the same limit. The proof applies along every sequence of even integers tending to infinity. If [(2)](#eq-2) failed, a subsequence would violate bounded-Lipschitz convergence, which metrizes weak convergence on the separable space $\ell^1$. This proves Theorem 1. $\square$


<a id="sec-p26-8"></a>
## 8. Reproducible Numerical Verification on Prime and Primorial-Rich Even Centers

The experiments enumerate every prime $p<N$ and factor every $N-p$. At each nominal scale, the prime center is twice the largest prime at most half the nominal center. The primorial-rich center is the nearest multiple of $17\#=510510$. In increasing nominal scale and alternating type, the actual centers are as follows.

| Center type | $N$ | Prime $q$ or multiplier of $17\#$ | $\pi(N-1)$ |
| --- | ---: | ---: | ---: |
| $2q$ | 1,999,966 | 999,983 | 148,930 |
| $17\#$ multiple | 2,042,040 | 4 | 151,844 |
| $2q$ | 19,999,982 | 9,999,991 | 1,270,606 |
| $17\#$ multiple | 19,909,890 | 39 | 1,265,205 |

Write $A=[0.12,0.25]$, $B'=[0.24,0.34]$, $C=[0.32,0.40]$, $H_1=[0.55,0.70]$, and $H_2=[0.70,0.85]$. Each row is an inner box. A repeated slot counts ordered distinct occurrences, so $A\times A$ is the second factorial moment. The empirical value is the exact integer sum divided by $\pi(N-1)$, rounded for display. The prediction is the integral of the $\mathrm{PD}(1)$ factorial density on the corresponding inner box.
<a id="eq-50"></a>

$$
 \widehat M_N(I_1\times\cdots\times I_d)
   =\frac1{\pi(N-1)}\sum_{p<N}\mathcal F_{I_1\times\cdots\times I_d}(X_N),
 \qquad
 M_{\mathrm{PD}(1)}(I_1\times\cdots\times I_d)
   =\prod_{i=1}^d\log(b_i/a_i).
 \tag{50}
$$

| Slots | $\mathrm{PD}(1)$ | $1,999,966$ | $2,042,040$ | $19,999,982$ | $19,909,890$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $A$ | 0.73396918 | 0.66700463 | 0.20590211 | 0.59928570 | 0.33264412 |
| $B'$ | 0.34830669 | 0.31748472 | 0.32463581 | 0.33837397 | 0.33822266 |
| $C$ | 0.22314355 | 0.20848721 | 0.20903032 | 0.22057428 | 0.22039037 |
| $H_1$ | 0.24116206 | 0.23811186 | 0.25047417 | 0.23942827 | 0.24208725 |
| $H_2$ | 0.19415601 | 0.19217753 | 0.13976186 | 0.19231768 | 0.16655167 |
| $A\times A$ | 0.53871075 | 0.49910696 | 0.05064408 | 0.39079148 | 0.12186326 |
| $A\times H_1$ | 0.17700552 | 0.15092997 | 0.03707753 | 0.13845205 | 0.05925680 |
| $B'\times C$ | 0.07772239 | 0.06622574 | 0.07325281 | 0.07460849 | 0.07672116 |
| $A\times B'\times C$ | 0.05704584 | 0.04025381 | 0.01253260 | 0.04247422 | 0.01789275 |

The small band $A$ reveals the center dependence at these scales. At $N=2,042,040$ the primes $7,11,13,17$ in the band divide $N$, and at $N=19,909,890$ the band still contains the center primes $11,13,17$. Each can divide a complement only when $p$ is that prime. The following values are the reciprocal masses in the band after deletion, and the exact counts of distinct-prime occurrences and prime factors counted with multiplicity.

| $N$ | Punctured reciprocal mass in $A$ | Distinct-prime total in $A$ | Occurrence total in $A$ |
| ---: | ---: | ---: | ---: |
| 1,999,966 | 0.55939053 | 90,876 | 99,337 |
| 2,042,040 | 0.18987769 | 30,004 | 31,265 |
| 19,999,982 | 0.53766656 | 720,972 | 761,456 |
| 19,909,890 | 0.31101086 | 406,993 | 420,863 |

These diagnostics explain why moments with one or two $A$ slots can be far from their limits. The comparison in [(11)](#eq-11) controls the deletion uniformly when the smallest slot prime grows, and [(43)](#eq-43) separately controls multiplicity. The upper large-prime box $H_2$ contains none of the displayed primorial primes. For this box the possible cofactor $u/q$ is particularly short. If it contains a prime divisor $\ell\mid N$, a prime $p=N-u$ forces $p=\ell$. That finite-scale constraint on the cofactor remains even when the observed large prime $q$ is itself retained. The experiments make no claim of a finite-scale rate in [(1)](#eq-1).

## Appendix A. Lean 4.36.0 Finite-Core Certificate

The checked sources are `lean/FareyGoldbach/GoldbachComplementsPD1.lean` and `lean/tests/RouteP26Audit.lean`. The main source has 2,675 lines and exports 298 public declarations, including 202 public theorems. The audit counts declarations owned by the certificate module and excludes private and internal names from the public catalog. This includes generated public declarations. The 246-line audit source lists 146 named source theorems and locks the catalog with the 64-bit signature fingerprint `15160554120726067550`. The line ranges below are inclusive and refer to the main source. Each namespace is nested under `FareyGoldbach.GoldbachComplementsPD1`.

| Namespace | Source lines | Representative declarations and checked content |
| --- | --- | --- |
| `Bonferroni` | 10–453 | `odd_truncate_upper`, `even_truncate_lower`, and `successive_truncations_gap` prove the adjacent truncation bounds and their gap. Parity counts the retained terms, starting with the degree-zero term. `weighted_ceiling_cutoff_decay` gives the logarithmic tail estimate, and `halfPlane_radius` checks the two rational radii. |
| `BoxCRT` | 455–1065, 1950–2126 | `orderedInjections_exact`, `card_tupleProduct_fiber_le`, and `fStar_mul_smallPrime` cover the tuple bounds and marking invariance. `crt_compatible`, `crt_uniqueClass`, and `principal_pair_cancellation` check the finite CRT reduction. `deletion_error` and `fStar_le_occurrenceBoxes` handle puncturing and passage to occurrence counts. |
| `StickDensity` | 1069–1418 | `weight_mul_factorialDensity` checks the cancellation in [(48)](#eq-48). `conditionalDensity_integral` and `simplexIntegral_weightedFactorialDensity` normalize the density by recursive one-dimensional interval integration. `volume_diagonal` gives the null diagonal, and `norm_sub_l1Truncate_of_mass_one` gives the full-mass tail identity. |
| `InnerBoxes` | 1420–1947, 2129–2301, 2304–2443, 2446–2674 | `fourStage_tendsto`, `meanScaleError_tendsto`, `CN_tendsto_boxDensity`, and `normalizedLaw_boxLower` check the uniform thresholds and transfer to full-mass box lower limits. `weak_of_finiteDimWeak` and `weak_goldbachLaw_of_normalizedLaw` give the upgrades to the weak topology and the log-center normalization. |

**Formal conclusion.** Lean's `L1` is `lp (fun _ : ℕ => ℝ) 1`. For even $N≥4$, the measure `goldbachLaw N` is obtained by uniform prime sampling and the log-center normalization. The prime sample is empty at $N=2$. To define the law there, `primeLaw` (lines 2164–2168) evaluates the given sampling map at $p=0$ and uses the resulting point mass. In Mathlib's weak topology on `ProbabilityMeasure L1`, `goldbach_complements_pd1` (lines 2654–2658) proves convergence of this law to the supplied measure `μ` under the filter `atTop ⊓ 𝓟 {N | Even N}`. The theorem `goldbach_complements_pd1_along` (lines 2666–2672) gives the same weak limit for any sequence tending to infinity and eventually even.

**Explicit analytic premises.** The theorem takes `ZeroFreeHalfPlaneInput σ` for primitive Dirichlet characters with the principal pole excluded, and `ReflectedBoxFamily σ` for the reflected box-level estimates. The latter supplies a cutoff comparison, the marked correlation bound, and a de-weighting error bound. The passage from the 2026 graph estimates to these bounds is part of the analytic argument in the paper. The formal radius comparison checks the rational inequalities used there, while the logarithmic-derivative argument remains analytic. The two prime distribution premises are `PrimeNumberTheoremStrip primeStripMass` for endpoint strips and `PrimeBandInput` for the harmonic prime-band limit. The target is given by `PD1Law μ`, which specifies decreasing mass-one support and the separated-box factorial moments, and `BharadwajRodgersCriterion μ`, which supplies the finite-dimensional convergence criterion. These are named hypotheses of the checked conditional assembly.

**Witnesses for `ReflectedBoxFamily`.** Fix a box $B$ satisfying `Separated B`. For dimension zero the empty tuple contributes one to both $f_N^*$ and $C_N$, so the centered statistic and both witnesses are zero. In positive dimension, Lean's `band` imposes the closed inequalities $N^{a_i}\le q_i\le N^{b_i}$. The ambient bound $q_i\le N$ is redundant since $b_i<1$. Thus the distinct, punctured tuple count and reciprocal sum in `GN` give exactly $G_N$ on even $N\ge4$. Choose $c_0$ as in the progression estimate. For each $0<\eta<1/4$ choose $\Phi_\eta\in C_c^\infty((0,1))$ with $0\le\Phi_\eta\le1$ and $\Phi_\eta=1$ on the closed interval $[\eta,1-\eta]$. For example, take the product of $\theta(2x/\eta-1)$ and $\theta(2(1-x)/\eta-1)$ for a fixed smooth step $\theta$ that is zero on $(-\infty,0]$ and one on $[1,\infty)$, with $0\le\theta\le1$. In particular $1-\Phi_\eta((N-p)/N)$ is bounded by the indicator of $p<\eta N$ or $N-p<\eta N$, the strict inequalities used in `primeStripMass`.

For Lean's index $h\in\mathbb N$, write $r_h=(8h+11)e^{-2(h+1)}$ for `sieveRate h`. Let $A_{B,\eta}$ be a nonnegative constant in [(38)](#eq-38) for $\Phi_\eta$, independent of the actual sieve depth, $K$, and the mark systems. The argument for [(24)](#eq-24) supplies this constant, since the convolution remainders vanish in [(38)](#eq-38). Choose an admissible even sieve depth $H=H(\eta,h)$ with $H\ge 2(h+1)$ and $A_{B,\eta}(4H+3)e^{-H}/c_0\le r_h$. Such an $H$ exists since $(4H+3)e^{-H}\to0$ and $r_h>0$. Fix $K$ admissible for [(38)](#eq-38) at this depth before choosing any mark systems. For Lean's index $b\in\mathbb N$ choose $b+1$ systems as in [(40)](#eq-40), with all exponents distinct. These systems are simultaneously disjoint for all sufficiently large $N$.

For even $N\ge4$ sufficiently large for the chosen systems, set the two witnesses to

$$
\begin{aligned}
\operatorname{interior}(\eta,N)
 &= \frac1{\pi(N-1)}\sum_{p<N}\Phi_\eta((N-p)/N)G_N(N-p),\\
\operatorname{marked}(\eta,h,b,N)
 &= \frac1{\pi(N-1)}\sum_{p<N}\Phi_\eta((N-p)/N)G_N(N-p)\mathcal W_{b+1}(N-p).
\end{aligned}
$$

The interior formula is independent of $h,b$ and is defined for every even $N\ge4$. Extend the witnesses by zero wherever their defining parameters or weights are unavailable. The pointwise bound $|G_N|\le B_B$ and the support of $1-\Phi_\eta$ give `|centeredAverage B N - interior η N| ≤ B_B * primeStripMass η N` for all sufficiently large even $N$.

The prime number theorem gives $N/(L\pi(N-1))\to1$. With the chosen half-plane hypothesis in force, apply [(38)](#eq-38) to each of the $b+1$ normalized weights and take their average. The limsup of the absolute marked average is at most $r_h$, by the choice of $H$. Consequently `markedEstimate` holds with $C=1$, fixed before $\eta,h,b$ and any positive slack $\delta$ are quantified. The block-sieve variance transfer [(41)](#eq-41) needs no half-plane hypothesis. Together with Cauchy–Schwarz, using $\pi(N-1)^{-1}\sum_{p<N}\Phi_\eta((N-p)/N)\le1$, it bounds the limsup of the absolute difference of the witnesses by $C_{B,\eta,h}(b+1)^{-1/2}$. In this estimate $K$ was fixed before $b$, so the constant is independent of $b$, and $(b+1)^{-1/2}$ is exactly `markRate b`. Each limsup is over all even centers. For any $\delta>0$ the corresponding bound plus $\delta$ therefore holds eventually on `evenCenters`. Finite collections of mark systems use the maximum of their thresholds, none of which depends on the factorization of $N$. This constructs the two witnesses and the cutoff constant required at lines 2562–2567, with the quantifier order of `markedEstimate` and `varianceEstimate` at lines 1757–1762.

**Verification record.** The Lean 4.36.0 build, the audit compilation with `--trust=0`, and both `leanchecker` invocations exited with status zero. The two sources contain zero `sorry` and no custom axioms. The audit first checks the transitive axioms of every declaration owned by the module, including its private and internal declarations. It then runs `#check` and `#print axioms` individually for all 202 public theorems. The union of transitive axioms for the owned declarations is exactly `{propext, Classical.choice, Quot.sound}`. The Lake manifest records the mathlib tag v4.36.0 and the resolved commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The recorded runs used the existing dependency checkout and reported local changes in dependency directories. Reverification in a clean dependency environment is pending.

| Source | SHA-256 |
| --- | --- |
| Main | `19306691cf79b2ba876ba4cd15f9731aca7207bd9f225cbd5381a5ab1da4db38` |
| Audit | `7005a37aa6af52a843b4f1ede125b9bb7b14f6905a1c4f8f68c3ea4012de6b69` |

Run the recorded checks from the repository's `lean/` directory in PowerShell.

```
lake --log-level=error build FareyGoldbach.GoldbachComplementsPD1
$audit = 'tests/RouteP26Audit.lean'
$olean = '.lake/build/lib/lean/RouteP26Audit.olean'
lake env lean --trust=0 -R tests -o $olean $audit
lake env leanchecker FareyGoldbach.GoldbachComplementsPD1
lake env leanchecker RouteP26Audit
```

## Appendix B. Reproducible Python Verification Protocol

The calculation uses only the standard library and keeps all data in memory. A sieve on odd integers records the least odd divisor of each odd composite and leaves an unmarked odd prime. Trial division by this stored divisor, with powers of two handled separately, gives each exact factor multiplicity. To include both endpoints of a rational log slot, compare integer powers using $q^{100}$ and $N^r$, where $r$ is the integer endpoint numerator. The logarithm-based starting estimate is corrected by these exact comparisons. The moment routine uses the counts in the slots and their intersections. For the triple it subtracts each repeated-index event and corrects the all-equal intersection by adding it twice. The program checks the moment formula against explicit permutation enumeration for the first hundred sampled complements at each center, and prints the exact numerators for all nine rows. There is no subsampling or random seed.

```python
from array import array
from itertools import permutations
from math import exp, fsum, isqrt, log, prod

bands = ((12, 25), (24, 34), (32, 40), (55, 70), (70, 85))
tests = ((0,), (1,), (2,), (3,), (4,), (0, 0), (0, 3), (1, 2), (0, 1, 2))
primorial_primes = (2, 3, 5, 7, 11, 13, 17)
primorial = prod(primorial_primes)
targets = (2_000_000, 20_000_000)

def endpoints(n, a, b):
    def floor_power(r):
        exact = n ** r
        x = int(exp(log(n) * r / 100))
        while x ** 100 > exact:
            x -= 1
        while (x + 1) ** 100 <= exact:
            x += 1
        return x, x ** 100 == exact
    lo, integral = floor_power(a)
    hi, _ = floor_power(b)
    return lo + (not integral), hi

def odd_spf(cap):
    spf = array("H", [0]) * (cap // 2)
    for p in range(3, isqrt(cap - 1) + 1, 2):
        if not spf[p // 2]:
            for i in range(p * p // 2, len(spf), p):
                if not spf[i]:
                    spf[i] = p
    return spf

def prime_list(spf, cap):
    return array("I", [2]) + array(
        "I", (p for p in range(3, cap, 2) if not spf[p // 2])
    )

def factor(u, spf):
    if u % 2 == 0:
        e = (u & -u).bit_length() - 1
        yield 2, e
        u >>= e
    while u > 1:
        p = spf[u // 2] or u
        e = 0
        while u % p == 0:
            u //= p
            e += 1
        yield p, e

def moments(c):
    a, b, d, h, k, ab, ad, bd, abd = c
    return (a, b, d, h, k, a*(a-1), a*h, b*d-bd,
            a*b*d-ab*d-ad*b-bd*a+2*abd)

def table(n, primes, spf):
    masks = bytearray(max(endpoints(n, a, b)[1] for a, b in bands) + 1)
    harmonic = []
    deleted = []
    for j, (a, b) in enumerate(bands):
        lo, hi = endpoints(n, a, b)
        reciprocals = []
        for p in primes:
            if p > hi:
                break
            if p >= lo:
                masks[p] |= 1 << j
                if n % p:
                    reciprocals.append(1 / p)
        harmonic.append(fsum(reciprocals))
        deleted.append([p for p in primorial_primes if lo <= p <= hi and n % p == 0])
    slots = (1, 2, 4, 8, 16, 3, 5, 6, 7)
    hits = tuple(tuple(j for j, s in enumerate(slots) if m & s == s)
                 for m in range(32))
    sums = [0] * len(tests)
    distinct = [0] * len(tests)
    denom = 0
    for p in primes:
        if p >= n:
            break
        denom += 1
        c = [0] * len(slots)
        d = [0] * len(slots)
        expanded = []
        for q, e in factor(n-p, spf):
            if q < len(masks):
                for j in hits[masks[q]]:
                    c[j] += e
                    d[j] += 1
                if denom <= 100:
                    expanded.extend([masks[q]] * e)
        obs = moments(c)
        if denom <= 100:
            for test, val in zip(tests, obs):
                assert sum(all(m & (1 << j) for j, m in zip(test, v))
                           for v in permutations(expanded, len(test))) == val
        for i, (v, w) in enumerate(zip(obs, moments(d))):
            sums[i] += v
            distinct[i] += w
    return denom, sums, distinct, harmonic, deleted

def main():
    rich = tuple(primorial * ((t + primorial//2)//primorial) for t in targets)
    cap = max(max(rich), max(targets)) + 2
    spf = odd_spf(cap)
    primes = prime_list(spf, cap)
    theo = tuple(prod(log(bands[j][1] / bands[j][0]) for j in test)
                 for test in tests)
    print("primorial", primorial)
    print("theory", " ".join(f"{x:.8f}" for x in theo))
    for t, nr in zip(targets, rich):
        q = next(p for p in reversed(primes) if p <= t // 2)
        for kind, n in (("2q", 2*q), ("17#", nr)):
            denom, counts, distinct, harmonic, deleted = table(n, primes, spf)
            print(kind, n, q if kind == "2q" else n//primorial, denom)
            print("counts", counts)
            print("moments", " ".join(f"{x/denom:.8f}" for x in counts))
            print("distinct", distinct)
            print("harmonic", " ".join(f"{x:.8f}" for x in harmonic))
            print("deleted", deleted)

if __name__ == "__main__":
    main()
```

## References

- [Aquila] W. Aquila, *Conditional results at $N-p$: higher divisor sums, band-prime cofactors, and a conditional reduction*, version 1, 2026. [Primary preprint][Aquila].
- [FKL] K. Ford, S. V. Konyagin and F. Luca, *Prime chains and Pratt trees*, Geom. Funct. Anal. **20** (2010), 1231–1258. [Author copy][FKL].
- [GG] O. Gorodetsky and L. Grimmelt, *On an Erdős–Kac-type conjecture of Elliott*, Q. J. Math. **75** (2024), 695–713. [Accepted version][GG].
- [33] OpenAI, *The Poisson–Dirichlet law for prime predecessors*, 24 September 2026. [Fixed PDF][PP]. This PDF matches the 74-page snapshot in Aquila's Appendix A.1. PDF SHA-256 `4b54d35506a1928022ac21e6d270d30f6533423ddc5990975270a1e39a87bce7`.
- [35] OpenAI, *Weighted dilation graphs, smooth shifted primes and totient fibers*, 24 September 2026. [Fixed PDF][WDG]. This PDF matches the 68-page snapshot in Aquila's Appendix A.1. PDF SHA-256 `351692885d112277e969901e75fe56eeee0d263d5d5847d0b980fe2c8c7744c0`.
- [42] M. N. Walsh, *Shifted convolutions of divisor functions*, arXiv:2610.40439v1, 2026. [Version 1][Walsh].
- [21] G. Hu, G. Lü, Z. Wang and J. Wu, *On the higher-order Titchmarsh divisor problem*, arXiv:2611.12756v1, 2026. [Version 1][Hu].
- [BR] A. Bharadwaj and B. Rodgers, *Large prime factors of well-distributed sequences*, arXiv:2402.11884. [Version 2][BR2] [version 4][BR4].
- [QRH7] OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane $\Re s>7/8$*, 30 September 2026. [Fixed PDF][QRH7]. Theorem 1.1. This PDF matches the 199-page snapshot in Aquila's Appendix A.1. PDF SHA-256 `8fe93046f8cf5ef1ba5969c89addc02d76311adc4ee907509ff9cd96f7ec99e7`.
- [QRH11] OpenAI, *The Quasi-Riemann Hypothesis*, 5 October 2026. [Fixed PDF][QRH11]. Theorem 1.1, p. 2, is the stated $\Re s>11/12$ input. PDF SHA-256 `f919b57829b178c8e60e7c17b018cf773e7907cf642ef5a3347d8a826e8dbf18`.
- [GRH] L. Alpöge, Dirichlet GRH announcement and Lean proof, 20 November 2026. [Author announcement][GRH]. The fourteen-part published source is preserved in the [fixed source mirror][GRH-MIRROR]. Joined archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
- [GRH-CHECK] A. V. Sutherland, *Verification files for the Lean proof of the Riemann Hypothesis*, snapshot updated 27 November 2026 at 17:27 UTC, for the 20 November release. [Independent verification record][GRH-CHECK]. Record HTML SHA-256 `c77830e01e90c059f2b7f7919a328d647720c51db886cd89e3bddfc2110d1d69`.
- [Tao] T. Tao, *254A, Notes 2: Complex-analytic multiplicative number theory*, 9 December 2014, Proposition 19 and Exercise 45(ii). [Author's notes][Tao].

[Aquila]: https://hexagonmath.org/pdf/2611.00959v1
[FKL]: https://www.ford126.web.illinois.edu/wwwpapers/chains.pdf
[GG]: https://arxiv.org/html/2307.13585v3
[PP]: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf
[WDG]: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/paper.pdf
[Walsh]: https://arxiv.org/html/2610.40439v1
[Hu]: https://arxiv.org/html/2611.12756v1
[BR2]: https://arxiv.org/pdf/2402.11884v2
[BR4]: https://arxiv.org/html/2402.11884v4
[QRH7]: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf
[QRH11]: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/paper2.pdf
[GRH]: https://alpo.ge/remark.pdf
[GRH-MIRROR]: https://github.com/leanprover-community/riemann-hypothesis/commit/40e56bab026552e089d7afcfeff08d2defb9c005
[GRH-CHECK]: https://math.mit.edu/~drew/grh/
[Tao]: https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/
