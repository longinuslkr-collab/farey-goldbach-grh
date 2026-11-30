# Goldbach at Twice a Prime: Exact Detector Inversion, Divisor-Block Coverage, and a Residual Criterion

*Paper 19. Independent draft.*

## Abstract

Let $q$ run through the odd primes. We study the Hardy–Littlewood asymptotic for the weighted binary Goldbach count at $H=2q$. We invert the integrated right-line Dirichlet ratios remainder of Paper 10 and evaluate the principal-character tail left by its product cutoff at $q^2$. We derive log-power cancellation in balanced divisor blocks for every fixed cofactor exponent $4/9<\beta<1$, with a power saving under the Riemann hypothesis for $\zeta$. We combine the asymmetric cutoff geometry of Paper 13 with a character–Parseval estimate under Dirichlet GRH. The resulting coverage leaves an explicit region in the upper-right quadrant of the divisor-exponent square. A single signed sum of centered divisor fibres on the complement of a fixed inward approximation to the covered region tends to zero, in the stated iterated-limit sense, if and only if the full Goldbach asymptotic holds along $2q$. The proof isolates the analytic inputs to this equivalence and records a Lean 4.36.0 contract for its finite identities and rational inequalities.

## 1. Setup

Write $e(x)=\exp(2\pi i x)$, $e_c(x)=e(x/c)$, and $\widehat f(\xi)=\int_{\mathbb R} f(x)e(-x\xi)\,dx$. We extend functions in $C_c^\infty((0,1))$ by zero. All sums in an additive fibre have positive integer variables. Let

$$
R_\Lambda(H;f)=\sum_{1\le A<H}\Lambda(A)\Lambda(H-A)f(A/H),
\qquad R_\Lambda(H)=\sum_{1\le A<H}\Lambda(A)\Lambda(H-A).
$$

For a positive integer $h$ put

$$
\mathfrak S(h)=\prod_{p\mid h}(1-p^{-1})^{-1}
\prod_{p\nmid h}\left(1-(p-1)^{-2}\right).
$$

In particular $\mathfrak S(2q)=2C_2(q-1)/(q-2)$, where $C_2=\prod_{p>2}(1-(p-1)^{-2})>0$. All $o$-terms are along odd prime $q\to\infty$. RH refers to $\zeta$, while Dirichlet GRH includes conductor one. We use both identities

$$
\Lambda(A)=\sum_{dm=A}\mu(d)\log m=-\sum_{d\mid A}\mu(d)\log d . \tag{1.1}
$$

The first identity comes from differentiating a ratios numerator. The second gives a divisor-only coefficient for the physical-space residual. They give the same full weight because $\sum_{d\mid A}\mu(d)=0$ for $A>1$, but their individual blocks have different weights.

## 2. Theorem 1. Detector inversion and the cutoff tail

Let $H=2q$, $0<\eta<1/16$, $\sigma=1/2+\eta$, and

$$
w_*(x)=e^{20(1-x)}\left(\frac{\sin(\pi(x-1))}{\pi(x-1)}\right)^2,\qquad w_*(1)=1.
$$

Let $\mathcal W(s,t)$ denote the double Mellin transform of $w_*(x+y)$ on the positive quadrant. For positive integers $A,B$ coprime to $q$, put

$$
K_q(A,B)=\frac{(q-1)\mathbf 1_{q\mid A+B}-1}{q-2}.
$$

For $j=0,1$, let $R_j(a,b;s,t)$ be the sum of $L(a,\chi)L(b,\bar\chi)/(L(s,\chi)L(t,\bar\chi))$ over primitive characters modulo $q$ with $\chi(-1)=(-1)^j$, divided by $q-2$. Write $E_j=R_j-M_j$ for its difference from the direct-plus-exchanged model of [P10, (3), (34)]. In that model $N_0=(q-3)/2$, $N_1=(q-1)/2$, $\zeta_q(s)=(1-q^{-s})\zeta(s)$, and

$$
\begin{aligned}
Z_q(\alpha,\beta;s,t)
&=\zeta_q(\alpha+\beta)
  \prod_{p\ne q}\bigl(1-p^{-s-\beta}-p^{-t-\alpha}+p^{-s-t}\bigr),\\
M_j(a,b;s,t)
&=\frac{N_j}{q-2}
  \bigl[Z_q(a,b;s,t)+X_{q,j}(a)X_{q,j}(b)Z_q(1-b,1-a;s,t)\bigr],
\end{aligned}
$$

with the continuations in [P10, §3.2] and the functional equation factor displayed in §2.2 below. The scalar in [P10, (40)] is

$$
\mathscr E_\eta(q)=\frac1{(2\pi i)^2}
\int_{(\sigma)}\int_{(\sigma)}
\mathcal W(s,t)H^{s+t-2\sigma}
\left.\partial_a\partial_b(E_0-E_1)(a,b;s,t)\right|_{a=s,\ b=t}\,dt\,ds .
$$

**Theorem 1.** Under Dirichlet GRH the scalar $\mathscr E_\eta(q)$ defined in [P10, (40)] satisfies the exact identity

$$
H^{2\sigma}\mathscr E_\eta(q)=
\sum_{\substack{d_1,d_2,m,n\ge1\\(AB,q)=1}}
\mu(d_1)\mu(d_2)\log m\log n\,K_q(A,B)
 w_*((A+B)/H)-\mathcal M(q),\quad A=d_1m,\quad B=d_2n. \tag{2.1}
$$

The unnormalized expression is independent of $\eta$. Its exact model $\mathcal M(q)$ satisfies

$$
\mathcal M(q)=\frac{q-1}{q-2}H\mathfrak S(H)-\frac{H^2}{q-2}\mathcal W(1,1)
 +O_\eta(q^{1/4}+q^{2\eta}). \tag{2.2}
$$

Let $W_c$ be smooth, $0\le W_c\le1$, equal to $1$ on $(0,1]$ and to $0$ on $[2,\infty)$. The cutoff $W_c(AB/q^2)$ retains every quadruple on $A+B=H$. The omitted principal contribution at product cutoff $X$ is

$$
T_X=-\frac1{q-2}\sum_{(AB,q)=1}\Lambda(A)\Lambda(B)w_*((A+B)/H)[1-W_c(AB/X)]. \tag{2.3}
$$

At $X=q^2$ it equals $-H^2(I_c+o(1))/(q-2)$, where

$$
I_c=\iint_{(0,\infty)^2}w_*(x+y)[1-W_c(4xy)]\,dx\,dy>0. \tag{2.4}
$$

For every $X\ge q^2$, the full detector is recovered from its truncated version by adding (2.3) and the omitted odd-multiple contribution, which is $O(\log^2 q)$. At $X=q^2(\log q)^{B_0}$, for every fixed $B_0>0$, $H^{-2\sigma}T_X=o(q^{-2\eta})$. The normalized physical-space detector restricted to dyadic side products $P\asymp A$, $Q\asymp B$ with $P/Q\ge q^\alpha$ or $Q/P\ge q^\alpha$ is $O_{\alpha,\varepsilon}(q^{-2\eta-\alpha+\varepsilon})$ for fixed $\alpha>0$. This last bound also holds with the product cutoff inserted.

### 2.1. Exact inversion

For a character $\chi$ modulo $q$, set $D_\chi(s)=-L'(s,\chi)/L(s,\chi)$. The parity-difference average in [P10, (15)] is normalized by $q-2$. For units $A,B$, finite character orthogonality gives

$$
 \frac1{q-2}\sum_{\chi\ne\chi_0}\chi(-1)\chi(A)\overline{\chi(B)}=K_q(A,B). \tag{2.5}
$$

Indeed the unrestricted sum equals $(q-1)\mathbf 1_{q\mid A+B}$ and its principal summand is $1$. This includes $q=3$, when there are no even primitive characters. With the denominators held fixed, the two independent numerator derivatives at $a=s$, $b=t$ give $-D_\chi(s)$ and $-D_{\bar\chi}(t)$, with product $D_\chi(s)D_{\bar\chi}(t)$. Let $\mathcal M(q)$ be the integral of the corresponding mixed derivative of the difference of the two parity models of [P10], with multiplier $\mathcal W(s,t)H^{s+t}$ and measure $ds\,dt/(2\pi i)^2$ on the two lines $\Re s=\Re t=\sigma$.

Under Dirichlet GRH the logarithmic derivatives for the $q-2$ primitive characters have no poles in the strip from $\sigma$ to $c=5/4$. The Euler factors of imprimitive characters are irrelevant to this shift. The beta-integral identity

$$
\mathcal W(s,t)=\frac{\Gamma(s)\Gamma(t)}{\Gamma(s+t)}\widetilde w_*(s+t)
$$

and the exponential vertical decay established in [P10, (39)] justify the displacement against the logarithmic derivatives. On $c>1$, their series converge absolutely. Double Mellin inversion and (2.5) give the $\Lambda(A)\Lambda(B)$ detector. Applying (1.1) gives (2.1), with absolute convergence because of the exponential decay in $(A+B)/H$.

### 2.2. Evaluation and line independence of the model

Put $z=s+t-1$, and use the Euler factors and series from [P10, (45)–(46)]

$$
\begin{aligned}
P_q(z)&=\sum_{(m,q)=1}\Lambda(m)^2m^{-1-z},\
F_p(z)&=\frac{1-2/p+p^{-1-z}}{(1-1/p)^2},\
D_1(z)&=\zeta(z)\prod_p F_p(z),\
D_q(z)&=(1-q^{-1})^{-2}\zeta(z)(1-q^{z-1})\prod_{p\ne q}F_p(z),\
C_q(z)&=(1-q^{-1})^{-2}\zeta(1-z)(1-q^{z-1})\prod_{p\ne q}F_p(z).
\end{aligned} \tag{2.6}
$$

Set $Y_j=X_{q,j}(s)X_{q,j}(t)$ with
$X_{q,j}(u)=(q/\pi)^{1/2-u}\Gamma((1-u+j)/2)/\Gamma((u+j)/2)$,
and $\Delta=-1$, the even-minus-odd primitive character count. In the notation of [P10, (47)], the exact mixed derivative of the model difference is

$$
\frac{\Delta}{q-2}\left(P_q(z)+\tfrac{Y_0+Y_1}{2}C_q(z)\right)
 +\tfrac{Y_0-Y_1}{2}C_q(z). \tag{2.7}
$$

The two terms with $\Delta$ are $O_\eta(q^{2\eta})$ after Mellin integration. Here $P_q$ is bounded for fixed $\Re z>0$, and the functional equation factors and the Euler product give polynomial vertical growth and conductor factor $q^{-2\eta}$ in the exchanged term. They are holomorphic on the intervening two-variable contours, with $\Re s,\Re t\in(1/2,9/16)$. Their integral is therefore independent of the choice of line in that range. For the other term, [P10, (48)–(49)] gives $q^{-z}D_q(z)\Gamma(1-s)\Gamma(1-t)/\Gamma(1-z)$ and evaluates the inner beta–gamma integral. With $F_*(x)=xw_*(x)$, the contribution to $\mathcal M(q)$ is exactly

$$
\frac{H}{2\pi i}\int_{(2\eta)}(H/q)^zD_q(z)\widetilde F_*(z)\,dz. \tag{2.8}
$$

The products converge normally on $\Re z>0$ and $1-q^{z-1}$ cancels the pole of $\zeta(z)$ at $1$ in $D_q$. Thus (2.8) is independent of the line and can be moved to $3/2$. On this line the local identity [P10, (51)] reads

$$
D_1(z)+(q-2)q^{-z}D_q(z)=(q-1)\sum_{2q\mid h}\mathfrak S(h)h^{-z}.
$$

The last sum inverts to the first term of (2.2), since $F_*(k)=\mathbf 1_{k=1}$ for positive integers $k$. The negative $D_1$ integral, moved to $1/4$, has the residue $-H^2\widetilde F_*(1)/(q-2)$. Indeed $F_p(1)=1$ and $\operatorname{Res}_{z=1}D_1(z)=1$. Its shifted integral is $O(q^{1/4})$, and $\widetilde F_*(1)=\mathcal W(1,1)$. This proves (2.2) and the exact line independence.

### 2.3. Odd multiples, the omitted tail, and product imbalance

Even multiples $A+B=2jq$ with $j>1$ are zeros of the detector. On an odd line $A+B=(2j+1)q$, one of the two prime powers contributing to $\Lambda(A)\Lambda(B)$ is a power of $2$. There are two choices of side and at most $O(\log((2j+1)q))$ exponents. Since $\Lambda(2^k)=\log 2$ and the other von Mangoldt factor is at most $\log((2j+1)q)$, the sum of the products on that line is $O(\log^2((2j+1)q))$ before multiplication by $w_*$. Summing the detector-weighted bounds gives $O(\log^2 q)$. Any cutoff depending only on $A,B$ and bounded by $1$ has the same estimate, after the factorization sums have been taken. On $A+B=H$, $4AB\le(A+B)^2=4q^2$. This is pointwise in the quadruple, including the line's $(q,q)$ pair before coprimality is imposed. Thus for $X\ge q^2$ the full-minus-cut detector is (2.3) plus an $O(\log^2 q)$ congruence contribution.

The prime number theorem gives weak convergence on compact subsets of the scaled measure $H^{-1}\sum_{q\nmid A}\Lambda(A)\delta_{A/H}$ to Lebesgue measure. The omitted $q$-power masses are negligible on each fixed compact. Chebyshev's bound and the exponential decay of $w_*$ give integrable majorants on strips of bounded width in $x+y$, uniformly in $q$. Applying the same argument to the product measures proves (2.4) and the asserted asymptotic for $T_{q^2}$. For positivity, take a small neighborhood of $(x,y)=(4/5,4/5)$, where $4xy>2$ and $w_*(x+y)>0$. At $X=q^2(\log q)^{B_0}$, the omitted support has $(A+B)/H>(\log q)^{B_0/2}$. The strip bound gives $|T_X|\ll q\exp(-c(\log q)^{B_0/2})$ for some $c>0$, which is $o(q)$. The normalization in (2.1) then gives the stated tail threshold.

For imbalance, work with $A\in[P,2P)$, $B\in[Q,2Q)$ and $P\ge q^\alpha Q$. The absolute factorization weight at $A$ is bounded by $\tau(A)\log(2A)$. The principal part of $K_q$ has pair count weighted by $O(1/q)$, hence $O(PQ/q)$ before divisor weights. A nonempty congruence block forces $P\gg q$, so each $B$ has $O(1+P/q)=O(P/q)$ possible $A$. Thus for either part the dyadic bound is $O_\varepsilon(q^{-1}(PQ)^{1+\varepsilon}e^{-cP/q})$. Sum first over $Q\le Pq^{-\alpha}$ and then over $P$, absorbing the divisor loss by choosing its exponent smaller than the desired $\varepsilon$. This gives $O(q^{1-\alpha+\varepsilon})$ before normalization. The same proof applies with the products reversed. This is a bound for the Mellin-integrated detector after localization to side products. The model in (2.1) is a separate explicit integral.

For comparison, by the prime number theorem the full principal subtraction is $-H^2\mathcal W(1,1)/(q-2)+o(q)$. The primitive line omits the $(q,q)$ contribution of size $\log^2 q$. Together with (2.2) this gives

$$
H^{2\sigma}\mathscr E_\eta(q)=\frac{q-1}{q-2}\bigl(R_\Lambda(H)-H\mathfrak S(H)\bigr)+o(q), \tag{2.9}
$$

also consistent with the stronger transfer error in [P10, (41)]. The positive constant in (2.4) shows why the untreated $q^2$ principal tail alone uses the entire $q^{-2\eta}$ normalized scale.

## 3. Theorem 2. Symmetric divisor blocks

Write $e(z)=\exp(2\pi iz)$, $e_b(z)=e(z/b)$, and use the Fourier convention $\widehat F(\xi)=\int_{\mathbb R}F(z)e(-\xi z)\,dz$. Fix $4/9<\beta<1$, and let $D,E\asymp q^{1-\beta}$, $M_1,M_2\asymp q^\beta$. Let $V\in C_c^\infty((0,\infty)^4)$ and define

$$
\mathcal B=\sum_{dm+en=H}\mu(d)\mu(e)
 V(d/D,e/E,m/M_1,n/M_2),\qquad H=2q.
$$

All four variables are positive integers. We also permit interval restrictions within the corresponding fixed-ratio dyads. In particular the intervals can have relative thickness $\Delta$, with the estimates below uniform in the endpoints at the stated dyadic scales.

**Theorem 2.** For every $A>0$, unconditionally $\mathcal B\ll_{A,\beta,V}q(\log q)^{-A}$. On the Riemann hypothesis for $\zeta$, the entire block satisfies $\mathcal B\ll_{\beta,V}q^{1-c_\beta}$ for some $c_\beta>0$, and its zero frequency satisfies $\mathcal B_0\ll_{\beta,V,\varepsilon} q^{\beta+\varepsilon}$. The bound with arbitrary log saving also holds with the factors $\log m\log n$ inserted. For smooth $m,n$ weights, including sharp restrictions on the divisors $d,e$, the nonzero frequency admits the following unconditional benchmarks.

| Input | Range and saving |
|---|---|
| Baker, Lemma 8 | At $\beta=1/2$, the inner sum at a fixed squarefree modulus $b\asymp q^{1/2}$ is $O_\varepsilon(b^{1-\delta_0+\varepsilon})$ with $\delta_0=(1/3)^4/2100=1/170100$, uniformly on the retained frequencies with a sufficiently small power padding. |
| Baker, Lemmas 9–11, and Paper 3 | At $\beta=1/2$, the block bounds are $q^{1-1/24+\varepsilon}$ and $q^{1-1/16+\varepsilon}$, respectively. |
| Elementary fourth energy | For $6/13<\beta\le 1/2$, the block is $O_\varepsilon(q^{1-\delta_{\rm elem}(\beta)+\varepsilon})$, with $\delta_{\rm elem}(\beta)=\min\{(11\beta-5)/12,(13\beta-6)/8\}$. The optimized cutoff below gives the stronger $\delta=(13\beta-6)/8$ throughout that interval. |
| Paper 6, Proposition `prop:subblock` | For $4/9<\beta\le1/2$, the block is $O_\varepsilon(q^{1-\delta_6(\beta)+\varepsilon})$, where $\delta_6(\beta)=\tfrac98\min\{\beta-4/9,1/99\}$. |

For $\beta>1/2$ the smooth nonzero frequency has arbitrarily large power decay. If sharp endpoints are imposed on $m,n$, a fixed positive nonzero-frequency saving follows from the smoothing argument below. The explicit rows in the table use smooth $m,n$ weights.

**Poisson decomposition.** Put $g=(d,e)$. The fiber is empty unless $g\mid H$, and $g\in\{1,2\}$ for these scales and large $q$. When $g\mid H$, put $a=d/g$, $b=e/g$, $C=H/g$, and $L=C/(ab)$. The coordinate $z=dm/H=am/C$ has step $1/L$ along $m\equiv C\bar a\pmod b$. For smooth $m,n$ weights, put

$$
F_{d,e}(z)=V\left(d/D,e/E,Hz/(dM_1),H(1-z)/(eM_2)\right).
$$

Extend it by zero off $(0,1)$. Then the fiber sum is

$$
L\sum_{\nu\in\mathbb Z}\widehat F_{d,e}(\nu L)e_b(\nu C\bar a).
\tag{3.1}
$$

Sharp divisor interval restrictions stay in the two divisor sums. Since $L\asymp q^{2\beta-1}$, the case $\beta>1/2$ follows for nonzero frequencies by integrating the Fourier transform by parts to arbitrary order. Otherwise fix a small $\kappa>0$. The same argument discards $|\nu|\gg q^{1-2\beta+\kappa}$ at an arbitrarily small negative power cost. Decompose the remaining frequencies into smooth signed dyads $J\asymp|\nu|$, $J\ge1$. Factor out $C/((D/g)(E/g))$ and retain the variation of $L$ in the smooth amplitude. All mixed derivatives of any fixed order in the normalized $a,b,\nu$ coordinates are bounded. The factors of $J L$ introduced by differentiation are absorbed by Schwartz decay. The same assertion holds after the phase changes under reciprocity, since $e(\nu L)\widehat F_{d,e}(\nu L)$ has the same bounds. A fixed smooth weight can be separated by Fourier inversion in the logarithms of the three normalized coordinates, with integrable transform and finite-seminorm bounds. This separation also works for products of factors of $a$, or of $b$, because each multiplicative twist splits into one-variable twists of modulus one.

**Zero frequency.** Its expression, including sharp intervals, is

$$
H\int_0^1\sum_{d,e}\frac{\mu(d)\mu(e)(d,e)\mathbf1_{(d,e)\mid H}}{de}
F_{d,e}(z)\,dz.
\tag{3.2}
$$

For fixed $z$, sharp restrictions on $m=Hz/d$ and $n=H(1-z)/e$ produce independent interval restrictions on $d,e$. The smooth part of $F_{d,e}(z)$ has uniformly bounded mixed scaled derivatives. Use the zero-mode coefficient convolution in Paper 6, §6, and Paper 13, §6.4. Its precise form is

$$
\frac{\mu(d)\mu(e)(d,e)\mathbf1_{(d,e)\mid H}}{de}
=\sum_{i\mid d,\ j\mid e} g_H(i,j)\frac{\mu(d/i)\mu(e/j)}{(d/i)(e/j)}.
$$

Indeed, at a prime $p$ the generating factor is $1-X-Y+p\mathbf1_{p\mid H}XY$, with $X=p^{-1-s}$, $Y=p^{-1-t}$. Dividing by $(1-X)(1-Y)$ gives $g_H(1,1)=1$ and the local coefficients $g_H(p^a,p^b)=(p\mathbf1_{p\mid H}-1)p^{-a-b}$ for $a,b\ge1$, with zero coefficients on the remaining axes. For $0<\theta<1/2$, $\sum |g_H(i,j)|(ij)^\theta\ll_\theta1$ uniformly for $H=2q$. Away from $2,q$ the local increments are $O_\theta(p^{-2+2\theta})$, while the two exceptional local factors are bounded.

For an interval at scale $T\gg1$, partial summation and the Vinogradov–Korobov Mertens bound yield $\sum\mu(n)/n\ll_A (\log(2T))^{-A}$, uniformly in the endpoints. Two-dimensional partial summation applies this estimate after coefficient convolution at scales $D/i,E/j$ with the same endpoint uniformity. The terms $i\le D^{1/2},j\le E^{1/2}$ save any fixed power of $\log q$. The terms with $i>D^{1/2}$ or $j>E^{1/2}$ have total $g_H$-mass $O_\theta(D^{-\theta/2}+E^{-\theta/2})$ and the absolute one-dimensional sums at all nonempty scales are $O(1)$. This proves $\mathcal B_0\ll_{A,\beta,V}q(\log q)^{-A}$. Ordinary RH instead gives $\sum\mu(n)/n\ll_\varepsilon T^{-1/2+\varepsilon}$ on each such interval. Use the preceding weighted mass with $\theta=1/2-\varepsilon$ and two-dimensional partial summation to obtain $\mathcal B_0\ll_\varepsilon H(DE)^{-1/2+\varepsilon}\ll_\varepsilon q^{\beta+2\varepsilon}$. Relabeling $2\varepsilon$ proves the asserted bound.

**Fixed modulus and average at $\beta=1/2$.** For these benchmarks keep $b$ as the outer modulus in (3.1). It is squarefree on the support of $\mu(gb)$. Put $T=b^{1/3}$ and write $\mu_s=\mu\mathbf1_{[1,T]}$ and $\mu_l=\mu-\mu_s$. The identity $\mu*1=\delta_1$ implies

$$
\mu=2\mu_s-\mu_s*\mu_s*1+\mu_l*\mu_l*1.
\tag{3.3}
$$

The first term vanishes on $a\asymp b$. In the second, let $k$ be the product of the first two factors. For $k\le T$ write $a=kw$ and complete the long variable $w$ modulo $b$. The masks require $(k,bg)=1$, $(w,b)=1$ and $(w,g)=1$. Expand the last mask by $\sum_{\ell\mid(w,g)}\mu(\ell)$ and write $w=\ell w'$. Since $(b,g)=1$, both $k$ and $\ell$ are units modulo $b$. The completed phase thus has gcd $G=(b,\nu C)$ with the modulus for every $\ell$. For an interval of scale $Y\asymp b/k$ before rescaling, the resulting bound is $O_\varepsilon(b^{1/2+\varepsilon}+(Y/b)G)$. Rescaling only shortens the interval, and $\tau(g)$ is bounded. The interval geometric sum supplies the completion coefficients, the Ramanujan bound controls the zero coefficient, and the Weil–Estermann bound controls the nonzero coefficients after divisor grouping. Since $G\le 2|\nu|$, summing the Type I contributions gives $O_\varepsilon(b^{5/6+\varepsilon})$ with sufficiently small frequency padding $q^\kappa$. For $T<k\le T^2$, both factors have length $\gg b^{1/3}$. The third convolution in (3.3) also has this property after grouping the third factor into one of the long factors. The two lengths $U,V_1$ have product $\asymp b$ and are $\ll b^{2/3}$. Dyadically subdivide them. The coefficient losses are $b^\varepsilon$, and product interval cuts can be separated with logarithmic cost. For the latter, in the logarithmic coordinate interpolate across a transition containing no integer samples. A first derivative of bounded integral and a second derivative of integral $O(b)$ give Fourier $L^1$ norm $O(\log(2b))$.

To treat nonunit numerators put $b'=b/G$. The inequality $G\le2|\nu|$ follows from $b<q$. Reduce the phase to modulus $b'$ with unit numerator, carrying the removed prime restrictions as coefficient masks. The squarefree modulus $b'$ has squarefull part $1$. For $\kappa$ sufficiently small both Type II variables lie below $b'/2$, so their dyads fit in Baker's residue intervals and the longer interval is disjoint from its negative modulo $b'$. The lengths satisfy $\min(U,V_1)\gg (b')^{1/3}$ and $UV_1\gg(b')^{1/2+1/3}$. Baker's Lemma 8 with parameter $1/3$ gives $UV_1(b')^{-1/170100}$ before the small coefficient loss. Shrinking the frequency padding in terms of $\varepsilon$ proves $b^{1-1/170100+\varepsilon}$. After summing the outer moduli this fixed-modulus rate corresponds to a $q$-saving of $1/340200$.

For the modulus average use Baker's Lemmas 9–11 after the same conductor reduction, grouping by $G\mid\nu C$. These bounds use absolute coefficient norms and so allow the resulting modulus-dependent unit masks. For $\mathcal Q\asymp q^{1/2}$, $X\asymp\mathcal Q$, and larger factor $V_1\ll\mathcal Q^{2/3}$, the argument of Lemma 11 at the enlarged modulus scale $\mathcal Q$ gives

$$
q^\varepsilon\left(\mathcal Q^{9/8}X^{3/4}+\mathcal QX^{3/4}V_1^{1/4}\right)
\ll q^\varepsilon(\mathcal Q^{15/8}+\mathcal Q^{23/12}).
$$

Indeed Lemma 9 bounds a bilinear sum by $b'^{1/8+\varepsilon}(UV_1)^{1/2}J_U(b')^{1/8}J_{V_1}(b')^{1/8}$, where $J_U(b')$ is the fourth reciprocal energy modulo $b'$. Lemma 10 bounds its dyadic modulus average by $q^\varepsilon(U^2\mathcal Q+U^4)$ for $U$, and likewise for $V_1$. Hölder on the $b'$-sum gives the displayed result. Within each group the true scale $\mathcal Q/G$ may be enlarged to $\mathcal Q$ in the upper bound. The divisor and frequency counts are $q^{O(\kappa)+\varepsilon}$. The averaged Type I cost is $q^{11/12+\varepsilon}$, and the Poisson prefactor is bounded. The resulting nonzero block bound is $q^{23/24+\varepsilon}$. [Baker, *Kloosterman sums with prime variable*, Lemmas 7–11](https://www.impan.pl/shop/en/publication/transaction/download/product/82065)

**Elementary frequency average.** Let $x=1-\beta$, $c=2x-1$, and $j=\log_q J$ before the arbitrarily small padding. Write $A\asymp B\asymp q^x$ for the divisor scales. The trilinear normalization is $AB$. Apply (3.3) with $T=q^R$ and choose $R=(x-c)/3$. The Type I rows from interval completion, divided by $AB$, have exponents $j-x$ and $j+R-x/2$. For the row $j-x$, sum the zero completion coefficient over the outer moduli using $\sum_{b\asymp B}(b,\nu C)/b\ll\tau(|\nu C|)$. The gcd is unchanged by the masked rescaling just described. The harmonic sum in the short factor is absorbed into $q^\varepsilon$. [Paper 3, Section `sec:reduction`, equations `eq:gcd-average` and `eq:type-I-rows`](../paper/SpectralFiveElevenths_UnconditionalTruncatedGoldbach.tex) In Type II let the short factor have length $U=q^t$, with $R\le t\le x/2$, and the long factor length $V_1\asymp q^{x-t}$. A factored-modulus second moment and a joint fourth moment have complementary ranges.

For the second moment, switch the phase by reciprocity to modulus equal to the product of the two factors, and apply Cauchy in the outer variable and the long factor. For short factors $u_1,u_2$, put $g_1=(u_1,u_2)$, $u_i=g_1w_i$, and combine the two inverse phases at modulus $[u_1,u_2]v$ with $v\asymp V_1$. The new numerator is a fixed multiple of $\nu_1w_2-\nu_2w_1$. If a common factor of the short factor and $C$ is present, first group by $s=(u_i,C)$, divide it out in the phase, and carry the unit masks in the weights. The reduced short factors are coprime to the reduced numerator base $C/s$. Each $s\mid C$ can be summed at divisor cost. The diagonal, Ramanujan and Weil counts below use a short length $U/s\le U$ and the unchanged normalization $AB\asymp AUV_1$. The numerator-zero pairs number $\ll JUq^\varepsilon$, because $(\nu_1,\nu_2)$ is a multiple of $(w_1,w_2)$. At nonzero numerator the zero dual frequency after Poisson is bounded by Ramanujan sums. Over $g_1,w_1,w_2,v$ the gcd ratios are bounded using $\sum_{k\asymp K}(k,F)/k\ll\tau(|F|)$ for $F\ne0$. For example the ratios at $w_1,w_2$ reduce to gcds with the respective original nonzero frequencies, and the $g_1$ sum holds the difference fixed. This gives a count $O(q^\varepsilon J^2)$ after the normalized zero dual coefficient. For nonzero dual frequencies, summing $(Q,F,k)^{1/2}$ up to the Poisson length $K$ costs $O(K\tau(Q))$. This follows by grouping by divisors of $Q$. Summing the square roots of the short-factor lcm over the short pairs gives $O(U^3)$ from $\sum_{g_1\ge1}g_1^{-5/2}$. After restoring the Cauchy and Poisson prefactors, the three squared contributions normalized by $(AB)^2$ are bounded by

$$
q^\varepsilon\left(\frac{J}{U}+\frac{J^2}{U^2V_1}+\frac{J^2 U V_1^{1/2}}{A}\right),\qquad A\asymp q^x.
$$

Their exponents after square roots are $(j-t)/2, j-t/2-x/2, j+t/4-x/4$, as in Paper 3, Section `sec:elementary`.

For the joint fourth moment return by reciprocity to the outer modulus. Reduce by its gcd with $C$, then sum moduli $b_1\asymp Q$ in each group; $Q\le q^x$ up to a fixed factor. Group the frequency and long factor by the value $\nu\bar v\pmod{b_1}$ into a sequence $r_{b_1}$. Its $\ell^1$ norm is $\ll q^\varepsilon JV_1$, and its squared $\ell^2$ norm is $\ll q^\varepsilon JV_1(1+JV_1/Q)$. The second bound follows by clearing the inverse in two equal residues and counting pairs of products in a common progression with divisor-bounded multiplicities. Let $E_{b_1}(U)$ count the fourth reciprocal congruences on unit short factors. Bloom–Maynard's rational energy theorem, with one rational $1/u$ per denominator, bounds the rational equalities by $U^2(\log(2U))^{O(1)}$. For a tuple with unequal rational sums, clearing denominators gives a nonzero integer of size $O(U^3)$, so only $q^\varepsilon$ moduli can divide it. Therefore

$$
\sum_{b_1\asymp Q}E_{b_1}(U)\ll q^\varepsilon(QU^2+U^4).
$$

Orthogonality bounds the fourth power of the short Fourier factor by $q^\varepsilon b_1 E_{b_1}(U)$. Hölder in the residue variable and over moduli, with $\|r_{b_1}\|_{4/3}\le\|r_{b_1}\|_1^{1/2}\|r_{b_1}\|_2^{1/2}$, bounds the Type II group by

$$
q^\varepsilon(JV_1)^{3/4}(Q+JV_1)^{1/4}Q^{3/4}(QU^2+U^4)^{1/4}.
$$

All factors are nondecreasing in $Q$. At $Q=q^x$ this gives the normalized fourth-moment exponent

$$
\frac{3j-t+(j-t)_++(2t-x)_+}{4}.
\tag{3.4}
$$

The argument uses Bloom–Maynard for the rational subcount only. The passage to residues and the sum over possibly composite moduli follow from the clearing-denominators argument. Paper 3 obtains the same fourth row using a direct least-common-multiple count in place of the rational energy theorem. [Bloom and Maynard, *A new upper bound for sets with no square differences*, Theorem 2](https://arxiv.org/abs/2011.13266) · [Paper 3, Theorem `thm:elementary` and Section `sec:elementary`](../paper/SpectralFiveElevenths_UnconditionalTruncatedGoldbach.tex)

Suppose $6/13<\beta\le1/2$, so that $0\le c<x/7$ and $c\le R\le (x-c)/2\le x/2$. The rows are nondecreasing in $j$, and we may set $j=c$. The change from the factored Weil row to (3.4) occurs at $t_*=(x-c)/2$. In units of $x$, it is $t_*/x=(1-r_f)/2$ with $r_f=c/x$. The Weil row increases up to this switch and the fourth row decreases afterwards. Their common value is $(7c-x)/8=(6-13\beta)/8$. The two Type I maxima are $c-x,(4c-x)/6$. The diagonal and Ramanujan rows are maximized at $t=R$ with values $(4c-x)/6$ and $(4c-x)/6+(c-x)/2$, respectively. All four are at most $(7c-x)/8$. This gives the stronger exponent claimed above and in particular the requested minimum. Its two lines cross at $8/17$, and the vanishing line at the open $6/13$ endpoint is the fourth-energy line. At $\beta=1/2$, $c=0$ and $t_*=1/4$ in units of $\log q$, giving the $1/16$ saving in Paper 3. The Poisson factor changes $AB$ into $O(q)$, and the small frequency padding and all divisor losses enter the final $q^\varepsilon$. The Target 3B precursor gives a fourth-only saving of $1/24$ at balance and a mixed fourth-and-sixth elementary saving of $1/20$. [Target 3B precursor, Theorem `thm:elementary` and following paragraph](../paper/Target3B_TrilinearKloostermanMoebius.tex)

**Spectral transfer for $4/9<\beta\le1/2$.** For coprime $a,b$, reciprocity gives

$$
e_b(\nu C\bar a)=e_a(-\nu C\bar b)e(\nu C/(ab)).
\tag{3.5}
$$

This follows from $a\bar a+b\bar b\equiv1\pmod{ab}$, where each inverse is taken modulo the other factor. In Paper 6's `eq:box` take $\mathscr N=H$, $u=b$, $v=a$, $d_0=g$, and $P_*=H/g=C$, where $\mathscr N$ denotes that paper's ambient parameter. For the nominal scales take $A=B=H^{1-\beta}/g$. The original fixed ratios $E/(gA)$ and $D/(gB)$ are incorporated into the amplitude support. Put $\delta_g=\log_H g$ and

$$
\eta_*=\min\{\beta-4/9,1/99\},\qquad
a_0=b_0=5/9-\eta_*,\qquad
\lambda_0=\mu_0=a_0-(1-\beta)\ge0.
$$

The retained-scale exponents in Paper 6 §5.3 are exactly

$$
a_{\rm sp}=a_0-\lambda_0-\delta_g,\qquad
b_{\rm sp}=b_0-\mu_0-\delta_g,\qquad
p_{\rm sp}=1-\delta_g.
$$

Since $g$ is squarefree, the coefficient $\mu(ga)\mu(gb)$ is $\mu(a)\mu(b)$ on $(a,g)=(b,g)=1$ and vanishes outside those masks. The outer coefficient is $\mu(b)$, with its interval restriction if present. The additional coprimality condition is $(a,b)=1$.

On each signed frequency dyad let $h=-\nu$, and put $x=u/A$, $y=v/B$, $z=h/J$, and $U=P_*Jz/(ABxy)$. After taking out $P_*/(AB)$ the amplitude, up to the smooth dyadic cutoff, is

$$
(xy)^{-1}\widehat F_{gBy,gAx}(-U)e(-U).
$$

The cap is $1\le J\ll(AB/P_*)H^\kappa$, with $\zeta=\kappa$ in Paper 6. Thus $\log_H J\le a_{\rm sp}+b_{\rm sp}-p_{\rm sp}+\kappa+O(1/\log H)$, including the fixed support constants. For smooth cofactors, derivatives in $x,y$ of the fibre profile are uniformly smooth in its integration variable. Each normalized derivative of the amplitude is controlled by Schwartz seminorms of those profiles. A derivative falling on $e(-U)$ introduces a power of $U$, which is absorbed by the decay of the Fourier transform. The frequency cutoff has uniformly bounded scaled derivatives on the retained support.

The balanced parent is in the strict improved region of Paper 6. Its Proposition `prop:subblock` gives a saving $\delta_6=(9/8)\eta_*$ relative to $AB$. This equals $1/88$ for $\beta\ge5/11$. The proposition's padding loss is $H^{O(\kappa)}$, with the constant in the exponent independent of $\kappa$. For smooth cofactors, first fix the desired final $\varepsilon$ and take $\kappa$ sufficiently small. Then choose the outer Poisson tail order to make the contribution above the cap negligible. Multiplication by $P_*/(AB)$ and summation over the logarithmically many signed dyads give the stated exponent, absorbing the padding and logarithmic losses into $\varepsilon$. Paper 9's additional branch has second cutoff exponent $<6/11$ and is contained in the new Paper 13 branch. The stated balanced saving comes from the Paper 6 subblock proposition. [Paper 6, `eq:box`, §5.3, Proposition `prop:subblock` and `sec:outer`](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex) · [Paper 9, Theorems 1–3](../paper/SpectralNineEighths_UnconditionalTruncatedGoldbach.tex) · [Paper 13, §1](PAPER13_UNCONDITIONAL_3422_3037_DRAFT.md)

**Sharp $m,n$ endpoints.** Define the nonzero part of a sharp block by subtracting its zero frequency (3.2) from the exact count. Replace the two interval indicators by smooth ones with transitions of normalized width $q^{-\lambda}$ at the endpoints, for a small fixed $\lambda>0$. For an $m$-endpoint the discrepancy in the original line count is at most

$$
\sum_{d\asymp D}\sum_{m\,\text{in the transition}}\tau(H-dm)
\ll_\varepsilon q^\varepsilon(q^{1-\lambda}+q^{1-\beta}),
$$

where only $0<dm<H$ contributes. Swapping the two sides gives the same estimate at each $n$-endpoint. The change in the zero frequency is $O(q^{1-\lambda})$ by (3.2). For fixed $d,e$, each altered segment of the fibre profile has length $O(q^{-\lambda})$ in the integration coordinate, and the absolute sum of $L$ over the admissible divisors is $O(q)$. These bounds apply even if the transition intervals overlap.

Write $F_\lambda$ for the smoothed profile, with its divisor dependence understood. Each derivative of total order $i$ in the fibre variable and normalized divisor coordinates has supremum $O_i(q^{i\lambda})$. The support is in a common compact subinterval of $(0,1)$. Consequently

$$
|\widehat F_\lambda(\xi)|\ll_M \min\{1,q^{M\lambda}|\xi|^{-M}\}.
$$

For $\beta\le1/2$ use outer padding $\kappa=2\lambda$, placing a smooth cutoff at the nominal scale $(AB/P_*)q^{2\lambda}$. Uniformly in $d,e$ the omitted frequencies satisfy $|\nu|\gg L^{-1}q^{2\lambda}$, with a constant depending on the fixed supports. For $M>1$, comparison with the decreasing integral gives the per-fibre bound, including the Poisson prefactor,

$$
L\sum_{|\nu|\gg L^{-1}q^{2\lambda}}
|\widehat F_\lambda(\nu L)|
\ll_M q^{M\lambda}L^{1-M}(L^{-1}q^{2\lambda})^{1-M}
=q^{-(M-2)\lambda}.
$$

The total outer tail is $O(q^{2-2\beta-(M-2)\lambda})$. Choose $M$ after fixing $\lambda$, for example with $(M-2)\lambda>4$.

For the retained part, $|U|\ll q^{2\lambda}$. Derivatives in the Fourier argument insert bounded powers of the fibre variable under the integral. In a scaled mixed derivative of order $i$, terms with $j$ derivatives falling directly on the profile cost $q^{j\lambda}$ from those derivatives. The remaining factors of $U$ from the chain rule cost at most $q^{2(i-j)\lambda}$. The scaled frequency cutoff and its derivatives are bounded. The amplitude therefore has derivatives of order $i\le4$ bounded by $O_i(q^{2i\lambda})$. Type I partial summation uses the supremum and total variation in the long coordinate, giving a cost $O(q^{2\lambda})$, including the compensating phase from its second reciprocity and the long variable rescaling. For Type II take the three logarithmic coordinates on a fixed compact box. If $\Psi$ is the resulting amplitude, $(1-\Delta_{\mathbb R^3})^2\Psi$ has $L^1$ norm $O(q^{8\lambda})$. Fourier inversion with the integrable majorant $(1+4\pi^2|\xi|^2)^{-2}$ on $\mathbb R^3$ gives a separation cost $O(q^{8\lambda})$. A sharp divisor endpoint in $v$ adds the $O(\log(2B))$ factor from Paper 6's half-integer interpolation, and the $u$-interval is absorbed in the bounded coefficient.

After this separation the logarithmic Fourier twists enter the coefficient sequences and have modulus one. The envelopes $W_A,W_M$ in the Type II Cauchy step of Paper 6 are fixed. Its internal Poisson tail and separated inverse Bessel weight in (Sp.2)–(Sp.3) therefore use those fixed envelopes, so their high derivative orders do not differentiate $F_\lambda$. Fix the spectral truncation parameter $\rho$ for the parent, then take the inner Poisson padding $0<\chi\le\lambda$ small enough to meet that proof's bounds, with $2\lambda+\chi\le\rho/2$. The inverse Bessel weight uses the order $D_W=2B_1+A_1+5$ fixed by $\rho$ in Paper 6. The inner Poisson tail uses its own freely chosen Schwartz order for $\chi$.

There are a fixed padding threshold $\kappa_\beta>0$ and a constant $C_\beta\ge1$, depending on the spectral proof at the chosen parent, for which the retained contribution is

$$
\ll_{\beta,V,\lambda,\varepsilon}
q^{1-\delta_6+8\lambda+C_\beta(2\lambda+\chi)+\varepsilon}.
$$

Here $\varepsilon$ includes divisor and dyadic losses. The Type I completion bound is linear in the variation norm. The separated Type II bounds are uniform in the unit-modulus twists and are integrated against $\widehat\Psi$. The remaining scale losses are the $H^{O(\kappa+\chi)}$ of Paper 6. For example, take

$$
0<\lambda<\min\left\{\frac{\beta}{2},\frac{\kappa_\beta}{2},
\frac{\rho}{8},\frac{\delta_6}{4(8+3C_\beta)}\right\},
\qquad
0<\varepsilon<\frac14\min\{\lambda,\beta,\delta_6\}.
$$

The retained blocks, discarded tail, original count discrepancy and zero-frequency discrepancy all have a fixed power saving.

For $\beta>1/2$ put $\gamma=2\beta-1$ and choose $0<\lambda<\gamma$. Summing the same Fourier bound directly over all nonzero frequencies gives $O_M(q^{\gamma-M(\gamma-\lambda)})$ per fibre, since $L\asymp q^\gamma$. Taking $M$ large after fixing $\lambda$ absorbs the entire divisor-pair count. The same two endpoint comparisons complete this range. Thus sharp cofactor intervals give a positive exponent, with the table's explicit exponents proved for smooth cofactors. The pointwise fibre argument uses different estimates from the additive Fourier supremum for a sharp one-sided divisor box in Paper 5, Theorem 1. [Paper 5, Theorem 1](../paper/MidscaleSharpBox_LocalizedRoughParity_GRH.tex) · [Paper 6, `sec:reduction`, (Sp.2)–(Sp.3), and Proposition `prop:subblock`](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex)

The zero and nonzero estimates prove the unconditional and RH assertions. On the support, each normalized factor $(\log m)/(\log q)$ and $(\log n)/(\log q)$ is bounded in all fixed-order scaled seminorms, and the same applies to the divisor logarithms. The estimates thus hold uniformly with the normalized logarithms inserted. Two more powers of $\log q$ in the unconditional saving suffice to restore the original logarithms. □

**Localization of the full kernel.** On the same scaled compact support, $dm+en\ll_V q$. Consequently the congruence term in $K_q(dm,en)$ is a finite sum of exact lines $dm+en=kq$ with positive integers $k\ll_V1$. All four variables lie below $q$ for large $q$, so the unit restriction modulo $q$ is automatic. Each line uses (3.1) with $H=kq$. The nonvanishing terms have squarefree $g\mid k$. The masks $(a,g)=(b,g)=1$ persist, and the zero-mode Euler factors at primes dividing $kq$ have uniformly bounded total weighted mass for fixed $k$. The same proofs and exponents apply with the ambient parameter $H=kq$. In the Baker rows $q\nmid b$ gives $G=(b,\nu C)\le k|\nu|$, which stays within the permitted padding. The principal-character subtraction has no line constraint. At fixed $m,n$, apply two-dimensional partial summation to the two Möbius sums with weight $V$ and the other smooth localized factors, and then sum the $O(M_1M_2)$ choices of $m,n$. The factor $1/(q-2)$ makes the resulting bound $O_{A,\beta,V}(q(\log q)^{-A})$ unconditionally and $O_{\beta,V,\varepsilon}(q^{\beta+\varepsilon})$ on RH. The argument also allows separate sharp endpoints in all four variables.

## 4. Theorem 3. The divisor-scale coverage and its complement

Let $f\in C_c^\infty((0,1))$, extended by zero, and write $I_f=\int_0^1 f(x)\,dx$. The exact-line, zero-frequency-centered contribution of a divisor rectangle $\mathcal D\times\mathcal E$ is
$$
\sum_{\substack{d\in\mathcal D\\e\in\mathcal E}}
\mu(d)\mu(e)\log d\log e
\left(\sum_{dm+en=H}f(dm/H)
 -\mathbf 1_{g\mid H}\frac{Hg}{de}I_f\right),
\qquad g=(d,e).
\tag{4.1}
$$
Here $m,n\ge1$. The exponents $u,v\in[0,1]$ specify proportional divisor scales $D_1\asymp q^u,D_2\asymp q^v$. In a grid built from the actual logarithms of scales up to $H=2q$, one can clip $\log_q D_i$ at $1$. Equivalently one can use $\log_H D_i$, since the change is $O(1/\log q)$ and every application to a family of boxes uses fixed inward margins. Put $r=\max(u,v)$, $\ell=\min(u,v)$.

**Theorem 3.** The contribution on the exact line from $\min(A,B)\le q/(\log q)^K$ is $o(q)$ in absolute value for every fixed $K>10$, even before summing the divisor signs. For the centered contribution (4.1), the downward completion of Paper 13's directed polygon and its transpose has the description
$$
r<\frac23,\qquad \ell<F(r),\qquad
F(r)=
\begin{cases}
3/5 & 0\le r\le 2/5,\\
(5-2r)/7 & 2/5\le r\le 5/9,\\
(5-4r)/5 & 5/9\le r\le 25/44,\\
6/11 & 25/44\le r\le 421/726,\\
(542-264r)/713 & 421/726\le r\le 1768/3037,\\
(4-5r)/2 & 1768/3037\le r\le 2/3.
\end{cases}
\tag{4.2}
$$
The maximum of $u+v$ on the closure of this completed spectral region is $3422/3037$, attained only at $(1768/3037,1654/3037)$ and its transpose. Under Dirichlet GRH every fixed $v<1/2$ is also covered, with the bound $O_{f,\varepsilon}(q^{1/2+v+\varepsilon})$ in (4.1), uniformly in the other divisor scale. The reflected estimate applies when $u<1/2$. The complement of these open coverage tests in the full square is
$$
\mathcal U_{\rm rem}
=\{5/9\le r<3/5,\ \ell\ge F(r)\}
 \ \cup\ \{3/5\le r\le 1,\ \ell\ge 1/2\},
\qquad
\mathcal U_{\rm rem}\subset[1/2,1]^2 .
\tag{4.3}
$$
The covered contributions admit fixed power savings on fixed compact subsets of the stated regions. The complement in (4.3) specifies where these estimates leave a centered two-Möbius term.

### 4.1. Endpoints and the exact ordered envelope

Put $L_0=q/(\log q)^K$. At fixed $A+B=H$ each absolute divisor sum with either choice of the logarithmic numerator or reciprocal weight is bounded by $\tau(A)\tau(B)(\log H)^2$. The inequality $\tau^2(n)\le\tau_4(n)$ follows at each prime power from $(j+1)^2\le\binom{j+3}{3}$, where $\tau_4(n)$ counts ordered factorizations into four positive integers. Summing three harmonic factors gives $\sum_{n\le X}\tau_4(n)\ll X(1+\log X)^3$. Cauchy–Schwarz now gives
$$
(\log H)^2\sum_{A\le L_0}\tau(A)\tau(H-A)
 \ll (\log H)^2
 \big(L_0(\log H)^3\cdot H(\log H)^3\big)^{1/2}
 \ll q(\log q)^{5-K/2}.
$$
The reflected endpoint has the same bound. This estimate is for the physical line. Section 5 treats the endpoint of a fixed relative interval using a prime-pair upper bound.

In Paper 13, §1, the directed region is the union of the four open domains with common lower edge $a+b>1$,
$$
\begin{array}{c|l}
\text{component}&\text{upper constraints}\\ \hline
{\cal D}_{\rm spec}&5a+2b<4,\quad 2a+9b<6\\
{\cal D}_{\rm imp}&5a+2b<4,\quad 2a+7b<5,\quad 4a+5b<5\\
{\cal D}_{9/8}&a+b<9/8,\quad b<6/11,\quad 5a+2b<4\\
{\cal D}_{3422/3037}&b<6/11,\quad 5a+2b<4,\quad 264a+713b<542 .
\end{array}
$$
Paper 13, Theorem 3, identifies its projection $2/5<a<2/3$ and its upper envelope, the last five pieces of (4.2). To apply the nonzero-frequency estimate, fix a strictly admissible parent $(a_0,b_0)$ dominating the two scales. After grouping by $g=(d,e)\mid H$, set $\delta_0=\log_H g$. On the actual reduced block the two exponents are $a_0-\lambda-\delta_0$ and $b_0-\mu-\delta_0$, with $\lambda,\mu\ge0$, and $P_*=H/g$. This is the contraction in [P13, §2.1, (2.2)]. For $\mathcal D_{3422/3037}$, [P13, §6.1] applies the contracted corner bounds and the routing tests to these actual reduced blocks. Sections 6.3–6.4 absorb the frequency padding and reinsert the Poisson factor $P_*/(AB)$ at reduced scales $A,B$. For $\mathcal D_{\rm spec}$ and $\mathcal D_{\rm imp}$ the corresponding input is [P6, Proposition `prop:subblock`]. The old $9/8$ component is contained in $\mathcal D_{3422/3037}$.

At a sharp divisor endpoint, [P13, §2.1] puts the transition at the half-integer boundary and makes it narrower than the integer gap. On a proportional interval of reduced scale $B$ the separated Fourier transform is bounded by a constant times $\min(1,|\xi|^{-1},B|\xi|^{-2})$. Its $L^1$ cost is $O(\log(2H))$, and the integer cutoff is preserved. For a strict parent, each retained reduced block therefore has a bound $O(ABH^{-\sigma+\varepsilon})$ before multiplication by $P_*/(AB)$, with $\sigma>0$ depending on the parent. Restoring the divisor logarithms and summing the logarithmically many signed frequency blocks and the admissible gcds costs at most $H^\varepsilon$ after relabeling $\varepsilon$. The bound for (4.1) is $O_{f,a_0,b_0,\varepsilon}(H^{1-\sigma+\varepsilon})$. For $r+\ell<1$ with a fixed product gap, the spacing $Hg/(de)\gg q^{1-r-\ell}$ in the nonzero Poisson sum also gives an arbitrary power saving by rapid decay. Points on $r+\ell=1$ within (4.2) have an admissible parent strictly above both coordinates. At $r\le2/5$ the ordinate $3/5$ records the constant continuation used for downward completion. Here $\ell\le r\le2/5$, strictly below the product threshold.

For clarity, reflection gives no additional ordered edge. When the directed first coordinate equals $r$, the stated directed envelope applies. When the directed second coordinate equals $r$, all four domains require $r\le3/5$ on their closures. For $r<5/9$ every ordered point is already below $F$; at $r=5/9$ the only remaining candidate is $\ell=r$, and both Paper 6 components meet their strict boundaries there. For $r>5/9$ the last two directed components have second coordinate $<6/11$, so only the first two can yield a reflected candidate. They give, respectively,
$$
\ell<\frac{6-9r}{2}\le\frac{5-7r}{2}
\quad\text{and}\quad
\ell<\frac{5-7r}{2}.
$$
On $5/9\le r\le 1768/3037$, $F(r)\ge (5-4r)/5\ge(5-7r)/2$. On $1768/3037\le r\le3/5$, $F(r)=(4-5r)/2\ge(5-7r)/2$. Thus the directed union and its transpose in the unit square equal the region in (4.2) intersected with $u+v>1$. Monotonicity of $F$ preserves (4.2) when both coordinates decrease. Conversely, for $2/5<r<2/3$, $F(r)>1-r$, and any $\ell<F(r)$ is strictly dominated by a point in the directed polygon. Increase $r$ a little, then choose a second coordinate above both $\ell$ and the lower edge. For $r\le2/5$, a parent just to the right of $2/5$ dominates both coordinates. These observations give the claimed strict downward completion. Its relative closure in $[0,1]^2$ has $r\le2/3$ and $\ell\le F(r)$. In fact, scaling a point of that weak region toward the origin gives points satisfying both strict inequalities, and continuity gives the reverse inclusion.

The common values of adjacent pieces at the five joins are $3/5,\ 5/9,\ 6/11,\ 6/11,\ 1654/3037$, in order. The first five slopes of $r+F(r)$ are $1,\ 5/7,\ 1/5,\ 1,\ 449/713$; the last is $-3/2$. Thus $r+F(r)$ has its unique maximum at $1768/3037$, where $F(r)=1654/3037\le r$. Equality forces $\ell=F(r)$, giving the two stated points in the closure. The linear certificate on the last Paper 13 component is
$$
a+b=\frac{449}{3037}(5a+2b)+\frac3{3037}(264a+713b).
$$
The extremal calculation here concerns the spectral region.

### 4.2. The GRH strip at the smaller divisor

Fix an interval $e\asymp E$ with $E\asymp q^v,\ v<1/2$, and another $d\asymp D$, where $1\ll D\ll q$ includes proportional scales up to $H$. It suffices to prove $O_{f,\varepsilon}(q^{1/2+\varepsilon})$ for the inner centered $d$-sum at each $e$; factors $\log d,\log e$ are absorbed into $q^\varepsilon$. Since $e<q$ for all sufficiently large $q$, compatibility gives $g=(d,e)\in\{1,2\}$. For a fixed compatible $g$, put $d=ga,\ e=gb,\ C=H/g$ and $c=(C,b)\in\{1,2\}$. The relation is
$$
(a,b)=1,\qquad am\equiv C\pmod b .
$$
It forces $m=ck$, and the resulting congruence is $ak\equiv C/c\pmod{b'}$, where $b'=b/c$ and $(C/c,b')=1$. As $f$ has support in $(0,1)$, the congruence in this sum ensures $n=(H-dm)/e>0$. Dirichlet character orthogonality gives the coefficients of this congruence, with the same formula for modulus $1$. The condition $(a,b)=1$ adds, at most, a restriction modulo $2$ beyond the character's unit condition modulo $b'$.

On an $a$ interval of scale $D/g$, the Dirichlet-GRH estimate of Paper 5, Lemma 1.1, gives partial sums $O_\varepsilon((D/g)^{1/2}q^\varepsilon)$ for $\mu(ga)\chi(a)$ with the unit masks. Indeed, for $g=2$ the coefficient is $-\mu(a)\mathbf 1_{2\nmid a}$; a mask at $2$ is incorporated by lifting the character to $\operatorname{lcm}(2,b')$. The lemma also applies to the principal character.

For $x\asymp D/g$, put $M_0=H/(cD)$, $w_x(k)=f(gc xk/H)$, and $U_\chi(x)=\sum_{k\ge1}\chi(k)w_x(k)$. Two bounds from character Parseval yield
$$
\left(\frac1{\varphi(b')}\sum_{\chi\ne\chi_0}|U_\chi(x)|^2\right)^{1/2}
 \ll_f \sqrt{\min(M_0,b')}.
\tag{4.4}
$$
If the length is at most $b'$ up to a fixed constant, each residue contains $O(1)$ points and ordinary Parseval bounds the square by $O_f(M_0)$. For larger lengths, the weighted sum on each unit residue differs from $b'^{-1}\int_0^\infty w_x(t)\,dt$ by $O_f(1)$, by bounded variation. Subtract this common term from each coordinate of the residue vector before using Parseval. This gives the square bound $O_f(b')$. Both arguments apply with $w_x$ replaced by $x\partial_x w_x$, since it uses the fixed profile $z f'(z)$. Individual factors $\chi(C/c)$ have absolute value one. Abel summation in $a$, followed by Cauchy–Schwarz for the normalized character average, bounds the nonprincipal contribution by
$$
\ll_{f,\varepsilon} (D/g)^{1/2}q^\varepsilon\,\sqrt{\min(M_0,b')}
\ll_{f,\varepsilon} q^{1/2+\varepsilon}.
$$

For the principal term, inclusion–exclusion on $(k,b')=1$ and sum–integral comparison give
$$
\frac{U_{\chi_0}(x)}{\varphi(b')}
=\frac{H}{gcxb'} I_f+O_f\big(\tau(b')/\varphi(b')\big).
\tag{4.5}
$$
The first term at $x=a$ is $HgI_f/(de)$, exactly the zero term in (4.1). The same error bound applies after $x\partial_x$ to the difference in (4.5), by applying the sum–integral comparison to $z f'(z)$. Abel summation and the principal Möbius bound now yield $O_{f,\varepsilon}(q^{1/2+\varepsilon})$ for this centered term. Counting $e$ proves the strip estimate. Reflection replaces $f(x)$ by $f(1-x)$.

For $r<5/9$ we have $F(r)>r$, and for $5/9\le r<3/5$ we have $F(r)>1/2$. At $r=3/5$ the last branch of $F$ is $1/2$, and it decreases thereafter. Complementing (4.2) and $\ell<1/2$ proves (4.3) with its stated equality conventions. In particular $(5/9,5/9)$ belongs to the residual region and every $(s,s)$ with $0\le s<5/9$ belongs to the covered region. For the $4/9$ balanced numerator threshold of Theorem 2, $s=1-\beta$.

### 4.3. General reflected affine slices near the corner

Fix $m,n\ge1$, put $g_0=(m,n)$, and suppose $g_0\mid H$. Every integer solution in the $d,e$ variables is
$$
d=d_0+\frac{n}{g_0}j,\qquad
e=e_0-\frac{m}{g_0}j,\qquad j\in\mathbb Z ,
\tag{4.6}
$$
for any one integer solution $(d_0,e_0)$. If $g_0\nmid H$ there are no solutions. The two positive divisor windows and the profile $f(dm/H)$ restrict $j$ to the intersection of the corresponding affine ranges. At $d\asymp q^u,e\asymp q^v$, the slice parameters satisfy $m\ll q^{1-u}$ and $n\ll q^{1-v}$, and the arithmetic summand contains
$$
\mu\!\left(d_0+\frac{n}{g_0}j\right)
\mu\!\left(e_0-\frac{m}{g_0}j\right)
\log\!\left(d_0+\frac{n}{g_0}j\right)
\log\!\left(e_0-\frac{m}{g_0}j\right).
$$
At the proportional-scale corner there are boundedly many $m,n$. In any fixed neighborhood of the corner, the slopes can already grow as small powers of $q$. The case $m=n=1$ contains the ordinary reflected Möbius correlation. Under Dirichlet GRH, [P5, Theorem 4, (L.2)] bounds equal-slope reflection on an interval of length $H_0$ in a residue class modulo $r_0$ under the joint condition $Hr_0/H_0\le(\log H)^B$. The bound is $O_{B,\varepsilon}(V_w(H_0/r_0)(\log H)^{-1+\varepsilon})$, where $V_w$ is the supremum plus total variation of the weight on the interval. On a fixed proportional slice with $m=n=1$, restoring the two divisor logarithms gives an upper bound of order $q(\log q)^{1+\varepsilon}$. A neighborhood needs control of unequal slopes, growing parameters, and the centered sum. Equation (4.6) identifies a family of correlations in that sum, whose cancellation is sought after summation over the signed fibres.

Paper 17, Theorem 1 and §5.2, proves logarithmic cancellation for a fixed twist of a balanced kernel and transfers the estimate to a selected positive-frequency local $2/1$ dual tile with fixed separated profiles, $N_0=M=\sqrt q$, and $d\asymp q$. Its §5.3 leaves the signed $2/2$ scalar estimate open. Paper 18, Theorem 1, evaluates an unconditional one-sided $2/1$ moment with one finite Möbius polynomial. Its height width is $\tau=(\log q)^{-b}$ and its twist cutoff is $q(\log q)^k$ for $1/2<b<1$ and $0\le k<2(1-b)$. For $m\asymp M$ and $n\asymp N$, the factor $\exp(it\log(n/m))$ in [P18, (2.1)] gives the height-averaged aspect bound $(1+\tau|\log(N/M)|)^{-B_0}$ in [P18, (2.2)]. At a fixed dyadic product scale, the sum of this bound over dyadic aspects is $O_{B_0}(\tau^{-1})$ for $B_0>1$ [P18, §6.1].

In the signed $2/2$ detector here, after the mixed numerator differentiation and specialization $a=s$, $b=t$, the Mellin phase and inverted detector weight in (2.1) depend on the combined products $A=d_1m$ and $B=d_2n$. At fixed $(A,B)$ they are constant across factorizations, so height averaging of this phase supplies no decay in the internal ratio $m/n$. The coefficients still contain the individual factors $\log m\log n$. A bound for the two signed reciprocal sequences with the weights and block uniformity of (4.1) remains open. These results add no covered cells to (4.3).

## 5. Theorem 4. A single necessary-and-sufficient residual condition

For $f\in C_c^\infty((0,1))$, $1\le d,e\le H$, and $g=(d,e)$, define

$$
h_{d,e}(f)=\sum_{dm+en=H} f(dm/H)
-\mathbf 1_{g\mid H}\frac{Hg}{de}\int_0^1 f(x)\,dx . \tag{5.1}
$$

When $g\mid H$, set $L=Hg/(de)$, $b=e/g$ and $m_0\equiv (H/g)\overline{d/g}\pmod b$. Progression Poisson gives

$$
h_{d,e}(f)=L\sum_{k\ne0}\widehat f(kL)e_b\bigl(k(H/g)\overline{d/g}\bigr). \tag{5.2}
$$

The incompatible fibre is zero, and the phase for $b=1$ is $1$. To verify the sign and scale, extend the sum in the class $m_0$ to $m=m_0+bj$, $j\in\mathbb Z$. Its argument $dm/H$ has spacing $1/L$, and its offset in units of that spacing is $m_0/b$. The support of $f$ enforces $m,n\ge1$. With the stated Fourier convention the phase has the plus sign in (5.2). To compare with [P13, §2.1, (2.1)], set $a=d/g$, $C=H/g$ and $F_0(x)=f(1-x)$. Then $\widehat F_0(\xi)=e(-\xi)\widehat f(-\xi)$. Reversing the frequency in the complementary progression gives $\widehat f(kL)e(kL)e_a(-kC\bar b)$. By (3.5) its phase is $e_b(kC\bar a)$, including the modulus-one convention.

Form a partition of $1\le d,e\le H$ into dyadic cells intersected with that finite square. For cells with lower scales $D,E$ use the coordinates $(\min(1,\log_q D),\min(1,\log_q E))$. For a fixed small $\rho>0$, let $\mathcal K_\rho(q)$ be the union of cells whose coordinate is at distance at least $\rho$ from $\mathcal U_{\rm rem}$ in the sup norm relative to $[0,1]^2$. Define the signed residual

$$
\operatorname{Res}_\rho(q;f)=\sum_{\substack{1\le d,e\le H\\(d,e)\notin\mathcal K_\rho(q)}}
\mu(d)\mu(e)\log d\log e\,h_{d,e}(f). \tag{5.3}
$$

One may also use any fixed inward union of dyadic cells with a uniform margin for the estimates in Theorem 3. For the distance convention, the residual consists of the region $\mathcal U_{\rm rem}$ and its inward collar of width $\rho$, at dyadic resolution. The collar lets the estimates be summed at a fixed power. Residuals from two different fixed margins differ by $o_f(q)$ under Dirichlet GRH, as follows by applying the covered-block estimates to the difference of the two cell sets.

**Theorem 4.** Assume Dirichlet GRH. For each $0<\delta<1/2$ choose $f_\delta\in C_c^\infty((0,1))$ with $0\le f_\delta\le1$ and $f_\delta=1$ on $[\delta,1-\delta]$. For any fixed admissible $\rho>0$, the following are equivalent:

$$
\lim_{\delta\downarrow0}\limsup_{\substack{q\to\infty\\q\ {\rm prime}}}
\frac{|\operatorname{Res}_\rho(q;f_\delta)|}{q}=0, \tag{5.4}
$$

$$
R_\Lambda(2q)=2q\mathfrak S(2q)+o(q). \tag{5.5}
$$

If they hold, the number of ordered representations by distinct primes satisfies

$$
\#\{(p_1,p_2):p_1+p_2=2q,\ p_1\ne p_2\}
=\frac{2q\mathfrak S(2q)}{(\log(2q))^2}+o\left(\frac{q}{\log^2 q}\right). \tag{5.6}
$$

The unordered count is half of (5.6). In particular, the asymptotic gives distinct-prime representations for all sufficiently large prime $q$.

### 5.1. The full zero frequency and the covered contribution

By (1.1) and the definition of the fibres, the full weighted sum of (5.1) is exactly

$$
R_\Lambda(H;f)-H\widehat f(0)\mathcal C(H,H;H),\qquad
\mathcal C(Y,Z;H)=\sum_{\substack{d\le Y,\ e\le Z\\(d,e)\mid H}}
\frac{\mu(d)\mu(e)(d,e)\log d\log e}{de}. \tag{5.7}
$$

The evaluation of this zero mode in [P13, §6.4, (6.3)] uses no nonzero-frequency restriction on $(Y,Z)$. To see why it applies to the full cutoffs, factor the double series without the logarithms as $\zeta(1+s)^{-1}\zeta(1+t)^{-1}$ times a multiplicative series. At $p\nmid H$ the numerator of the local quotient is $1-x-y$ and at $p\mid H$ it is $1-x-y+pxy$, with $x=p^{-1-s},y=p^{-1-t}$. The denominator is $(1-x)(1-y)$. The quotient's nonconstant coefficients are supported at positive powers of both $p$ variables, with common coefficient $-1$ or $p-1$. Evaluating at $s=t=0$ gives the local singular-series factors. The weighted absolute coefficient sums with an extra factor $d^\theta$ or $e^\theta$, $0<\theta<1$, are $O_{\theta,\varepsilon}(H^\varepsilon)$, since the off-$H$ prime increments are summable and the contribution of primes dividing $H$ is bounded by the product of $1+O_\theta(p^{-1+\theta})$.

For a convolution factor at $d$, let $L_Y(d)=\sum_{m\le Y/d}\mu(m)\log(dm)/m$ and fix $0<\omega<1/2$. The RH Mertens bound and the value and derivative of $1/\zeta$ at $1$ give

$$
L_Y(d)+1\ll_\omega (1+\log d)(Y/d)^{-1/2+\omega}
$$

for $d\le Y$, and the same inequality for $d>Y$ with the sum empty. Applying it to $L_Y(d)L_Z(e)-1=(L_Y(d)+1)L_Z(e)-(L_Z(e)+1)$, with $|L_X(d)|\ll(1+\log X)^2$ on its support, reduces the error to the weighted coefficient bounds with moment exponent $1/2-\omega/2$. This choice absorbs $1+\log d$ or $1+\log e$ in the respective term. At $Y=Z=H$, take $\omega$ and the small power in the coefficient bounds sufficiently small in terms of $\varepsilon$, then absorb the remaining logarithms. This gives $\mathcal C(H,H;H)=\mathfrak S(H)+O_\varepsilon(H^{-1/2+\varepsilon})$. This is the ordinary-RH specialization of [P13, §6.4] at cutoff exponents $a=b=1$.

On $\mathcal K_\rho(q)$, the nonzero-frequency estimates of Theorem 3 have a uniform fixed saving. Indeed the coordinates range over a compact subset of the covered region, which can be covered by finitely many strict Paper 13 cutoff parents, elementary short-product ranges, and closed inward portions of the GRH strips. Each cell lies in the corresponding physical box for all sufficiently large $q$. The scales $q$ and $H$ differ by a constant factor, which preserves every fixed margin. Take a positive exponent $c_\rho$ smaller than the available savings in this finite cover, with room for divisor logarithms. For fixed $f,\rho$ all covered cells in (4.1) are then bounded by $C_{f,\rho}q^{1-c_\rho}$ for all sufficiently large $q$. There are $O(\log^2 q)$ cells, so the covered contribution is $o_{f,\rho}(q)$. Thus for every fixed $f$,

$$
R_\Lambda(H;f)-H\widehat f(0)\mathfrak S(H)
=\operatorname{Res}_\rho(q;f)+o_{f,\rho}(q). \tag{5.8}
$$

### 5.2. Endpoint control by the Selberg upper-bound sieve

Let $I$ be an interval of length $T$ in $[1,H)$ and sieve $x(H-x)$ for $x\in I$. For a squarefree $d$ the number of root classes is multiplicative, with $\nu(p)=1$ for $p\mid H$ and $\nu(p)=2$ otherwise. The Chinese remainder theorem gives the divisor count $T\nu(d)/d+O(\nu(d))$. Take Selberg level $z=H^{1/10}$, which is smaller than $q$ for large $q$. For completeness, with $g(p)=\nu(p)/p$ on $p\le z$, the quadratic Selberg denominator for weights supported on $d\le z$ is

$$
G(z)=\sum_{\substack{d\le z\\d\text{ squarefree}}}\prod_{p\mid d}\frac{g(p)}{1-g(p)}\gg(\log z)^2 .
$$

For the lower bound, the odd terms majorize $\sum_{d\le z,\ d\text{ odd}}\mu^2(d)2^{\omega(d)}/d\asymp (\log z)^2$. This follows by writing its unweighted-coefficient Dirichlet series as $\zeta(s)^2$ times an Euler product absolutely convergent for $\Re s>1/2$ and positive at $s=1$, then using the harmonic sum of the divisor function. The minimizing Selberg weights have $|\lambda_d|\le\prod_{p\mid d}(1-g(p))^{-1}\ll(\log z)^2$. One sees this by diagonalizing the main quadratic form as $\sum_r (\prod_{p\mid r}(1-g(p))/g(p))(\sum_{r\mid d}\lambda_d g(d))^2$ and minimizing with $\lambda_1=1$. Consequently the remainder in the square-of-divisor-sum majorant is at most $O(z^2(\log z)^C)$, since $\nu([d,e])\le\tau(d)\tau(e)$. Prime pairs with one prime at most $z$ contribute $O(z)$ pairs. This proves the uniform bound

$$
\#\{x\in I:x,H-x\text{ both prime}\}\ll \frac{T}{\log^2 H}+H^{1/5}(\log H)^C+H^{1/10}. \tag{5.9}
$$

The number of proper prime powers up to $H$ is $O(\sqrt H\log H)$. Multiplying (5.9) by $(\log H)^2$ and adding the total von Mangoldt contribution of pairs containing such powers gives, uniformly in $0<\delta<1/2$,

$$
0\le R_\Lambda(H)-R_\Lambda(H;f_\delta)\le C_0\delta H+o(H), \tag{5.10}
$$

by taking the two endpoint intervals of length at most $\delta H$ (with harmless integer rounding). The constants here do not depend on the profile of $f_\delta$. Also $0\le1-\widehat f_\delta(0)\le2\delta$ and $\mathfrak S(H)\ll1$ along $H=2q$.

### 5.3. The two directions and removal of the prime weights

Let $D(q)=[R_\Lambda(H)-H\mathfrak S(H)]/q$. Equations (5.8)–(5.10) show that, for each fixed $\delta$,

$$
\limsup_{q\to\infty}\left|D(q)-\operatorname{Res}_\rho(q;f_\delta)/q\right|\le C_1\delta. \tag{5.11}
$$

If $D(q)\to0$, (5.11) bounds the inner limsup of (5.4) by $C_1\delta$. Conversely (5.4) and (5.11) force $\limsup|D(q)|=0$. The order of the limits permits the analytic errors in (5.8) to depend on $f_\delta$. Cancellation is required for the one signed sum (5.3). An absolute sum over its individual fibres would be a stronger requirement.

Equation (2.9) also makes (5.4) equivalent to $\mathscr E_\eta(q)=o(q^{-2\eta})$ at any fixed $0<\eta<1/16$. The model evaluation and principal-tail repair explain how this single scalar threshold passes to the physical-space criterion.

For fixed $\delta$, on $\delta H\le x\le(1-\delta)H$ the weight of prime pairs is $(\log H)^2(1+O_\delta(1/\log H))$. The proper-prime-power error is $o(H)$ in the weighted count. The endpoint contributions are $O(\delta H)+o(H)$ with von Mangoldt weights by (5.10), and $O(\delta H/\log^2 H)+o(H/\log^2 H)$ without weights by (5.9). Taking $q\to\infty$ and then $\delta\downarrow0$ gives the ordered-prime asymptotic. Removing the sole equal-prime pair $(q,q)$ proves (5.6). Its main term is also asymptotic to $\mathfrak S(H)\int_2^{H-2}dt/(\log t\log(H-t))$.

### 5.4. Scope of the equivalent condition

Hypothesis 1.1 of Gou–Wang–Xu supplies an unnormalized, shift-uniform $2/2$ ratios formula for primitive characters at every conductor $Q>1$, including composite conductors. It fixes $0<\omega_D\le 1/2$ and assumes the estimate for every fixed $0<\eta<\eta_0$ for some $\eta_0>0$. Its numerator real parts are $1/2$, its denominator real parts are $1/2+\eta$, and the maximum height $T$ of the four independent shifts is at most $100\log(2Q)$. The error is $O_{\eta,\varepsilon}(Q^{1-\omega_D+\varepsilon}(1+T)^B)$ for every $\varepsilon>0$, with $B$ and $\omega_D$ independent of $\eta$. Their Theorem 1.1 assumes both Dirichlet GRH and Hypothesis 1.1 and gives a Goldbach error $O_\varepsilon(H^{1-\omega_D+\varepsilon})$ for all even targets. The condition (5.4) concerns one target sequence, one signed average with the endpoint convention above, and only the centered fibres left by the covered cells. Its threshold is $o(q)$ after summation, consistent with the strength of the equivalent asymptotic (5.5). [Gou–Wang–Xu, Hypothesis 1.1 and Theorem 1.1](https://arxiv.org/html/2611.18825v1#S1).

## Appendix A. Lean 4.36.0 finite-certificate contract

The proposed module is *FareyGoldbach/N2QCoverageResidual.lean*. The repository's *lean-toolchain* and *lakefile.toml* pin Lean and Mathlib to version 4.36.0. Use the namespace $\texttt{FareyGoldbach.N2QCoverageResidual}$. The geometry and exponent rows for actual scales are over $\mathbb R$, with exact rational coefficients. The finite reindexing uses $\mathbb N$ for positive divisors, $\mathbb Z$ for progression parameters, and $\mathbb C$ for character orthogonality. The tables specify proposed declarations. The analytic interface fields below are explicit hypotheses of the assembly theorem.

### A.1. Coverage geometry

Import *FareyGoldbach/Spectral3422.lean* and *FareyGoldbach/SpectralFourNinths.lean*. Define $Q=[0,1]^2$, $r=\max(u,v)$, $\ell=\min(u,v)$, and $F$ by the six ordered branches of (4.2), continuing the last affine branch for $r>2/3$. Define $S=\{(u,v)\in Q:r<2/3,\ \ell<F(r)\}$, $G=\{(u,v)\in Q: \ell<1/2\}$, and $U_{\rm rem}$ by (4.3).

| Proposed declaration | Exact proposition or proof contract |
|---|---|
| $\texttt{frontier\_joins}$, $\texttt{continuousOn\_F}$, $\texttt{antitoneOn\_F}$ | The adjacent formulas agree at $2/5,5/9,25/44,421/726,1768/3037$, with common values $3/5,5/9,6/11,6/11,1654/3037$, respectively. Glue the affine pieces to obtain continuity and antitonicity on $[0,2/3]$. |
| $\texttt{directed\_envelope}$, $\texttt{reflected\_below\_envelope}$ | For $2/5\le a\le2/3$, identify $F(a)$ with $\texttt{Spectral3422.directedUnionUpper3422}(a)$ via its piecewise formula. On $Q$, the directed region united with its transpose is exactly $S\cap\{u+v>1\}$. In the reflected case with $r>5/9$ only the first two directed branches are possible. Bound their respective ordinates by $(6-9r)/2$ and $(5-7r)/2$, then compare with $F$ on the corresponding intervals. |
| $\texttt{spectralCovered\_iff\_dominated}$ | On $Q$, membership in $S$ is equivalent to the existence of a strict directed parent or its transpose strictly above both coordinates. Use $F(r)>1-r$ on $2/5<r<2/3$ and the right-hand continuation at $2/5$. A finite rectangular subcover of any compact inward subset gives finitely many such parents with fixed coordinate margins. |
| $\texttt{closure\_spectralCovered\_eq}$ | In $\mathbb R^2$, $\overline S=\{(u,v)\in Q:r\le2/3,\ \ell\le F(r)\}$. The right side is closed by continuity on $[0,2/3]$. For the reverse inclusion, dilate any point on it by $1-\epsilon$, with $0<\epsilon<1$, and let $\epsilon\downarrow0$. Since $F$ is antitone and $F\ge1/3$, the dilated point lies in $S$, including the case $\ell=0$. |
| $\texttt{closed\_max\_iff}$, $\texttt{strict\_supremum}$ | On $\overline S$, $u+v\le3422/3037$, with equality exactly at $(1768/3037,1654/3037)$ and its transpose. Use the slopes of $r+F(r)$ on all six pieces and $\ell\le F(r)$. The identity $\texttt{Spectral3422.product\_lp\_identity}$ also certifies the newest polygon's product bound. Inward points approach the extremizers, proving the corresponding $\operatorname{IsLUB}$ for $S$. |
| $\texttt{covered\_or\_residual}$, $\texttt{residual\_upper\_square}$, $\texttt{residual\_swap}$, $\texttt{diagonal\_critical}$ | $Q\setminus(S\cup G)=U_{\rm rem}\subseteq[1/2,1]^2$ and the remainder is invariant under exchange. Include $F(5/9)=5/9,\ F(3/5)=1/2,\ F(2/3)=1/3$. For $0\le s\le1$, the diagonal $(s,s)$ is covered exactly for $s<5/9$. The critical point is consistent with $\texttt{SpectralFourNinths.balanced\_endpoint\_excluded}$. |

Expose the branches before applying $\texttt{norm\_num}$, $\texttt{ring}$, or $\texttt{linarith}$. Keep the closure and finite subcover statements separate from any analytic estimate on an integer block.

### A.2. Balanced exponents and outer-frequency budget

Import *FareyGoldbach/ElementarySixThirteenths.lean*. Its $\texttt{MobiusKloosterman.balanced\_cutoffs}$, $\texttt{balanced\_typeI}$, $\texttt{balanced\_factor}$, $\texttt{balanced\_meeting}$ and $\texttt{balanced\_fourth}$ use $\texttt{Rat}$. The proposed real statements use the same affine expressions with casts of the constants, and linear arithmetic after splitting positive parts on the recorded guards.

| Proposed declaration | Exact proposition or proof contract |
|---|---|
| $\texttt{baker\_fixed\_saving}$ | In $\mathbb Q$, $(1/3)^4/2100=1/170100>0$. For $1\le b'\le b$, $(b')^{1/3}\le b^{1/3}$ and $(b')^{5/6}\le b$. These powers encode the interval length and product tests when the reduced modulus $b'$ is squarefree. The choice of interval representatives, their comparability constants, and Baker's bound belong to the analytic interface. |
| $\texttt{elementary\_rows\_real}$ | Put $r=1-\beta,\ c=2r-1,\ s_0=(r-c)/3,\ t_0=(r-c)/2=(1-r)/2$ for $6/13\le\beta\le1/2$. Prove $0\le c,\ 7c\le r,\ c\le s_0\le t_0\le r/2$. For $0\le j\le c$ each Type I row at $s_0$, namely $j-r$ and $j+s_0-r/2$, is at most $E=(7c-r)/8$. For $s_0\le t\le t_0$ the rows $(j-t)/2,\ j-t/2-r/2,\ j+t/4-r/4$ are at most $E$. For $t_0\le t\le r/2$, the positive parts in (3.4) vanish since $j\le t,\ 2t\le r$, and the remaining row $(3j-t)/4$ is at most $E$. At $j=c,t=t_0$ the Weil and fourth-moment rows equal $E=(6-13\beta)/8$. The Type I nonzero row at $j=c$ also satisfies $(4c-r)/6=(3-7\beta)/6\le(5-11\beta)/12$. |
| $\texttt{deltaElem\_positive\_iff}$, $\texttt{deltaElem\_pieces}$ | For $0\le\beta\le1/2$, $\min((11\beta-5)/12,(13\beta-6)/8)>0$ exactly when $\beta>6/13$, and it vanishes at $6/13$. The difference of the two branches is $(8-17\beta)/24$, giving the separate branch junction at $8/17$. |
| $\texttt{deltaSix\_parent}$, $\texttt{deltaSix\_positive\_iff}$ | For $4/9<\beta\le1/2$, put $\eta_*=\min(\beta-4/9,1/99)$, $a_*=5/9-\eta_*$, $s=1-\beta$. Prove $0<\eta_*\le1/99,\ s\le a_*,\ 9\eta_*/8>0$. The saving vanishes at $4/9$ and equals $1/88$ for $5/11\le\beta\le1/2$. For $\delta_g=\log_H g$, the substitutions $\lambda_0=\mu_0=a_*-s,\ a=b=s-\delta_g,\ p=1-\delta_g$ are exactly the contractions at the balanced parent. |
| $\texttt{sharp\_budget\_positive}$ | Given a retained saving $s_*>0$, padding allowance $\zeta_*>0$, spectral allowance $\rho_{\rm spec}>0$, and $0<\varepsilon<s_*$, choose $0<\lambda$ with $2\lambda<\zeta_*$, $3\lambda\le\rho_{\rm spec}/2$, and $(8+3C_{\rm pad})\lambda+\varepsilon<s_*$ for the finite padding coefficient $C_{\rm pad}\ge0$. With $\zeta=2\lambda$ and $0<\chi\le\lambda$, this gives $2\lambda+\chi\le\rho_{\rm spec}/2$. For every desired exponent $L_{\rm tail}$ and fixed counting exponent $B_{\rm ct}$, choose an integer $M>2$ with $(M-2)\lambda>B_{\rm ct}+L_{\rm tail}$. This is a separate choice after fixing $\lambda$. For $\beta>1/2$, use $\lambda<2\beta-1$ and the corresponding inequality with $M(2\beta-1-\lambda)$. |
| $\texttt{inverse\_reciprocity}$ | For positive integers $a,b$ with $\gcd(a,b)=1$, take $x,y\in\mathbb Z$ with $b\mid ax-1,\ a\mid by-1$. Use $\texttt{MobiusKloosterman.inverse\_reciprocity}$ to obtain $ab\mid ax+by-1$. Dividing by the nonzero $ab$ and taking the additive phase gives $e_b(\nu Cx)=e_a(-\nu Cy)e(\nu C/(ab))$ for integer $\nu C$. |

The existing theorem $\texttt{SpectralFourNinths.balanced\_subblock\_spectral\_saving}$ compares selected spectral rows on feasible ledgers. The full Paper 6 retained-subblock estimate, including Type I, the diagonal and Ramanujan contributions, is the quantified analytic input in §A.4.

### A.3. Finite line identities, local coefficients, and partition

Import *FareyGoldbach/DirichletRatios.lean* and use real or rational scalars for the zero mode. Use the full divisor square $\mathcal T_H=\{1,\ldots,H\}^2$.

| Proposed declaration | Exact proposition or proof contract |
|---|---|
| $\texttt{line\_product\_le}$, $\texttt{line\_product\_eq}$, $\texttt{cutoff\_preserves\_line}$ | If $A,B,q>0$ and $A+B=2q$, then $q^2-AB=(A-q)^2$ over $\mathbb Z$, hence $AB\le q^2$ with equality exactly at $A=B=q$. For real $X\ge q^2$, the argument $AB/X$ lies in $0<y\le1$, so any cutoff equal to $1$ there retains the quadruple. |
| $\texttt{signed\_primitive\_parity\_kernel}$ | For odd prime $q$ and positive integers $A,B$ with $q\nmid AB$, construct their unit residues, prove $(A: \mathbb Z/q\mathbb Z)=-(B: \mathbb Z/q\mathbb Z)$ iff $q\mid A+B$, and obtain $q-2\ne0$ in the scalar field from $3\le q$. Subtract the $j=1$ equation of $\texttt{FareyGoldbach.DirichletRatios.parity\_orthogonality}$ from the $j=0$ equation and divide by $q-2$. The result is $K_q(A,B)$, including $q=3$ with empty even primitive parity. |
| $\texttt{progression\_iff}$, $\texttt{reflected\_slope\_param}$ | For $d,e>0$ with $g=(d,e)$, the line implies $g\mid H$. If compatible, $m\equiv(H/g)\overline{d/g}\pmod{e/g}$ and $0<dm<H$ give exactly one positive $n$. For fixed $m,n>0$ and a particular integer solution $(d_0,e_0)$, all integer solutions have (4.6) with unique $j\in\mathbb Z$. Include the progression modulo $1$. |
| $\texttt{squarefree\_gcd\_masks}$ | For $d=ga,\ e=gb,\ \gcd(a,b)=1$, $\mu(ga)\mu(gb)=\mu(a)\mu(b)$ if $g$ is squarefree and both $a,b$ are coprime to $g$. The product is zero outside these tests. This follows from the squarefree condition on each argument and multiplicativity on coprime arguments. |
| $\texttt{nonunit\_strip\_reduction}$, $\texttt{nonunit\_character\_projector}$ | Assume $g=(d,e)\mid H$ and set $a=d/g,\ b=e/g,\ C=H/g,\ c=(C,b)$. Since $(a,b)=1$, $am\equiv C\pmod b$ iff $m=ck$ for some integer $k$ with $ak\equiv C/c\pmod{b/c}$. Use $c\mid am$, $(a,c)=1$, and cancellation of the positive $c$. In the reduced congruence $C/c$, $a$, and $k$ are units modulo $b'=b/c$. On units the congruence indicator is $\varphi(b')^{-1}\sum_{\chi\bmod b'}\chi(a)\chi(k)\overline{\chi(C/c)}$, with the unique character for $b'=1$. For $H=2q,\ e<q$ both $g,c$ lie in $\{1,2\}$. The masks at $2$ on $a$ can be incorporated by extending the character to $\operatorname{lcm}(2,b')$. |
| $\texttt{zero\_local\_coefficients}$, $\texttt{zero\_coefficient\_convolution}$ | Define $\alpha_p(0)=1,\alpha_p(1)=-p^{-1},\alpha_p(i)=0$ for $i\ge2$. Define $b_{p,H}(0,0)=1$, $b_{p,H}(i,j)=(p\mathbf1_{p\mid H}-1)p^{-i-j}$ for $i,j\ge1$, and $0$ at the other axis positions. For every $i,j\in\mathbb N$, prove that the finite sum $\sum_{a\le i,b\le j}b_{p,H}(a,b)\alpha_p(i-a)\alpha_p(j-b)$ is the coefficient of $x^iy^j$ in $1-x/p-y/p+\mathbf1_{p\mid H}xy/p$. The mixed term comes from $(p\mathbf1_{p\mid H}-1)x y/p^2$ added to $(1-x/p)(1-y/p)$. Multiplying the local identities over primes dividing $de$ yields the two-divisor convolution in (3.2). Inserting the two logarithms and replacing $d=i m,\ e=j n$ within finite bounds gives $\mathcal C(Y,Z;H)=\sum_{i\le Y,j\le Z}g_H(i,j)L_Y(i)L_Z(j)$, with precisely the cutoff functions of §5.1. |
| $\texttt{line\_divisor\_assembly}$, $\texttt{centered\_partition}$, $\texttt{residual\_difference}$ | Expand the divisor identity for $\Lambda$ on both factors and reindex on $\mathcal T_H$. Its two negatives cancel. The physical fiber is empty at $d=H$ or $e=H$, while the full zero term uses those indices. For any covered subset of $\mathcal T_H$, partition the sum with weight $\mu(d)\mu(e)\log d\log e$ after writing each fiber as its zero term plus $h_{d,e}$. This gives the exact full-zero, covered and residual identity. For two covered subsets, the difference of residuals equals the oppositely ordered difference of covered sums. |

The profile integral $I_f$ can be an explicit parameter of the finite partition. The analytic progression Poisson identity supplies the expansion (5.2), including absolute convergence and its plus phase, and sets $I_f=\int_0^1 f$. The identity $\widehat{f(1-\cdot)}(\xi)=e(-\xi)\widehat f(-\xi)$ transports that expansion to the orientation of Paper 13.

### A.4. Analytic interfaces, uniform assembly, and the two directions

**Retained blocks.** A proposed $\texttt{ReciprocalSubblockSpec}$ supplies Paper 6's *prop:subblock* as a whole, and a second instance supplies Paper 13's §2.1 and §§6.1–6.4 for its new strict branch. A parent $(a_0,b_0)$ is fixed in the relevant strict region, with the additional parent $(1/2,1/2)$ allowed for the Paper 6 instance. For a fixed support inside positive proportional $x,y$ intervals and a compact signed $z$ interval away from zero, there exist $s>0$ and $C_{\rm pad}\ge0$. For every $\varepsilon>0$, fix positive allowances $\zeta_0,\chi_0,\rho_{\rm spec}$ from the source proof for the outer, inner and spectral padding. For $0<\zeta\le\zeta_0,\ 0<\chi\le\chi_0$ and $\zeta+\chi\le\rho_{\rm spec}/2$, all sufficiently large integer targets $N$, and every retained scale tuple with fixed proportionality constants, the instance provides

$$
 |S_{\rm box}|\le C_{\varepsilon,\zeta,\chi}\|\beta_\bullet\|_\infty\,
 AB\,N^{-s+\varepsilon+C_{\rm pad}(\zeta+\chi)}\,\mathcal N_{\rm out}(\Phi).
$$

Here $d_0\mid N,\ P_*=N/d_0,\ \delta_0=\log_N d_0$, $A=N^a,\ B=N^b$, $a=a_0-\lambda_0-\delta_0,\ b=b_0-\mu_0-\delta_0,\ p=1-\delta_0$, with $\lambda_0,\mu_0\ge0$ and fixed-ratio variations in the support. Require $1\ll A,B\ll N$, $1\le J\ll(AB/P_*)N^\zeta$, and a single sign of $h$ in the dyad $|h|\asymp J$. The sum contains the factors $\beta_u\mu(v)e_v(P_*h\bar u)$, the masks $(u,v)=(u,d_0)=(v,d_0)=1$, and arbitrary integer endpoints in $u,v$. In the Paper 6 balanced instance $a_0=b_0=5/9-\eta$ with $0<\eta\le1/99$, the interface permits $s=9\eta/8$. The first two old directed branches are routed to Paper 6. The old $9/8$ branch is contained in the Paper 13 branch.

The norm $\mathcal N_{\rm out}$ controls the Type I supremum and total variation in the completed variable after the compensating reciprocity phase, and the Type II $L^1$ norm of the Fourier transform in the three logarithmic coordinates on each signed support. Integrating by parts with $(1-\Delta)^2$ in three dimensions bounds the latter by the fourth-derivative supremum on a fixed compact support. The half-integer sharp divisor step contributes at most $O(\log(2N))$ in that separation. Such logarithms are accounted for in $N^\varepsilon$. After separation the inner Poisson and spectral estimates use fixed envelopes, uniformly in the separated phases. This dependence is part of the analytic interface and pertains to $\Phi$ as it occurs in the retained sum.

**Tail tolerances.** A separate $\texttt{OuterPoissonTailSpec}$ requires, for each fixed smooth $f$, each fixed admissible $\zeta>0$ and every $T>0$, a bound $C_{f,\zeta,T}N^{-T}$ for the discarded outer tail after summing the physical prefactors and polynomial counts. This input uses sufficiently high derivatives of $f$. For a sharp cofactor transition of relative width $q^{-\lambda}$, use the independent estimate $L\sum_{|\nu|>L^{-1}q^{2\lambda}}|\widehat F_\lambda(\nu L)|\ll_M q^{-(M-2)\lambda}$ for $L\asymp q^{2\beta-1}$ and $\beta\le1/2$. The fourth-derivative supremum of its retained profile costs at most $q^{8\lambda}$ on $|\nu L|\ll q^{2\lambda}$, as in §3. Use $\zeta=2\lambda$ and $0<\chi\le\lambda$ in the retained estimate. Choose $\lambda$ against the retained saving and padding cost first, then $M$ against the required tail precision. For $\beta>1/2$ the $M$-th derivative estimate gives $O_M(q^{M\lambda}L^{1-M})$ on the entire nonzero sum. The tail derivative order is independent of the retained-block norm.

**Coverage and final inputs.** Define $\texttt{CoverageInputs}$ with the following components.

1. For every fixed $f\in C_c^\infty((0,1))$ and fixed $\rho>0$, there exist $C_f>0$, $s_f>0$, and $Q_0$ such that for every odd prime $q\ge Q_0$ every single cell in $\mathcal K_\rho(q)$ has centered signed contribution in (4.1) of absolute value at most $C_f q^{1-s_f}$. Constants may depend on $f,\rho$, and are uniform in the scales and actual integer endpoints of the cell. Obtain this field by covering the compact distance-$\rho$ set with finitely many open strict-parent rectangles, short-product neighborhoods with a fixed gap, and GRH strips with fixed positive clearance from $\ell=1/2$. For spectral cells apply the preceding scale and frequency contracts, including the $P_*/(AB)$ prefactor, the sharp divisor separation, and an independent arbitrarily small tail. For strip cells use the finite nonunit reduction and the Dirichlet GRH character bound of [P5, Lemma 1.1], followed by the Parseval and principal subtraction estimates of §4.2. The minimum of the finitely many savings, decreased to absorb dyadic counts and logarithms, is positive. The dyadic partition has $O(\log^2 q)$ cells, so the total covered contribution divided by $q$ tends to zero.
2. For every fixed $f\in C_c^\infty((0,1))$, the unrestricted zero sum minus $H\mathfrak S(H)I_f$, divided by $q$, tends to zero along the odd primes. In this field use the finite convolution and the full cutoff $Y=Z=H$ from [P13, §6.4]. Its RH bound $O_{f,\varepsilon}(H^{1/2+\varepsilon})$ for the unnormalized error suffices.
3. Put $D(q)=R_\Lambda(2q)-H\mathfrak S(H)$ and $D_\delta(q)=R_\Lambda(H;f_\delta)-H\mathfrak S(H)I_{f_\delta}$. There is a constant $C$ such that for every $0<\delta<1/2$ and every admissible profile $f_\delta$, $\limsup_{q\ {\rm odd\ prime},\ q\to\infty}|D(q)-D_\delta(q)|/q\le C\delta$. This is the uniform Selberg endpoint input of §5.2.

The proposed $\texttt{residual\_iff\_hardyLittlewood}$ takes these interface fields and the finite partition as arguments. For every fixed $\delta,\rho$ the partition gives $(D_\delta(q)-\operatorname{Res}_\rho(q;f_\delta))/q\to0$. Together with the endpoint field this yields (5.11). If the residual condition holds, choose $\delta$ to make the residual limsup and $C\delta$ small before taking $q$ sufficiently large. If $D(q)/q\to0$, bound the residual limsup by $C\delta$ for each fixed $\delta$ and then send $\delta\downarrow0$. One can state the former residual convergence by eventual inequalities on the odd-prime subtype. For each $\varepsilon>0$, all sufficiently small positive $\delta$ admit a threshold $Q(\delta,\rho,\varepsilon)$ past which $|\operatorname{Res}_\rho(q;f_\delta)|/q<\varepsilon$ on the odd primes. The fixed-margin comparison follows from the finite difference identity and the covered estimates for the two margins.

Barnes inversion, the model and prime number theorem inputs of Theorem 1, and the Vinogradov–Korobov, ordinary RH, Baker and fourth-energy estimates of Theorem 2 remain separate analytic fields. The declarations above certify the finite identities and the scale conditions used to apply those results.

## References

- **[P3]** K. Lin, *Elementary $6/13$ and spectral $5/11$ bounds for trilinear Möbius–Kloosterman sums and unconditional sharp-cutoff Goldbach correlations*, in particular the elementary $6/13$ theorem and its balanced exponent calculation. [Repository source](../paper/SpectralFiveElevenths_UnconditionalTruncatedGoldbach.tex)
- **[P5]** K. Lin, *Sharp Möbius boxes and localized rough reflected parity under Dirichlet GRH*, Lemma 1.1 and Theorems 1, 3, and 4, especially (L.2). [Repository source](PAPER5_GRH_MIDSCALE_LOCALIZED_DRAFT.md)
- **[P6]** K. Lin, *The spectral $4/9$ threshold for unconditional sharp-cutoff Goldbach correlations*, Theorem 1, the retained-subblock proposition `prop:subblock`, and §6. [Repository source](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex)
- **[P9]** K. Lin, *The nine-eighths threshold for unconditional sharp-cutoff truncated Goldbach correlations*, Theorems 1–3 and §7. [Repository source](UNCONDITIONAL_NINE_EIGHTHS_DRAFT.md)
- **[P10]** K. Lin, *Hyperbolic truncation and parity-resolved ratios of Dirichlet $L$-functions at prime conductors under GRH*, (15), (29)–(33), and Proposition 3, especially (38)–(51). [Repository source](PAPER10_DIRICHLET_RATIOS_HYPERBOLIC_DRAFT.md)
- **[P13]** K. Lin, *An unconditional cutoff-product supremum of $3422/3037$ for truncated Goldbach correlations*, Theorems 1–3, §§2.1, 6.1, and 6.4. [Repository source](PAPER13_UNCONDITIONAL_3422_3037_DRAFT.md)
- **[P17]** K. Lin, *Fixed-twist Möbius cancellation and bilinear estimates for a balanced exponential kernel*, Theorem 1 and §§5.2–5.3. [Repository source](PAPER17_HOROCYCLE_MOEBIUS_BALANCED_DRAFT.md)
- **[P18]** K. Lin, *An unconditional one-sided Möbius moment at vanishing height*, Theorem 1, (2.1)–(2.2), and §6. [Repository source](PAPER18_UNCONDITIONAL_ONE_SIDED_MOEBIUS_MOMENT_DRAFT.md)
- R. C. Baker, *Kloosterman sums with prime variable*, Acta Arith. **156** (2012), 351–372, Lemmas 7–11. [Publisher's PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/82065)
- T. F. Bloom and J. Maynard, *A new upper bound for sets with no square differences*, Theorem 2. [Preprint](https://arxiv.org/abs/2011.13266)
- H. Gou, V. Y. Wang and M. W. Xu, *Landau's problems through ratios of $L$-functions*, arXiv:2611.18825v1, Hypothesis 1.1, Theorem 1.1, and §3. [Preprint](https://arxiv.org/html/2611.18825v1)
