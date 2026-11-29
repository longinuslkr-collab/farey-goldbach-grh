# Hyperbolic Truncation and Parity-Resolved Ratios of Dirichlet $L$-Functions at Prime Conductors under GRH

## Abstract

Assuming Dirichlet GRH, we prove two-term $2/2$ and $2/1$ ratios formulas on the critical line for each parity of the primitive characters of odd prime conductor $q$. A smooth cutoff on the product of the inverse Dirichlet-series indices gives error $O_{\eta,C,\varepsilon}(q^{-\eta+\varepsilon})$ when the denominator arguments have real part $1/2+\eta$ and all heights are independent and at most $C\log q$. A second cutoff, imposed after convolving numerator and inverse-denominator coefficients, gives $O(q^{-2\eta+\varepsilon})$ on the right line. Reflection and three lines then give $O(q^{-(\eta+\theta)+\varepsilon})$ on the strip with common numerator real part $1/2+\theta$. We also specialize the Gou–Wang–Xu transfer identity at $N=2q$, retaining the integrated scalar ratios remainder. At the proved right-line exponent, the transferred Goldbach discrepancy bound $O_\varepsilon(q^{1+\varepsilon})$ is weaker than the elementary $O(q\log q)$ estimate.

## 1. Setting and analytic estimates

**Assuming Dirichlet GRH.** Throughout, the nontrivial zeros of primitive Dirichlet $L$-functions have real part $1/2$, including the conductor-one function $\zeta$. On 20 November 2026, Levent Alpöge released a Lean 4 formal proof of RH and Dirichlet GRH developed with Claude. Andrew Sutherland's verification record reports that the original source compiled with Lean and Mathlib 4.33.1 and that the canonical challenge passed Lean 4.36.0 Comparator, including the paranoid kernel check. We state our analytic input explicitly to identify the hypothesis used in the proof. [Alpöge's announcement](https://alpo.ge/remark.pdf), [Sutherland's verification record](https://math.mit.edu/~drew/grh/).

Fix an odd prime $q$, $0<\eta<1/16$, $\sigma=1/2+\eta$, and $C>0$. Unless an unrestricted-height estimate is stated, all the arguments $a,b,s,t$ satisfy
$$
H=\max(|\Im a|,|\Im b|,|\Im s|,|\Im t|)\le C\log q.
$$
There is no relation among these four imaginary parts. In particular $(a,b)\mapsto(1-b,1-a)$ reverses both signs and interchanges the heights within the same box.

Let $\mathcal X_j(q)$ be the set of primitive characters of parity $\chi(-1)=(-1)^j$, for $j=0,1$. The group of units is cyclic of order $q-1$. At a generator its characters take the values $e^{2\pi i k/(q-1)}$ for $0\le k<q-1$. As $-1$ is the $(q-1)/2$ power of the generator, the parity is $(-1)^k$. Every character except the principal one is primitive. Thus
$$
N_0=|\mathcal X_0(q)|=(q-3)/2,\qquad
N_1=|\mathcal X_1(q)|=(q-1)/2,\qquad
N_0+N_1=\varphi^*(q)=q-2. \tag{1}
$$
This includes the empty even family at $q=3$. Put $\zeta_q(u)=(1-q^{-u})\zeta(u)$ and define
$$
\begin{aligned}
X_{q,j}(u)&=(q/\pi)^{1/2-u}
             \frac{\Gamma((1-u+j)/2)}{\Gamma((u+j)/2)},\\
Z_q^{2/2}(\alpha,\beta;s,t)&=\zeta_q(\alpha+\beta)
 \prod_{p\ne q}\bigl(1-p^{-s-\beta}-p^{-t-\alpha}+p^{-s-t}\bigr),\\
Z_q^{2/1}(\alpha,\beta;s)&=\frac{\zeta_q(\alpha+\beta)}{\zeta_q(s+\beta)}.
\end{aligned} \tag{2}
$$
The Euler products in (2) are first evaluated in their half-planes of absolute convergence. Section 3 continues the $2/2$ kernel to the edges of the strip. For $2/1$ we use the meromorphic continuation of $\zeta_q(\alpha+\beta)/\zeta_q(s+\beta)$ itself, with the denominator interpreted through its holomorphic reciprocal on the zero-free region. All positive real bases use their real logarithms. Write $R_j^{2/2}(a,b;s,t)$ for $(q-2)^{-1}$ times the sum over $\mathcal X_j(q)$ of $L(a,\chi)L(b,\bar\chi)/(L(s,\chi)L(t,\bar\chi))$. Write $R_j^{2/1}$ for the same average with $L(t,\bar\chi)$ omitted. Define $M_j^{2/r}$, for $r=1,2$, by
$$
M_j^{2/r}=\frac{N_j}{q-2}
\left[Z_q^{2/r}(a,b)+X_{q,j}(a)X_{q,j}(b)Z_q^{2/r}(1-b,1-a)\right], \tag{3}
$$
where the denominator arguments of both kernels are fixed and suppressed in this display. The bracket is read by holomorphic continuation where $a+b=1$.

We use the classical functional equation for primitive Dirichlet $L$-functions and Stirling's formula. For the analytic estimates, let $Q_u=q(2+|\Im u|)$ for primitive characters modulo $q$. For every fixed $\delta>0$ and $\kappa>0$ we have
$$
 |L(u,\chi)|+|L(u,\chi)^{-1}|\ll_{\delta,\kappa}Q_u^\kappa
 \quad(\Re u\ge 1/2+\delta),\qquad
 |L(u,\chi)|\ll_{\kappa} Q_u^\kappa\quad(\Re u\ge 1/2). \tag{4}
$$
For $\zeta$ the first assertion holds with $q=1$ after replacing $\zeta(u)$ by $F(u)=\frac{u-1}{u+1}\zeta(u)$, with the regularized value at $1$. In particular $\zeta_q(u)^{-1}$ is holomorphic and vanishes at $1$ and obeys the same reciprocal bound for $\Re u\ge 1/2+\delta$, uniformly in $q$ there.

Here are details of the uniformity in (4). For a nonprincipal character, summation by parts gives $L(u,\chi)=u\int_1^\infty(\sum_{n\le x}\chi(n))x^{-u-1}\,dx$ for $\Re u>0$. The inner sum is at most $q$ by periodicity and zero mean. For $\zeta$ use $\zeta(u)=u/(u-1)-u\int_1^\infty\{x\}x^{-u-1}\,dx$ in the same half-plane, with $F$ regular at $1$. These formulas give polynomial bounds on closed positive-real-part strips, with the pole removed in the zeta case. By GRH and the classical nonvanishing on $\Re u=1$, $L$ and $F$ admit holomorphic logarithms on $\Re u>1/2$. Normalize them by the Euler logarithm on $\Re u=2$, adding the analytic logarithm of $(u-1)/(u+1)$ for $F$. The logarithms on $\Re u=2$ are uniformly bounded. If $0<\delta<1/2$, apply Borel–Carathéodory in the disk centered at $2+iy$ of radius $3/2-\delta/4$, and estimate on the concentric disk of radius $3/2-\delta/2$. The real part of the logarithm on the outer disk is $O_\delta(\log(q(2+|y|)))$ by the polynomial bound, and the central value is $O(1)$. This gives $|\log L(u,\chi)|\ll_\delta \log(q(2+|\Im u|))$ for $1/2+\delta/2\le\Re u\le 2$, and the corresponding bound for $F$.

For fixed $y$, multiply the logarithm by $e^{(u-iy)^2}$ and apply the bounded three-lines theorem on this strip. The left boundary has supremum $O_\delta(\log(q(2+|y|)))$ because $\log(2+|v|)\le\log(2+|y|)+\log(2+|v-y|)$ and the Gaussian makes the second term bounded. The right boundary has supremum $O(1)$. At $\Im u=y$ and $\Re u\ge 1/2+\delta$ up to $2$, this gives $|\log L(u,\chi)|\ll_\delta(\log Q_u)^{1-\lambda_\delta}$ for some $\lambda_\delta>0$. The same proof gives the bound for $F$. Exponentiation gives both the direct and reciprocal estimates. Beyond $2$ use the Euler products and the rational factor of $F$. Also,
$$
\zeta_q(u)^{-1}=(1-q^{-u})^{-1}\frac{u-1}{u+1}F(u)^{-1}.
$$
The finite Euler factor in this expression is bounded away from zero. For the second estimate in (4), use the functional equation and (5) below on $\Re u=1/2-\delta_1$ to obtain $O(Q_u^{\delta_1+\kappa_1})$, and the first estimate in (4) on $\Re u=1/2+\delta_1$ to obtain $O(Q_u^{\kappa_1})$. Apply three lines with the same Gaussian centered at the target height. This applies since $L$ has polynomial growth across the strip. Taking $\delta_1,\kappa_1<\kappa/4$ gives the stated critical-line estimate and the bound on the whole right half-plane.

For fixed $0<\delta<1/2$, use Cauchy's formula for $\log L$ on disks of radius $\min(\delta/4,1/8)$ about points with $\Re u\ge1/2+\delta$. The logarithm bound proved above holds on the portion with $\Re u\le 2$, and the Euler logarithm is bounded on the rest. The height changes by at most $1/8$, so
$$
 \frac{L'}{L}(u,\chi)\ll_\delta\log(q(2+|\Im u|)).
$$
The same argument gives $F'/F\ll_\delta\log(2+|\Im u|)$. Since $\zeta'/\zeta+1/(u-1)=F'/F+1/(u+1)$, this bounds the regularized conductor-one derivative. On any fixed line separated from $1$ it also bounds $\zeta'/\zeta$ with a constant depending on that separation.

For $\Re u$ in any compact subinterval of $(0,1)$, both gamma arguments in (2) have positive real part in a fixed compact interval. Writing $u=x+iy$, Stirling's two-sided bound for $\Gamma(c+iv)$ on such intervals is comparable to $(1+|v|)^{c-1/2}e^{-\pi|v|/2}$. The two arguments in the quotient have imaginary parts $-y/2$ and $y/2$, so their exponentials cancel. The difference of the polynomial exponents is $1/2-x$. Thus
$$
 |X_{q,j}(u)|\ll q^{1/2-x}(1+|y|)^{1/2-x},
 \qquad X_{q,j}(u)X_{q,j}(1-u)=1. \tag{5}
$$
The constant is uniform over the indicated compact interval and both parities. On $x=1/2$ the numerator and denominator gamma values are conjugate, so the modulus is exactly one.

## 2. Critical-line ratios by a hyperbolic cutoff
**Theorem 1.** If $\Re a=\Re b=1/2$, $\Re s=\Re t=\sigma$ and $H\le C\log q$, then
$$
\begin{aligned}
R_j^{2/2}(a,b;s,t)
&=\frac{N_j}{q-2}\left[Z_q^{2/2}(a,b;s,t)
   +X_{q,j}(a)X_{q,j}(b)Z_q^{2/2}(1-b,1-a;s,t)\right]
   +O_{\eta,C,\varepsilon}(q^{-\eta+\varepsilon}),\\
R_j^{2/1}(a,b;s)
&=\frac{N_j}{q-2}\left[Z_q^{2/1}(a,b;s)
   +X_{q,j}(a)X_{q,j}(b)Z_q^{2/1}(1-b,1-a;s)\right]
   +O_{\eta,C,\varepsilon}(q^{-\eta+\varepsilon}).
\end{aligned} \tag{6}
$$

### 2.1. A common cutoff on the reciprocal factors

Fix a smooth $W$ on $(0,\infty)$ with $0\le W\le1$, $W(y)=1$ for $0<y\le1$, and support contained in $(0,2)$. On $\Re w>0$ its Mellin transform is $\widehat W(w)=\int_0^\infty W(y)y^{w-1}\,dy$. Integration by parts gives
$$
 \widehat W(w)=-\frac{1}{w}\int_1^2 W'(y)y^w\,dy. \tag{7}
$$
The right side continues meromorphically with one simple pole, at $w=0$, of residue $-\int_1^2 W'(y)\,dy=1$. Repeated integration by parts with $y\,d/dy$ on the compactly supported derivative gives rapid decay with $|\Im w|$ in each fixed vertical strip away from that pole. We write $\int_{(r)}$ for an upward-oriented integral on $\Re w=r$.

For $1\le X\le q^K$, with a fixed $K\ge1$, start on $\Re w=2$ and insert the two reciprocal series there. Absolute convergence and (7) permit termwise inversion, which gives
$$
\sum_{d,e\ge1}\frac{\mu(d)\mu(e)\chi(d)\bar\chi(e)}{d^s e^t}
       W(de/X)
  =\frac{1}{2\pi i}\int_{(2)}
       \frac{X^w\widehat W(w)}{L(s+w,\chi)L(t+w,\bar\chi)}\,dw. \tag{8}
$$
First fix $\eta,C,\varepsilon,K,W$. Then fix $\nu,\kappa>0$ once for this cutoff argument, with $\nu<\min(\eta/2,\varepsilon/(40K))$ and $\kappa<\varepsilon/100$. Finally take an integer $J>2+2\kappa$ and use (7) with decay order $J$ on the strip $-\eta+\nu\le\Re w\le2$. Move to $\Re w=-\eta+\nu$. Both reciprocal arguments have real part at least $1/2+\nu$ throughout. They have no poles there, and the only residue is at zero. On the horizontal segments at height $v$ the product of reciprocals is $O_{\nu,\kappa}(q^{2\kappa}(2+H+|v|)^{2\kappa})$ by (4), so the chosen Mellin decay makes the horizontal integrals tend to zero. On the new line the integral is
$$
 \ll_{\eta,\nu,\kappa,W} X^{-\eta+\nu}q^{2\kappa}
  \int_{\mathbb R}(2+2H+|v|)^{2\kappa}
       |\widehat W(-\eta+\nu+iv)|\,dv
 \ll_{\eta,C,\varepsilon,K,W} q^{\varepsilon/4}X^{-\eta}. \tag{9}
$$
Indeed the integral is $O_{\eta,\nu,\kappa,W,J}((2+H)^{2\kappa})$, and $X^\nu\le q^{K\nu}$. The fixed logarithmic power in the height bound is $O_{\kappa,C,\varepsilon}(q^{\varepsilon/8})$. With $W,K$ fixed, (9) yields the required $O_{\eta,C,\varepsilon}(q^\varepsilon X^{-\eta})$. The two numerator values together are $O_{\eta,C,\varepsilon}(q^{\varepsilon/4})$ by (4) with the same $\kappa$. For $2/1$ replace the second reciprocal series by $1$, equivalently use $\delta_{e,1}$ for its coefficients. The corresponding integrand has only the reciprocal of $L(s+w,\chi)$. All Mellin shifts in this subsection are for nonprincipal characters.

### 2.2. Approximate functional equation in each parity

Let $G(w)=e^{w^2}$ and put
$$
\begin{aligned}
H_j(\alpha,\beta;w)
 &= (q/\pi)^w
 \frac{\Gamma((\alpha+w+j)/2)\Gamma((\beta+w+j)/2)}
 {\Gamma((\alpha+j)/2)\Gamma((\beta+j)/2)},\\
V_j(\alpha,\beta;y)
 &=\frac{1}{2\pi i}\int_{(2)}
          G(w)H_j(\alpha,\beta;w)y^{-w}\frac{dw}{w}.
\end{aligned} \tag{10}
$$
The completed function is $\Lambda(u,\chi)=(q/\pi)^{(u+j)/2}\Gamma((u+j)/2)L(u,\chi)$. It is entire for primitive nonprincipal $\chi$ and obeys $\Lambda(u,\chi)=\epsilon_\chi\Lambda(1-u,\bar\chi)$, with $\epsilon_\chi\epsilon_{\bar\chi}=1$ and both root numbers of modulus one. Insert $L(a+w,\chi)L(b+w,\bar\chi)$ in the integral for (10) with $y=1$. Move from $2$ to $-2$ in the completed product. The completed product is entire, so the only pole of the integrand comes from $1/w$, with residue $L(a,\chi)L(b,\bar\chi)$. On each horizontal segment reflect the two completed factors individually whenever their argument has real part below $1/2$. Their absolute imaginary parts remain $|\Im a+\Im w|$ and $|\Im b+\Im w|$. After division by the original unshifted gamma and conductor factors in the normalization of (10), Stirling's formula and the polynomial bound for $L$ on the right bound the normalized product by a polynomial in $q,2+|\Im a|+|\Im b|+|\Im w|$ times the exponential in (12). The latter is at most $e^{\pi|\Im w|/2}$ and the Gaussian makes the horizontal contributions vanish. Apply both functional equations on $-2$ and substitute $w\mapsto-w$. The oriented integral becomes the negative of the integral on $2$ with the two reflected arguments, factor $X_{q,j}(a)X_{q,j}(b)$, and $G(-w)=G(w)$. Expanding both absolutely convergent Dirichlet series on $2$ gives the exact identity
$$
\begin{aligned}
L(a,\chi)L(b,\bar\chi)
 &=\sum_{m,n\ge1}\frac{\chi(m)\bar\chi(n)}{m^a n^b}V_j(a,b;mn)\\
 &\quad+X_{q,j}(a)X_{q,j}(b)
       \sum_{m,n\ge1}\frac{\chi(m)\bar\chi(n)}{m^{1-b}n^{1-a}}
                         V_j(1-b,1-a;mn).
\end{aligned} \tag{11}
$$

For $\Re\alpha=\Re\beta=1/2$, write $A=\Im\alpha$, $B=\Im\beta$ and
$\mathcal Q_{\alpha,\beta}=(q/\pi)\sqrt{(1+|A|)(1+|B|)}$. In the range $-1/4\le r=\Re w\le R$ for fixed $R>0$ all gamma arguments in (10) have positive real part. At $w=r+iv$ the exponential part of the gamma ratio is
$$
 \exp\!\left(\frac{\pi}{4}(|A|-|A+v|+|B|-|B+v|)\right)
 \le e^{\pi|v|/2}, \tag{12}
$$
by the triangle inequality for each term. Also
$(1+|v|)^{-1}\le(1+|A+v|)/(1+|A|)\le1+|v|$, and the same holds for $B$. The change in each gamma power due to the shift in the real part is $r/2$. These facts and Stirling give
$$
 |H_j(\alpha,\beta;r+iv)|
   \ll_R \mathcal Q_{\alpha,\beta}^{\,r}(1+|v|)^{K_R}
           e^{\pi|v|/2}. \tag{13}
$$
Multiplication by $|G(r+iv)|=e^{r^2-v^2}$ absorbs the exponential and any power of $|v|$. For $y\le \mathcal Q_{\alpha,\beta}$ move the contour for $V_j$ to $-1/4$, picking up the residue $1$ and leaving an integral $O((y/\mathcal Q_{\alpha,\beta})^{1/4})$. For $y>\mathcal Q_{\alpha,\beta}$ use a positive line with real part $R$ and (13). Consequently, for each fixed $R>0$,
$$
 |V_j(\alpha,\beta;y)|\ll_R(1+y/\mathcal Q_{\alpha,\beta})^{-R},
 \qquad \mathcal Q_{\alpha,\beta}\ll_C q\log(2q). \tag{14}
$$
Both estimates hold for either pair of numerator arguments in (11), including the reversed and sign-reflected heights.

### 2.3. Parity projection, congruences and the finite subtraction

For units $u,v$ modulo $q$ the parity projector is $(1+(-1)^j\chi(-1))/2$. In the unrestricted character sum $\chi(u)\bar\chi(v)=\chi(uv^{-1})$. Summing over the cyclic exponents in Section 1 gives $q-1$ if $uv^{-1}=1$ and zero otherwise, by the finite geometric series. In the projected term containing $\chi(-1)$ the same sum has argument $-uv^{-1}$. Removing the even principal character and normalizing gives
$$
 \frac{1}{q-2}\sum_{\chi\in\mathcal X_j(q)}\chi(u)\bar\chi(v)
 =\frac{q-1}{2(q-2)}
     \bigl(\mathbf 1_{u\equiv v\bmod q}+(-1)^j\mathbf 1_{u\equiv -v\bmod q}\bigr)
   -\frac{\mathbf 1_{j=0}}{q-2}. \tag{15}
$$
If either index is divisible by $q$, the character product is zero. These coefficients project onto a parity directly. Gou–Wang–Xu v1 use linear inversion on their right-line numerator disks $a=s+u$, $b=t+v$, where $\Re s=\Re t=\sigma$, $|\Im s|,|\Im t|\le 10\log(2q)$ and $|u|,|v|\le r<\min(\eta/4,(1/4-\eta)/4)$. There $0<\Re(a+b-1)<1$ and their formula (3.4) gives $h_0-h_1\ne0$ for $h_j=(X_{q,j}(a)X_{q,j}(b))^{-1}$. On these disks a coefficient of (3.3) is
$(h_0+h_1)/(h_0-h_1)=-\cos(\pi(a-b)/2)/\sin(\pi(a+b-1)/2)$.
At the disk centers $a=s=\sigma+iT$, $b=t=\sigma-iT$ in the stated height range, it is $-\cosh(\pi T)/\sin(\pi\eta)$. Equation (15) involves no division by a difference of archimedean factors, and (12) controls the exponential of the shifted gamma ratios. [Gou–Wang–Xu v1, Section 3.1, (3.3)–(3.4)](https://arxiv.org/html/2611.18825v1#S3.SS1).

Multiply (11) by (8) and apply (15) with $u=dm$, $v=en$ and $(d e m n,q)=1$. We can first restrict $mn\le q^3$, so the principal subtraction is a finite sum of coefficients. To check the discarded tail, for every $\lambda>0$ use $\tau(k)\ll_\lambda k^\lambda$. Indeed, for all but finitely many primes $p$, $h+1\le 2^h\le p^{\lambda h}$ for integer $h\ge0$. At each remaining prime, $\sup_{h\ge0}(h+1)p^{-\lambda h}<\infty$. Multiplying proves the divisor bound. With $1\le X\le q^K$ we have
$$
 \sum_{de<2X}(de)^{-1/2-\eta}
   \ll_\lambda X^{1/2-\eta+\lambda},\qquad
 \sum_{mn>q^3}(mn)^{-1/2}|V_j(\alpha,\beta;mn)|
   \ll_{\lambda,R,C}(q\log(2q))^R(q^3)^{1/2+\lambda-R}. \tag{16}
$$
The first follows by grouping $de=k$ and summing $\tau(k)k^{-1/2-\eta}$, and the second follows likewise from (14). For any fixed power saving in the tail, choose $R$ sufficiently large in (16). This bounds the tail with all the normalized coefficients in (15), and also permits restoring the full $m,n$ range after imposing a diagonal.

For the non-diagonal part, partition the four variables into dyadic intervals $[D,2D)$, $[E,2E)$, $[M,2M)$, $[N,2N)$. In this paragraph $N$ denotes a dyadic length. Put $U=DM$, $V=EN$, so $u\in[U,4U)$ and $v\in[V,4V)$. For $u\equiv v$ and $u\ne v$, $|u-v|\ge q$. For $u\equiv-v$ one has $u+v\ge q$. Either condition forces $\max(U,V)\ge q/8$. On units the negative congruence has no $u=v$ since $q$ is odd. Fix the integer in the shorter interval and count the possible others in one residue class. For the union of these two non-diagonal congruences the number of pairs is
$$
 \ll \min(U,V)\bigl(1+\max(U,V)/q\bigr)\ll UV/q. \tag{17}
$$
For each pair $u,v$ the number of original representations is at most $\tau(u)\tau(v)\ll_\lambda(UV)^\lambda$. Since the supports force $DE<2X$, the absolute contribution of one block is
$$
 \ll_{\lambda,R} q^{-1}(DE)^{1/2-\eta+\lambda}(MN)^{1/2+\lambda}
                 (1+MN/\mathcal Q_{\alpha,\beta})^{-R}. \tag{18}
$$
For the principal subtraction, the factor $(q-2)^{-1}\ll q^{-1}$ and the bound $O(DEMN)$ for the number of original tuples give (18) even without a congruence, with $\lambda=0$. In particular the values $L(\cdot,\chi_0)$ never enter this computation. The lines $\Re a=1/2$ and $\Re s=\sigma$ are a fixed distance from $1$, and there is no principal residue at $a=1$ or $s=1$ and no principal boundary term.

At dyadic product $DE=2^k$ there are at most $k+1$ blocks, and the sum of $(DE)^{1/2-\eta+\lambda}$ up to $2X$ is $O_\lambda(X^{1/2-\eta+\lambda}\log(2X))$. For the analogous $MN$ sum, split $2^k$ at $\mathcal Q_{\alpha,\beta}$. The weights rise geometrically before the split and decay geometrically afterwards if $R>1/2+\lambda$. This sum is
$O_{\lambda,R}(\mathcal Q_{\alpha,\beta}^{1/2+\lambda}\log(2+\mathcal Q_{\alpha,\beta}))$.
Now take $\lambda$ small in terms of $\varepsilon$ and $K$, and use (14). The total off-diagonal and finite principal subtraction for either branch are
$$
 O_{\eta,C,\varepsilon,K,W}\!\left(q^{-1/2+\varepsilon}X^{1/2-\eta}\right). \tag{19}
$$
The reflection multiplier has modulus one. With $e=1$ there is only one possible $E$ and the same estimates hold.

### 2.4. Removing the reciprocal cutoff on the diagonal

Let $(\alpha,\beta)$ denote either branch, with the multiplier omitted temporarily. The equality $dm=en$ has the unique parametrization
$$
 d=gd',\quad e=ge',\quad m=e'\ell,\quad n=d'\ell,\qquad
 g=(d,e),\quad (d',e')=1,\quad \ell\ge1. \tag{20}
$$
Indeed $d'm=e'n$ implies $e'\mid m$ and $d'\mid n$ by coprimality, and the quotients coincide. Since $1-W(y)=0$ for $y\le1$ and is bounded for $y>1$, we have $|1-W(y)|\le y^{\eta-\nu}$. The modulus of the coefficient difference at (20), using $de=g^2d'e'$, is at most
$$
 X^{-(\eta-\nu)}g^{-1-2\nu}(d'e')^{-1-\nu}\ell^{-1}
           |V_j(\alpha,\beta;d'e'\ell^2)|. \tag{21}
$$
Here the original powers are $g^{-1-2\eta}(d'e')^{-1-\eta}\ell^{-1}$, before multiplying by $(g^2d'e'/X)^{\eta-\nu}$. The AFE weight must be retained. Dropping it first leaves a divergent harmonic sum in $\ell$. In fact (14) gives, for $R=2$, an $\ell$-sum $O(\log(2+\mathcal Q_{\alpha,\beta}))$: below $\sqrt{\mathcal Q_{\alpha,\beta}}$ use the harmonic sum, and above it use $\mathcal Q_{\alpha,\beta}^2\sum_{\ell>\sqrt{\mathcal Q_{\alpha,\beta}}}\ell^{-5}=O(1)$. The $g,d',e'$ sums of the powers in (21) converge, bounded by $\zeta(1+2\nu)\zeta(1+\nu)^2$. Thus removing $W$ costs $O_{\eta,C,\varepsilon,K,W}(q^\varepsilon X^{-\eta})$. The unsmoothed diagonal with the AFE weight is $O_{\eta,C}(\log(2q))$ by the same argument with the original powers. For $2/1$, (20) has $g=e'=1$ and the same bounds follow with fewer sums.

### 2.5. Euler factors, contour shift and cancellation

On $\Re w=2$, insert (10) into the unsmoothed diagonal, and interchange via the absolute convergence of the diagonal series there and (13). The $\ell$-sum in (20) is $\zeta_q(\alpha+\beta+2w)$. For a prime $p\ne q$ the nonzero choices of the triple of valuations in $(g,d',e')$, with the two Möbius factors, are
$$
 \begin{array}{c|rrrr}
 (v_p(g),v_p(d'),v_p(e'))&(0,0,0)&(0,1,0)&(0,0,1)&(1,0,0)\\ \hline
 \text{contribution}&1&-p^{-s-\beta-w}&-p^{-t-\alpha-w}&p^{-s-t}.
 \end{array} \tag{22}
$$
Any other choice violates squarefreeness of $d$ or $e$ or coprimality of $d',e'$. Multiplying gives the $2/2$ kernel in (2) shifted to $\alpha+w,\beta+w$. In the $2/1$ case only the first two columns remain, giving the quotient in (2). Thus, writing $I_j(\alpha,\beta)$ for the unsmoothed diagonal of either type, we have
$$
 I_j(\alpha,\beta)=\frac{1}{2\pi i}\int_{(2)}G(w)H_j(\alpha,\beta;w)
                   Z_q^{2/r}(\alpha+w,\beta+w)\frac{dw}{w}. \tag{23}
$$
For $\Re w\ge-\eta+\nu$ up to $2$ the real parts of $s+\beta+w,t+\alpha+w$ are at least $1+\nu$, and $\Re(s+t)=1+2\eta$. The non-zeta factor in either $Z$ is an absolutely and uniformly bounded product there. Apply the continuation formula $\zeta(u)=u/(u-1)-u\int_1^\infty\{x\}x^{-u-1}\,dx$ from Section 1 at $u=\alpha+\beta+2w$. Here $\Re u\ge1-2\eta+2\nu>0$, so the integral is bounded by $1/\Re u$ before its factor $u$. Multiplication by $1-q^{-u}$ gives the required polynomial bound for $\zeta_q(u)$ away from $u=1$. Deform (23) to $\Re w=-\eta+\nu$, inside the range of (13), using Gaussian decay to discard horizontal integrals. The zeta argument on the moved line has real part $1-2\eta+2\nu$, separated from its pole. The moved integrals are $O_{\eta,C,\nu}(q^{-\eta+\nu}(\log(2q))^{K_1})$ for a fixed power $K_1$ by (13). The fixed choice of $\nu$ in Section 2.1 makes this $O_{\eta,C,\varepsilon}(q^{-\eta+\varepsilon})$. Possible residues occur only at $0$ and at the zeta pole.

First suppose $a+b\ne1$. The $w=0$ residues are the direct and reflected kernels of (3), with the multiplier on the reflected branch. Let $w_0=(1-a-b)/2$. The zeta poles in the two integrands are at $w_0$ and $-w_0$, each with zeta residue $(1-q^{-1})/2$ because the argument has derivative $2$. The pairs of shifted arguments agree there:
$$
 (1-b-w_0,\,1-a-w_0)=(a+w_0,\,b+w_0). \tag{24}
$$
The non-zeta factors therefore agree. In (10) the reflected gamma denominators cancel against the numerators of $X_{q,j}(a)X_{q,j}(b)$, and the remaining gamma numerators match by (24). The conductor exponent $1-a-b-w_0$ equals $w_0$. Therefore
$$
 X_{q,j}(a)X_{q,j}(b)H_j(1-b,1-a;-w_0)=H_j(a,b;w_0). \tag{25}
$$
Since $G(-w_0)=G(w_0)$ and $1/(-w_0)=-1/w_0$, the two nonzero zeta-pole residues sum to zero exactly.

For $a+b=1$, write $P_q^{2/r}(\alpha,\beta)$ for the non-zeta part of the respective kernel in (2). This factor is holomorphic in a neighborhood of the critical-line arguments. The singular part of the combined two main terms before parity normalization is
$$
 (1-q^{-1})\,
 \frac{P_q^{2/r}(a,b)-X_{q,j}(a)X_{q,j}(b)P_q^{2/r}(1-b,1-a)}
      {a+b-1}. \tag{26}
$$
The numerator vanishes on $a+b=1$ by (5) and the equality of the two pairs of arguments there. In coordinates $(a,u)$ with $u=a+b-1$, the division is holomorphic: if $f(a,u)$ is that numerator, the quotient equals $\int_0^1\partial_u f(a,\lambda u)\,d\lambda$ locally. The remainders of the Laurent expansions of the two zeta factors are holomorphic. The original and moved integrals in (23) vary continuously through the coalescence by domination on their respective lines. Taking the limit from $a+b\ne1$ thus proves the same formula at $a+b=1$, with the bounds above uniform there.

By (15) the coefficient at the positive equality before adjustment is $(q-1)/(2(q-2))$. By (21)–(25) and the bound for each unsmoothed diagonal, the sum of the two model terms inside the bracket in (3) is $O_{\eta,C,\varepsilon}(q^\varepsilon)$, uniformly even at coalescence. The difference between the two coefficients is $\mathbf 1_{j=0}/(q-2)$, so making the replacement by $N_j/(q-2)$ costs $O(q^{-1+\varepsilon})$ applied to this *combined* bracket. Together (9), (19), (21) and (23) give
$$
 O_{\eta,C,\varepsilon}\!\left(q^\varepsilon
       \bigl(X^{-\eta}+q^{-1/2}X^{1/2-\eta}+q^{-\eta}+q^{-1}\bigr)\right).
$$
Here and below each input estimate may use a smaller fraction of the final $\varepsilon$. Taking $X=q$ proves (6). The modulus bound on the AFE weights and Euler-factor arguments apply to the entire independent height box.

## 3. The right line and the common-real-part strip

**Theorem 2.** Suppose $\Re a,\Re b,\Re s,\Re t\ge1/2+d_0$, where $0<d_0\le\eta$ is fixed. Then throughout the independent logarithmic height box,
$$
 R_j^{2/2}(a,b;s,t)=\frac{N_j}{q-2}Z_q^{2/2}(a,b;s,t)
       +O_{d_0,C,\varepsilon}(q^{-2d_0+\varepsilon}). \tag{27}
$$
In particular, for $\Re s=\Re t=\Re a=\Re b=\sigma$, the error is $O_{\eta,C,\varepsilon}(q^{-2\eta+\varepsilon})$. With $\Re s=\Re t=\sigma$ fixed, set $E_j=R_j^{2/2}-M_j^{2/2}$. When $\Re a=\Re b=1/2+\theta$ and $-\eta\le\theta\le\eta$, the two-term remainder obeys
$$
 E_j(a,b;s,t)\ll_{\eta,C,\varepsilon}q^{-(\eta+\theta)+\varepsilon}. \tag{28}
$$

### 3.1. Truncating the convolved coefficients

For positive integers $m,n$ put
$$
 c_m(a;s)=\sum_{dk=m}\mu(d)d^{-s}k^{-a},
 \qquad c_n(b;t)=\sum_{e\ell=n}\mu(e)e^{-t}\ell^{-b},\qquad
 |c_m(a;s)|\le \tau(m)m^{-1/2-d_0}. \tag{29}
$$
Indeed the modulus of each term is bounded by $(dk)^{-1/2-d_0}$, and there are $\tau(m)$ factorizations. This argument applies to $c_n(b;t)$ as well and uses only real parts.

For an individual primitive character, form the finite sum
$$
\begin{aligned}
 S_\chi(X)&=\sum_{m,n\ge1}\chi(m)\bar\chi(n)c_m(a;s)c_n(b;t)W(mn/X)\\
 &=\frac{1}{2\pi i}\int_{(2)}X^w\widehat W(w)
 \frac{L(a+w,\chi)L(b+w,\bar\chi)}
      {L(s+w,\chi)L(t+w,\bar\chi)}\,dw.
\end{aligned} \tag{30}
$$
Shifting a numerator and its denominator by the same $w$ attaches $m^{-w}$ to its convolved coefficient, which proves (30) by absolute convergence on the initial line. On moving to $\Re w=-d_0+\nu$ for fixed $0<\nu<d_0/2$, every shifted argument has real part at least $1/2+\nu$. By (4) the contour meets only the residue of $\widehat W$ at zero. For every height vector, rapid Mellin decay and (4) bound the new contour by
$$
 \ll_{d_0,\nu,\varepsilon'} X^{-d_0+\nu}q^{4\varepsilon'}
    (2+H)^{4\varepsilon'} \tag{31}
$$
with fixed $W$. The bound follows by using $2+H+|v|\le(2+H)(1+|v|)$ in the integral. The same estimates on intermediate lines justify discarding the horizontal integrals. With $X=q^2$, take $\nu<\min(d_0/2,\varepsilon/40)$ and $\varepsilon'<\varepsilon/100$. This gives error $O_{d_0,\varepsilon}(q^{-2d_0+\varepsilon/2}(2+H)^{4\varepsilon'})$ before the arithmetic estimates. On $d_0\in[\eta/2,\eta]$ the choice of $\nu$ and the constants can be taken uniform.

Apply (15) to $m,n$ in (30). On dyadic $m\asymp M$, $n\asymp N$ with $MN<2X$, a genuine off-diagonal congruence modulo $q$ implies $\max(M,N)\ge q/4$. The reasoning of (17) gives $O(MN/q)$ pairs in that block. Using $\tau(k)\ll_\lambda k^\lambda$ in (29), the block weighs
$$
 \ll_\lambda q^{-1}(MN)^{1/2-d_0+\lambda}. \tag{32}
$$
The finite principal subtraction has at most $O(MN)$ pairs in the block and again satisfies (32) after normalization. The sum of (32) over dyadic products at most $2X$ is
$O_\lambda(q^{-1}X^{1/2-d_0+\lambda}\log(2X))$. For $X=q^2$ this is $O(q^{-2d_0+\varepsilon/2})$ with $\lambda$ small. The error for removing $W(m^2/X)$ from the diagonal is bounded by
$$
 \sum_{m>\sqrt X}\tau(m)^2m^{-1-2d_0}
   \ll_{d_0,\lambda} X^{-d_0+\lambda}\qquad(0<\lambda<d_0). \tag{33}
$$
This follows from the integral bound for the tail of $\sum_m m^{-1-2d_0+2\lambda}$. The diagonal has magnitude $O_{d_0}(1)$ by the same bound on the full series. Its coefficient can therefore be changed from $(q-1)/(2(q-2))$ to $N_j/(q-2)$ with error $O_{d_0}(q^{-1})$. Expanding the full diagonal $\sum_{(m,q)=1}c_m(a;s)c_m(b;t)$ gives (20) with $\alpha=a,\beta=b$ and no $w$ shift. Its Euler factors are (22) at $w=0$, times the $\ell$-series, proving (27). This proof also gives (27) for unrestricted heights with an additional factor $(2+H)^B$, for some fixed $B$, using (31).

### 3.2. Continuing the kernels and absorbing the exchanged right-line term

For $p\ne q$ put $x_p=p^{-s-\beta}$, $y_p=p^{-t-\alpha}$ and $z_p=p^{-s-t}$. Direct multiplication gives
$$
 A_p=\frac{(1-x_p-y_p+z_p)(1-z_p)}{(1-x_p)(1-y_p)}
     =1-\frac{(z_p-x_p)(z_p-y_p)}{(1-x_p)(1-y_p)}.
$$
In the domain of absolute convergence we may thus write
$$
 Z_q^{2/2}(\alpha,\beta;s,t)=
 \frac{\zeta_q(\alpha+\beta)\zeta_q(s+t)}
      {\zeta_q(s+\beta)\zeta_q(t+\alpha)}
      \mathcal A_q(\alpha,\beta;s,t),
 \qquad \mathcal A_q=\prod_{p\ne q}A_p. \tag{34}
$$
For $\Re s=\Re t=\sigma$ and $|\Re\alpha-1/2|,|\Re\beta-1/2|\le\eta$, each of $x_p,y_p,z_p$ has modulus at most $p^{-1}$. The denominators in $A_p$ are bounded away from zero and $A_p=1+O(p^{-2})$. Fix $h=\eta/2$ and enlarge the numerator strip to $|\Re\alpha-1/2|,|\Re\beta-1/2|<\eta+h$. The enlarged domain is invariant under $(\alpha,\beta)\mapsto(1-\beta,1-\alpha)$. There the bounds become $p^{-1+h}$ and $O(p^{-2+2h})$, so the product converges absolutely and locally uniformly and is bounded uniformly in the heights and $q$. It can take the value zero at a local factor. Under GRH the two reciprocal zeta factors in (34) are holomorphic there, since the real parts of their arguments exceed $1-h>1/2$. Formula (34) continues the kernel, with only the possible pole at $\alpha+\beta=1$. The proof of (26) applies on the enlarged strip and gives joint holomorphy of $M_j^{2/2}$ and $E_j$ in $a,b$. Away from $a+b=1$, equations (4), (5) and (34) give polynomial growth in the heights and $q$ on closed substrips. Near $a+b=1$ use the division formula after (26) and Cauchy's derivative estimate in a slightly larger region. Equivalently, on any common-real-part slice the apparently exceptional point is isolated and one may bound across a small circle about it by the maximum modulus principle.

At the right endpoint, take $(\alpha,\beta)=(1-b,1-a)$ with $\Re a=\Re b=\sigma$. Then $\Re(\alpha+\beta)=1-2\eta$, $\Re(s+t)=1+2\eta$ and $\Re(s+\beta)=\Re(t+\alpha)=1$. The first factor of the zeta numerator is a fixed distance from the pole and has polynomial vertical growth, and the second is absolutely convergent. A reciprocal factor with argument equal to $1$ simply vanishes, as shown after (4). The two reciprocal factors are polynomially bounded at unrestricted heights by (4) and are $O_{\eta,C,\varepsilon}(q^\varepsilon)$ on the logarithmic height box, with any desired smaller exponent per factor. The $X$ multiplier is $O_\eta(q^{-2\eta})$ by (5). It follows that
$$
 X_{q,j}(a)X_{q,j}(b)Z_q^{2/2}(1-b,1-a;s,t)
   \ll_{\eta,\varepsilon} q^{-2\eta+\varepsilon}(2+H)^B, \tag{35}
$$
and on the logarithmic height box the polynomial factor can be absorbed by starting with a smaller $\varepsilon$. This establishes the right-end bound for the combined remainder.

At $a=s,b=t$ as complex identities, the ratio for each character is one, hence its normalized parity average is $N_j/(q-2)$. The direct Euler factor in (2) reduces to $1-p^{-s-t}$ and cancels $\zeta_q(s+t)$, so the direct kernel is one. Both reciprocal factors in the exchanged kernel have argument $1$. The numerator factors remain regular, since $2-\Re(s+t)=1-2\eta$ and $\Re(s+t)=1+2\eta$. Consequently the exchanged kernel vanishes exactly and $E_j(s,t;s,t)=0$.

### 3.3. Reflection and three lines

The exact functional equation of each numerator pair in (11), without cutoffs, gives
$$
 R_j^{2/2}(a,b;s,t)
  =X_{q,j}(a)X_{q,j}(b)R_j^{2/2}(1-b,1-a;s,t).
$$
Interchanging the two branches of (3) and using (5) gives the same equation for $M_j^{2/2}$, including the pole set by continuation. Subtracting yields
$$
 E_j(a,b;s,t)=X_{q,j}(a)X_{q,j}(b)E_j(1-b,1-a;s,t). \tag{36}
$$
Fix target heights $A,B,\Im s,\Im t$ independently in the original box and write
$a=1/2+z+iA$, $b=1/2+z+iB$, and $\mathcal E(z)=E_j(a,b;s,t)$. If $z=u+iy$, the height parameter is at most $C\log q+|y|$. On $u=\eta$, (27) and (35) give an unrestricted-height error $O(q^{-2\eta+\varepsilon'}(2+C\log q+|y|)^B)$. On $u=-\eta$, (36) evaluates the error on the right line at swapped reflected heights $-B-y,-A-y$, with the denominator heights untouched. By (5), the extra factor is bounded by $O_\eta(q^{2\eta}(2+C\log q+|y|)^{2\eta})$. Thus the corresponding left error is $O(q^{\varepsilon'}(2+C\log q+|y|)^{B+2\eta})$.

The function $e^{z^2}\mathcal E(z)$ is holomorphic on the strip and bounded there by the polynomial vertical bound established after (34) and the multiplier $e^{u^2-y^2}$. Its boundary suprema are $O_{\eta,C,\varepsilon}(q^{\varepsilon})$ on the left and $O_{\eta,C,\varepsilon}(q^{-2\eta+\varepsilon})$ on the right, taking $\varepsilon'<\varepsilon$ and absorbing logarithms. At $z=\theta$ the interpolation weight on the right line is $\lambda=(\theta+\eta)/(2\eta)$. Three lines gives
$$
 |e^{\theta^2}\mathcal E(\theta)|
 \ll (q^\varepsilon)^{1-\lambda}(q^{-2\eta+\varepsilon})^\lambda
 =q^{-(\eta+\theta)+\varepsilon}. \tag{37}
$$
This proves (28), and at $\theta=0$ it independently gives the $2/2$ critical-line error. For fixed $0<\theta<\eta$, the exchanged contribution has natural absolute scale $q^{-2\theta}$ from (5) and (34), with the bound $O_{\eta,\theta,C,\varepsilon}(q^{-2\theta+\varepsilon})$ on the logarithmic height box. Taking $\varepsilon<\eta-\theta$ makes (28) uniformly $o(q^{-2\theta})$ on that box. Where the exchanged contribution has size comparable to $q^{-2\theta}$, this distinguishes it from the error. For instance, at the fixed real shifts $a=b=1/2+\theta$ and $s=t=\sigma$, each original local factor is positive since $2p^{-1-\eta+\theta}<1$, the product has a positive limit, and $\zeta(1-2\theta)\ne0$ by RH. The gamma factor thus gives a nonzero limiting coefficient at that scale. A vanishing local factor at a complex interior shift precludes uniform relative separation on the whole box.

## 4. The scalar Goldbach transfer at $N=2q$

For a positive integer $h$ define the singular series
$$
 \mathfrak S(h)=\prod_p \sigma_p(h),\qquad
 \sigma_p(h)=
 \begin{cases}
 p/(p-1),&p\mid h,\\
 p(p-2)/(p-1)^2,&p\nmid h .
 \end{cases} \tag{38}
$$
The factor at $2$ is zero for odd $h$, and for even $h$ the product is positive and converges. Let $w_*(x)=e^{20(1-x)}(\sin(\pi(x-1))/(\pi(x-1)))^2$, with $w_*(1)=1$. Define $\mathcal W(s,t)$ as the double Mellin transform of $w_*(u+v)$ and $\widetilde w_*(z)$ as the Mellin transform of $w_*$ on the positive axis. A change to $x=u+v$ and $y=u/(u+v)$, with Jacobian $x$, gives
$$
 \mathcal W(s,t)=\frac{\Gamma(s)\Gamma(t)}{\Gamma(s+t)}\,\widetilde w_*(s+t).
 \tag{39}
$$
The $x$ integral has power $x^{s+t-1}$, and the $y$ integral is the beta integral. These formulas are absolutely convergent for $\Re s,\Re t>0$. The function $w_*$ is entire, vanishes to order two at zero, and decays exponentially as $|x|\to\infty$ in $|\arg x|\le1$, since $20\cos 1>2\pi\sin 1$. Rotating the Mellin contour to $\arg x=\operatorname{sgn}(\Im z)$ therefore gives
$|\widetilde w_*(z)|\ll e^{-|\Im z|}$ on closed vertical strips in $\Re z>-2$. To see the exponential, along $x=r e^{i\vartheta}$ the factor from $x^z$ has modulus $r^{\Re z}e^{-\vartheta\Im z}$, and the small and large circular arcs vanish by the two bounds on $w_*$. If $x=\Im s$, $y=\Im t$, Stirling gives the additional exponential $e^{-(\pi/2)(|x|+|y|-|x+y|)}$ in (39). The product is bounded by $e^{-|x|-|y|}$ since $\pi/2>1$. Thus $\mathcal W$ has exponential decay up to a fixed polynomial on all the closed positive-real-part strips used below. This is the detector of Gou–Wang–Xu v1, Section 3.5. [Gou–Wang–Xu v1, expressions (3.19)–(3.22)](https://arxiv.org/html/2611.18825v1#S3.SS5).

**Proposition 3.** For $N=2q$, put
$$
 \mathscr E_\eta(q)=\frac{1}{(2\pi i)^2}\int_{(\sigma)}\int_{(\sigma)}
  \mathcal W(s,t)N^{s+t-2\sigma}
  \left.\partial_a\partial_b(E_0-E_1)(a,b;s,t)\right|_{a=s,\ b=t}\,dt\,ds .
  \tag{40}
$$
Here $\partial_a,\partial_b$ are complex derivatives with the denominator arguments held fixed. Then
$$
 \sum_{m+n=2q}\Lambda(m)\Lambda(n)-2q\mathfrak S(2q)
  =\frac{q-2}{q-1}(2q)^{2\sigma}\mathscr E_\eta(q)
       +O_{\eta,\varepsilon}(q^{1/2+\eta+\varepsilon}). \tag{41}
$$
This is the $N=2q$ specialization of the Gou–Wang–Xu v1 transfer calculation with the integrated scalar ratios remainder retained. Their (1.9) and (2.11)–(2.12) give the conductor projection, (3.12)–(3.13) the weighted transfer and inner integral, and (3.19)–(3.22) the exact detector. Theorem 2 gives $\mathscr E_\eta(q)\ll_{\eta,\varepsilon}q^{-2\eta+\varepsilon}$. Substitution gives a discrepancy bound weaker than the elementary bound in Section 4.4. [Gou–Wang–Xu v1](https://arxiv.org/html/2611.18825v1).

### 4.1. From the detector to signed logarithmic derivatives

Because $w_*(k)=\mathbf 1_{k=1}$ for positive integers $k$, summing $w_*((m+n)/N)$ over $N\mid m+n$ selects the exact sum. If $p\mid(m,N)$ in a pair with $\Lambda(m)\Lambda(n)\ne0$, then $p\mid n$ by the congruence and both arguments are powers of $p\mid N$. With $m+n=2q$ the $q$-power pair is $(q,q)$, and unequal powers of $2$ must have smaller exponent $1$ by the $2$-adic valuation of $2q$. Equal powers of $2$ cannot sum to $2q$ for odd prime $q$. There are at most two ordered pairs of powers of $2$. Their total, with $(q,q)$, is $O(\log^2(2q))$.

Write $D_\chi(u)=-L'(u,\chi)/L(u,\chi)$ for a character of any of the conductors used here. On the units modulo $N$, the congruence indicator is $\varphi(N)^{-1}\sum_{\chi\bmod N}\chi(-1)\chi(m)\bar\chi(n)$. Double Mellin inversion, expanding $D_\chi$ into its von Mangoldt series on $c=5/4$, now gives
$$
 \sum_{m+n=N}\Lambda(m)\Lambda(n)
 =
 \frac{1}{\varphi(N)}\sum_{\chi\bmod N}\chi(-1)
 \frac{1}{(2\pi i)^2}\int_{(c)}\int_{(c)}
      \mathcal W(s,t)N^{s+t}D_\chi(s)D_{\bar\chi}(t)\,dt\,ds
 +O(\log^2(2q)). \tag{42}
$$
Absolute convergence follows from (39) and the series on $c>1$. The reduction of units modulo $2q$ to units modulo $q$ is an isomorphism, so the inducing primitive conductors are $1$ and $q$, with multiplicities $1$ and $q-2$ respectively. In particular $\varphi(N)=q-1$. If $\psi$ has conductor $r\in\{1,q\}$ and induces $\chi$ modulo $N$, the identity of Euler products gives
$$
 D_\chi(u)=D_\psi(u)-
 \sum_{\substack{p\mid N\\p\nmid r}}\frac{\psi(p)\log p}{p^u-\psi(p)}.
 \tag{43}
$$
The signs follow by differentiating $L(u,\chi)=L(u,\psi)\prod_{p\mid N,\,p\nmid r}(1-\psi(p)p^{-u})$.

Expand (43) in (42). For a term containing a difference factor, move each variable carrying that factor to $\Re u=\delta>0$ with $\delta<\min(\sigma,\varepsilon/4)$. The denominator has modulus at least $p^\delta-1$ there, and the difference is $O_\delta(\log N)$, with no poles crossed. Move a variable carrying a primitive logarithmic derivative to $\sigma$. The only possible residue is the conductor-one pole at $1$ of $-\zeta'/\zeta$, of residue $+1$. On $\Re u=\sigma$ the Section 1 Cauchy bound gives $D_\psi(u)\ll_\eta\log(N(2+|\Im u|))$ for $r\in\{1,q\}$, using the fixed separation $1-\sigma$ for $r=1$. The logarithmic weights from one difference factor and one derivative have integral $O_{\eta,\delta}(\log^2(2N))$ against (39), because the powers of the heights times the exponential decay there are integrable. As $\log^2(2N)\ll_\varepsilon N^{\varepsilon/4}$, that moved integral is $O_{\eta,\delta,\varepsilon}(N^{\sigma+\delta+\varepsilon/4})$ after normalized character summation. With two difference factors the bound is $O_\delta(N^{2\delta}\log^2 N)$. Only one character contributes to the mixed residue, which is $O_\delta(N^{1+\delta}\log N/\varphi(N))$. All three bounds are $O_{\eta,\varepsilon}(N^{\sigma+\varepsilon})$. On the horizontal parts of the shifts the same logarithmic bounds hold for the regularized derivative, and the explicit conductor-one pole term is bounded at large height. Together with (39) these bounds justify the contour shifts.

In the pure conductor-one term, shift both variables to $\sigma$. Crossing poles of residue $+1$ gives the double residue $N^2\mathcal W(1,1)/\varphi(N)$. Each single residue has power $N^{1+\sigma}/\varphi(N)$ and the moved double integral has power $N^{2\sigma}/\varphi(N)$ times at most powers of logarithms. Both are $O_{\eta,\varepsilon}(N^{\sigma+\varepsilon})$. For the pure conductor-$q$ terms there are no poles in the move to $\sigma$. The mixed numerator derivative of a ratio at $a=s,b=t$ is $D_\psi(s)D_{\bar\psi}(t)$, since the two minus signs multiply. With the sign $\psi(-1)$ and the normalization by $q-2$ this gives
$$
\begin{aligned}
 \sum_{m+n=N}\Lambda(m)\Lambda(n)
  &=\frac{N^2}{\varphi(N)}\mathcal W(1,1)
   +\frac{q-2}{\varphi(N)}N^{2\sigma}\mathscr E_\eta(q)\\
  &\quad+\frac{q-2}{\varphi(N)}\frac{1}{(2\pi i)^2}
    \int_{(\sigma)}\int_{(\sigma)}\mathcal W(s,t)N^{s+t}
        \left.\partial_a\partial_b(M_0^{2/2}-M_1^{2/2})\right|_{a=s,\ b=t}\,dt\,ds\\
  &\quad+O_{\eta,\varepsilon}(N^{\sigma+\varepsilon}).
\end{aligned} \tag{44}
$$
The principal residues here belong to the detector calculation for logarithmic derivatives. The finite orthogonality subtraction in Theorem 1 uses (15) and (18).

### 4.2. Differentiating the two model terms

Put $z=s+t-1$, so $\Re z=2\eta$. On small independent disks about $s,t$ the direct kernel is the absolutely convergent diagonal from (29). Its mixed derivative there follows term by term by Cauchy's formula, since the series converges uniformly on a slightly larger closed polydisk in the same half-plane. Indeed
$\left.\partial_a c_m(a;s)\right|_{a=s}=-m^{-s}\sum_{d\mid m}\mu(d)\log(m/d)=-m^{-s}\Lambda(m)$, by the convolution identity $\log=\mathbf 1*\Lambda$. Hence the direct mixed derivative is
$$
 P_q(z)=\sum_{(m,q)=1}\Lambda(m)^2m^{-1-z}\ll_\eta1. \tag{45}
$$
For the exchanged term write $a=s+u$, $b=t+v$. The two reciprocal zeta factors in (34) become $\zeta_q(1-u)^{-1}$ and $\zeta_q(1-v)^{-1}$. They are respectively $-u/(1-q^{-1})+O_q(u^2)$ and $-v/(1-q^{-1})+O_q(v^2)$ by the pole of $\zeta_q$. The mixed derivative therefore differentiates just these two factors, since any other placement of a derivative leaves one zero factor. At $u=v=0$, the two variables $x_p,y_p$ in (34) equal $1/p$ and $z_p=p^{-1-z}$. After multiplying by $\zeta_q(1+z)$, the factor $1-z_p$ in $A_p$ cancels the local zeta factor. Thus writing
$$
\begin{aligned}
 F_p(z)&=\frac{1-2/p+p^{-1-z}}{(1-1/p)^2},\\
 D_r(z)&=\left(\frac{r}{\varphi(r)}\right)^2\zeta(z)
      \prod_{p\nmid r}F_p(z)\prod_{p\mid r}(1-p^{z-1})
      \qquad(r=1,q),\\
 \Xi(z)&=2(2\pi)^{-z}\Gamma(z)\cos(\pi z/2),\qquad C_q(z)=\Xi(z)D_q(z),
\end{aligned} \tag{46}
$$
the exchanged kernel's mixed derivative is
$(1-q^{-1})^{-2}\zeta_q(1-z)\prod_{p\ne q}F_p(z)=C_q(z)$ by the zeta functional equation. Each product in (46) is normally convergent for $\Re z>0$ since $F_p(z)-1=O(p^{-2}+p^{-1-\Re z})$. The polynomial bound for $C_q$ on the line $2\eta$ follows from this expression and the elementary bound for $\zeta(1-z)$ away from its pole.

Let $Y_j=X_{q,j}(s)X_{q,j}(t)$ and $\Delta=N_0-N_1=-1$. The factor $(q-2)$ times the model derivative in (44) is
$$
 \Delta P_q(z)+
 \left(\frac{\Delta}{2}(Y_0+Y_1)+\frac{q-2}{2}(Y_0-Y_1)\right)C_q(z). \tag{47}
$$
By (5), (39), (45) and (46), the terms proportional to $\Delta$ contribute $O_\eta(N^{2\sigma}/\varphi(N))=O_\eta(N^{2\eta})$ in (44). For the difference of $Y_j$, the duplication and reflection formulas for $\Gamma$ give
$X_{q,j}(s)=2q^{1/2-s}(2\pi)^{s-1}\Gamma(1-s)\sin(\pi(s+j)/2)$.
The difference of the products of the two sine factors is
$\sin(\pi s/2)\sin(\pi t/2)-\cos(\pi s/2)\cos(\pi t/2)=-\cos(\pi(s+t)/2)=\sin(\pi z/2)$. Therefore, by $2\sin(\pi z/2)\cos(\pi z/2)=\sin(\pi z)$ and $\Gamma(z)\sin(\pi z)=\pi/\Gamma(1-z)$,
$$
 \frac{Y_0-Y_1}{2}\Xi(z)=q^{-z}\frac{\Gamma(1-s)\Gamma(1-t)}{\Gamma(1-z)}. \tag{48}
$$

### 4.3. Evaluating the singular-series integral

Let $F_*(x)=xw_*(x)$, so $\widetilde F_*(z)=\widetilde w_*(1+z)$. In (44) with (48), substitute $t=1+z-s$, and use absolute integrability to integrate in $s$ first. From (39),
$$
 \frac{1}{2\pi i}\int_{(\sigma)}
    \mathcal W(s,1+z-s)\frac{\Gamma(1-s)\Gamma(s-z)}{\Gamma(1-z)}\,ds
       =\widetilde F_*(z),\qquad \Re z=2\eta. \tag{49}
$$
Indeed the numerator gamma factors inside the integral after substitution are
$\Gamma(s)\Gamma(s-z)\Gamma(1-s)\Gamma(1+z-s)$. Barnes's first lemma, with parameters $0,-z,1,1+z$, integrates their product to $\Gamma(1+z)\Gamma(1-z)$ after division by $2\pi i$. The line separates the poles since $0<2\eta<\sigma<1$, confirming (49) after division by the two gamma factors in the denominators. The integrals are absolute on these lines by (39), Stirling's formula, and the polynomial bound for $D_q(z)$. In the remaining integral the power of $N$ is $N^{1+z}$, so the surviving model and the principal double residue contribute
$$
 \frac{N^2}{\varphi(N)}\mathcal W(1,1)
 +\frac{N(q-2)}{\varphi(N)}
   \frac{1}{2\pi i}\int_{(2\eta)}(N/q)^zD_q(z)\widetilde F_*(z)\,dz.
 \tag{50}
$$

For $\Re z>1$, put $\mathfrak S_q(h)=\prod_{p\ne q}\sigma_p(h)$. Local summation gives
$(1-p^{-z})\sum_{k\ge0}\sigma_p(p^k)p^{-kz}
=\sigma_p(1)(1-p^{-z})+\sigma_p(p)p^{-z}=F_p(z)$.
This proves that $D_1(z)=\sum_{h\ge1}\mathfrak S(h)h^{-z}$ and $\zeta(z)\prod_{p\ne q}F_p(z)=\sum_{h\ge1}\mathfrak S_q(h)h^{-z}$. In the latter identity the local factor at $q$ is the ordinary geometric series. Since $\mathfrak S_q(qh)=\mathfrak S_q(h)$, the coefficient of $h^{-z}$ in $q^{-z}D_q(z)$ is
$(q/(q-1))^2(\mathbf 1_{q\mid h}-1/q)\mathfrak S_q(h)$. For $q\mid h$ it equals $\mathfrak S(h)$, and for $q\nmid h$ it equals $-\mathfrak S(h)/(q-2)$ by (38). For odd $h$ both are zero from the factor at $2$. It follows that
$$
 D_1(z)+(q-2)q^{-z}D_q(z)
     =(q-1)\sum_{2q\mid h}\mathfrak S(h)h^{-z}. \tag{51}
$$
Equation (51) specializes Gou–Wang–Xu v1, (1.9) and Proposition 2.1, (2.11)–(2.12), to the two primitive conductors at $N=2q$. The split of (50) follows their (3.12)–(3.13), with $F_*$ from the detector (3.19)–(3.22). [Conductor projection](https://arxiv.org/html/2611.18825v1#S2.SS2), [Weighted transfer](https://arxiv.org/html/2611.18825v1#S3.SS3), [Exact detector](https://arxiv.org/html/2611.18825v1#S3.SS5).

The possible pole of $D_q(z)$ at $1$ is canceled by $1-q^{z-1}$, so move the integral in (50) to $\Re z=3/2$. The products in (46) and $\zeta$ have at most polynomial vertical growth on the strip of the move, and $\widetilde F_*$ has exponential decay. Use (51) on $3/2$ and write the result as the full series minus $D_1$. Mellin inversion of the full series gives $N\sum_{k\ge1}\mathfrak S(kN)F_*(k)=N\mathfrak S(N)$, since $F_*(k)=\mathbf 1_{k=1}$. The negative $D_1$ integral has prefactor $-N/\varphi(N)$ and integrand $N^zD_1(z)\widetilde F_*(z)$. Move it to $\Re z=1/4$. Since $F_p(1)=1$ for every prime, $\operatorname{Res}_{z=1}D_1(z)=1$ and the integrand has residue $N\widetilde F_*(1)$. The contribution after multiplication by the exterior prefactor is $-N^2\widetilde F_*(1)/\varphi(N)$. By (39), $\widetilde F_*(1)=\widetilde w_*(2)=\mathcal W(1,1)$, so this cancels the first term of (50) exactly. The moved integral is $O(N^{1/4}N/\varphi(N))=O(N^{1/4})$, since the remaining vertical bound is integrable against $\widetilde F_*$. Inserting this into (44) gives (41) with its stated normalization.

### 4.4. The threshold

To bound (40), fix $\varepsilon>0$ and $0<r<\min(\eta/4,\varepsilon/16)$. On the independent closed disks $|a-s|,|b-t|\le r$ one has $|\Re a-1/2|,|\Re b-1/2|\le\eta+r<\eta+h$ with $h=\eta/2$ from Section 3.2. The reflected arguments $1-b,1-a$ satisfy the same inequalities. Thus both disks and their reflected image lie in the continuation domain of (34). On these disks apply the unrestricted-height version of (27) with $d_0=\eta-r$. Its error is $O(q^{-2\eta+2r+\varepsilon/4}(2+H)^B)$. In (34) the two reflected reciprocal arguments have real parts at least $1-r>1/2$, and the reflected numerator zeta argument has real part at most $1-2\eta+2r$, a fixed distance from its pole. Formula (5) bounds the exchanged term by $O(q^{-2\eta+2r}(2+H)^B)$ on these disks, enlarging $B$ as needed. Cauchy's formula on the two disks costs $r^{-2}$, a fixed constant, and yields the same exponent for the mixed derivative of $E_j$. The exponential decay in (39) absorbs the height polynomial in (40), since $|N^{s+t-2\sigma}|=1$. Hence
$$
 \mathscr E_\eta(q)\ll_{\eta,\varepsilon}q^{-2\eta+\varepsilon}. \tag{52}
$$
The factor $N^{2\sigma}$ in (41) has exponent $1+2\eta$ in $q$. Substituting (52) gives a discrepancy bound $O_\varepsilon(q^{1+\varepsilon})$. For each fixed $\varepsilon>0$ this is weaker than the elementary $O(q\log q)$ bound. Indeed $0\le\Lambda(N-m)\le\log N$ and Chebyshev's estimate $\sum_{m\le N}\Lambda(m)\ll N$ bound the weighted count by $O(N\log N)$. Equation (38) also gives $\mathfrak S(2q)\le2q/(q-1)$ since all factors at primes not dividing $2q$ are at most one. The conclusion here is the ratios estimate and the transfer identity retaining the scalar remainder. If for some $\omega_+>2\eta$ one had $\mathscr E_\eta(q)\ll q^{-\omega_++\varepsilon}$ for every $\varepsilon>0$, the discrepancy would be
$$
 O_{\eta,\varepsilon}\bigl(q^{1-\delta+\varepsilon}\bigr),
 \qquad \delta=\min(\omega_+-2\eta,\ 1/2-\eta)>0. \tag{53}
$$
Conversely a power saving $q^{1-\delta+\varepsilon}$ for the discrepancy would, by solving (41) for the scalar and using $(q-2)/(q-1)\asymp1$, give a scalar exponent at least $2\eta+\min(\delta,1/2-\eta)$. These implications give the threshold for a weighted pointwise Hardy–Littlewood asymptotic along $N=2q$. A strict improvement beyond $2\eta$ for the scalar is not obtained here.

## 5. Comparison with previous work

| Work | Family and scope of its result | Relation to the present estimates |
| --- | --- | --- |
| Wang–Xu, 2024 preprint, published 2025 | Conjecture 2.1 proposes a shifted $2/2$ ratios formula for prime-conductor primitive characters with a fixed power saving independent of the denominator displacement. | The comparison with Theorem 1 is for fixed $\eta$ on the common logarithmic height range. Summing the exact parity terms changes the original normalized equal-weight reflected term by $O_\eta(q^{-1}(2+H)^B)$, as shown below. [Wang–Xu, Conjecture 2.1](https://arxiv.org/html/2405.04094v2#S2), [IMRN 2025](https://doi.org/10.1093/imrn/rnaf279) |
| Gou–Wang–Xu, 2026 v1 | Hypothesis 1.1 treats all primitive conductors with a prescribed exponent independent of the denominator displacement. Theorem 1.1 derives a Goldbach asymptotic from that hypothesis and GRH. Section 3.6 already uses exact primitive parity counts in the model. | We project parity directly in the finite orthogonality formula and prove the two product-truncation error bounds at prime conductor. Proposition 3 retains the scalar remainder in their exact detector. [Gou–Wang–Xu v1](https://arxiv.org/html/2611.18825v1#S3.SS6) |
| Conrey–Farmer–Zirnbauer, 2008 | Conjecture 5.1 formulates the ratios prediction for zeta in the height aspect. The underlying moments recipe treats the unitary Dirichlet family in CFKRS §4.3. | The two branches in (3) are the recipe's predictions in this setting. Sections 2 and 3 derive them and bound the errors for the stated shifts. [CFZ, Conjecture 5.1](https://arxiv.org/html/0711.0718#S5.SS2), [CFKRS, §4.3](https://arxiv.org/html/math/0206018#S4.SS3) |
| Conrey–Snaith, 2007 | Applications of ratios conjectures to zero statistics, mollified moments and zeta averages. Conjecture 2.1 is the conjectural power-form $2/2$ zeta formula. | The conductor-aspect proof here uses finite character orthogonality to give a prime-conductor ratios theorem. [Conrey–Snaith, Conjecture 2.1](https://arxiv.org/html/math/0509480#S2.SS1) |
| Goes, Jackson, Miller, Montague, Ninsuwan, Peckner and Pham, 2010 | Following their $1/1$ ratios prediction, Theorem 1.3 gives the predicted one-level density for the prime-conductor unitary family. Theorem 1.4 tests it unconditionally, with square-root agreement on Fourier support $(-1,1)$ and a power saving for support in $(-2,2)$. | The shared family supports a comparison of density and ratio techniques. Theorem 1 gives pointwise $2/2$ and $2/1$ averages of shifted values within the height box. [Goes et al., Theorems 1.3–1.4](https://arxiv.org/pdf/0909.4916) |
| Čech, 2024 | Smooth GRH $1/1$ averages by multiple Dirichlet series. Theorem 1.1 uses positive fundamental discriminants, with $0<\lvert\Re\alpha\rvert<\Re\beta<1/2$. Theorem 1.2 uses Jacobi characters of odd modulus, including imprimitive characters, with the Euler factor at $2$ removed and $\Re\alpha>0$, $\Re\beta>\varepsilon$, $\Re\alpha<1+\Re\beta$. The arguments of the $L$-functions are $1/2+\alpha,1/2+\beta$. | The family, the number of shifts and the averaging mechanism differ from the fixed-prime-conductor theorem. [Čech, Theorems 1.1–1.2](https://arxiv.org/html/2110.04409v3), [Published version](https://doi.org/10.1090/tran/9113) |
| Bui–Florea–Keating, 2023 | Special $1/1$, $2/2$ and $3/3$ formulas for monic squarefree $D$ over a function field with $\deg D=2g+1$ and $g\to\infty$, together with negative-moment bounds. The denominator displacements are bounded below on the respective scales $g^{-1/2+\varepsilon}$, $g^{-1/4+\varepsilon}$ and $g^{-1/6+\varepsilon}$. | These are shift ranges in the function-field family. [Bui–Florea–Keating](https://arxiv.org/abs/2109.10396) |
| Bui–Pratt–Robles–Zaharescu, 2020 | Theorem 1.1 evaluates the shifted twisted second moment $(\varphi^+(q))^{-1}\sum_{\chi\bmod q}^{+} L(1/2+\alpha,\chi)L(1/2+\beta,\bar\chi)\lvert A(\chi)\rvert^2$, where $A(\chi)=\sum_{a\le q^\kappa}\alpha_a\chi(a)/\sqrt a$, $\alpha_a\ll_\varepsilon a^\varepsilon$ and $\kappa<1/2+1/202$. The real shifts are $O(1/\log q)$ and the imaginary shifts $O(\log q)$. The theorem is stated for even primitive characters, and the same argument applies to odd primitive characters. | Its finite polynomial sides give a rectangular length benchmark. Reciprocal $L$-values require a separate truncation estimate. [BPRZ, Theorem 1.1](https://arxiv.org/html/1808.10803) |

For the Wang–Xu comparison, put $P_j=X_{q,j}(a)X_{q,j}(b)$ and $u=a+b-1$. By (1), the exact normalized reflected term minus its equal-weight version is $(P_1-P_0)Z_q^{2/2}(1-b,1-a;s,t)/(2(q-2))$. Factor $(q/\pi)^{-u}$ from $P_1-P_0$. This factor has modulus one on the critical line, and the remaining difference is independent of $q$ and vanishes when $u=0$ by (5). For $\lvert u\rvert$ smaller than a fixed positive constant, divide the difference by $u$ using Cauchy's derivative bound on fixed slightly larger disks in $b$, with the gamma factors bounded there by Stirling. The quotient is $O_\eta((2+H)^B)$. The only possible pole of the reflected kernel is simple at $u=0$ and its complementary factor is bounded polynomially by (34). Away from that neighborhood use (5) and (34) directly. This proves the stated $O_\eta(q^{-1}(2+H)^B)$ bound also at coalescence. [Gou–Wang–Xu v1, Section 3.6](https://arxiv.org/html/2611.18825v1#S3.SS6).

In the critical-line absolute-value argument, a product bound $de\ll X=q^k$ gives savings $\eta k$ from truncation and $1/2-k(1/2-\eta)$ from the congruences, up to $q^\varepsilon$. They coincide at $k=1$. With two independently truncated reciprocal polynomials of side length $q^k$, the reciprocal truncation estimate gives the saving $\eta k$ while the same congruence argument allows products as large as $q^{2k}$, giving saving $1/2-k(1-2\eta)$. In this proof that balance is at $k=1/[2(1-\eta)]$. This is an exponent comparison for the estimates used here. The twisted moment of BPRZ uses additional cancellation and gives its own rectangular length range. The convolved coefficient argument balances $d_0 k$ against $1-k(1/2-d_0)$ at $k=2$.

## Appendix A. Lean 4.36.0 declaration blueprint

The target module is `lean/FareyGoldbach/DirichletRatios.lean`. The block below gives typed interfaces for pending declarations and proofs for the displayed finite algebra and real-exponent identities. It uses the repository's Lean 4.36.0 toolchain and imports its existing `FareyGoldbach.Defs`. Each `Spec` is a proposition to be proved. The statements use natural subtraction only for counts, and the scalar coefficient uses casts into $\mathbb C$ before division. The orthogonality interface is the unnormalized form of (15) on units. The sum runs over Dirichlet characters with the primitive condition and parity built into the finset.

```lean
import FareyGoldbach.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing

open scoped BigOperators

namespace FareyGoldbach.DirichletRatiosBlueprint

noncomputable def primitiveParity (q : ℕ) (j : Fin 2) :
    Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter fun χ =>
    χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ j.val

def evenPrimitiveCount (q : ℕ) : ℕ := (q - 3) / 2

def oddPrimitiveCount (q : ℕ) : ℕ := (q - 1) / 2

theorem parity_count_sum (q : ℕ) (hq : 3 ≤ q) (hodd : q % 2 = 1) :
    evenPrimitiveCount q + oddPrimitiveCount q = q - 2 := by
  unfold evenPrimitiveCount oddPrimitiveCount
  omega

def ParityCountSpec : Prop :=
  ∀ q : ℕ, q.Prime → Odd q →
    (primitiveParity q 0).card = evenPrimitiveCount q ∧
    (primitiveParity q 1).card = oddPrimitiveCount q ∧
    evenPrimitiveCount q + oddPrimitiveCount q = q - 2

def ParityOrthogonalitySpec : Prop :=
  ∀ (q : ℕ), q.Prime → Odd q →
    ∀ (j : Fin 2) (u v : (ZMod q)ˣ),
      (∑ χ ∈ primitiveParity q j,
        χ (u : ZMod q) * star (χ (v : ZMod q))) =
        ((q - 1 : ℕ) : ℂ) / 2 *
          ((if (u : ZMod q) = (v : ZMod q) then 1 else 0) +
            (-1 : ℂ) ^ j.val *
            (if (u : ZMod q) = -(v : ZMod q) then 1 else 0)) -
          (if j = 0 then 1 else 0)

structure DiagonalWitness where
  g : ℕ
  d₁ : ℕ
  e₁ : ℕ
  ell : ℕ

def DiagonalSpec : Prop :=
  ∀ d e m n : ℕ, 0 < d → 0 < e → 0 < m → 0 < n →
    (d * m = e * n ↔
      ∃! w : DiagonalWitness,
        w.g = Nat.gcd d e ∧ 0 < w.ell ∧ w.d₁.Coprime w.e₁ ∧
          d = w.g * w.d₁ ∧ e = w.g * w.e₁ ∧
          m = w.e₁ * w.ell ∧ n = w.d₁ * w.ell)

noncomputable def localA (x y z : ℂ) : ℂ :=
  (1 - x - y + z) * (1 - z) / ((1 - x) * (1 - y))

theorem local_factor_numerator (x y z : ℂ) :
    (1 - x - y + z) * (1 - z) =
      (1 - x) * (1 - y) - (z - x) * (z - y) := by
  ring

theorem local_factorization (x y z : ℂ) (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) :
    localA x y z = 1 - (z - x) * (z - y) / ((1 - x) * (1 - y)) := by
  unfold localA
  rw [local_factor_numerator, sub_div, div_self (mul_ne_zero hx hy)]

theorem finite_factorization {ι : Type*} (P : Finset ι) (x y z : ι → ℂ) :
    (∏ p ∈ P, (1 - x p - y p + z p)) * (∏ p ∈ P, (1 - z p)) =
      ∏ p ∈ P, ((1 - x p) * (1 - y p) - (z p - x p) * (z p - y p)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  exact local_factor_numerator (x p) (y p) (z p)

theorem direct_cancel_local (z : ℂ) (hz : 1 - z ≠ 0) :
    (1 - z - z + z) / (1 - z) = 1 := by
  rw [show (1 - z - z + z : ℂ) = 1 - z by ring, div_self hz]

noncomputable def zetaAway (q : ℕ) (z : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ (-z)) * riemannZeta z

def ReciprocalZetaAtOneSpec : Prop :=
  ∀ q : ℕ, q.Prime → ∃ f : ℂ → ℂ,
    AnalyticAt ℂ f 1 ∧ f 1 = 0 ∧
      HasDerivAt f ((1 - (q : ℂ)⁻¹)⁻¹) 1 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (1 : ℂ) r, z ≠ 1 →
        f z = (zetaAway q z)⁻¹

theorem degenerate_swap (invZeta : ℂ → ℂ) (h : invZeta 1 = 0) (B : ℂ) :
    B * invZeta 1 * invZeta 1 = 0 := by
  simp [h]

noncomputable def Xfac (q : ℕ) (j : Fin 2) (a : ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℂ) - a) * (Real.log ((q : ℝ) / Real.pi) : ℂ)) *
    (Complex.Gamma ((1 - a + (j.val : ℂ)) / 2) /
     Complex.Gamma ((a + (j.val : ℂ)) / 2))

def GammaReflectionSpec : Prop :=
  ∀ (q : ℕ) (j : Fin 2) (a : ℂ), 0 < q → 0 < a.re → a.re < 1 →
    Xfac q j a * Xfac q j (1 - a) = 1

theorem reflected_pole_arguments (a b : ℂ) :
    let w₀ := (1 - a - b) / 2
    1 - b - w₀ = a + w₀ ∧ 1 - a - w₀ = b + w₀ ∧
      1 - a - b - w₀ = w₀ := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem pole_residue_sum (w f g : ℂ) (hm : f = g) :
    f / w + g / (-w) = 0 := by
  rw [← hm, div_neg, add_neg_cancel]

theorem distinct_pole_residue_sum (w₀ f g : ℂ) (_hw : w₀ ≠ 0) (hm : f = g) :
    f / w₀ + g / (-w₀) = 0 :=
  pole_residue_sum w₀ f g hm

def CoalescedPoleDivisionSpec : Prop :=
  ∀ (a₀ b₀ : ℂ) (f : ℂ × ℂ → ℂ),
    (1 - a₀ - b₀) / 2 = 0 →
    AnalyticAt ℂ f (a₀, 0) →
    (∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.ball a₀ r, f (a, 0) = 0) →
    ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ × ℂ → ℂ,
      AnalyticAt ℂ g (a₀, 0) ∧
        ∀ p ∈ Metric.ball (a₀, (0 : ℂ)) r, f p = p.2 * g p

theorem hyperbolic_balance (eta k : ℝ) :
    eta * k = (1 / 2 : ℝ) - k * (1 / 2 - eta) ↔ k = 1 := by
  constructor <;> intro h <;> linarith [show k * (1 / 2 - eta) =
    k / 2 - eta * k by ring]

theorem rectangular_balance (eta k : ℝ) :
    eta * k = (1 / 2 : ℝ) - k * (1 - 2 * eta) ↔ 2 * (1 - eta) * k = 1 := by
  constructor <;> intro h <;> nlinarith

theorem merged_balance (d k : ℝ) :
    d * k = 1 - k * (1 / 2 - d) ↔ k = 2 := by
  constructor <;> intro h <;> linarith [show k * (1 / 2 - d) =
    k / 2 - d * k by ring]

theorem interpolation_gap (eta theta : ℝ) (h : theta < eta) :
    eta + theta > 2 * theta := by
  linarith

theorem interpolation_exponent (eta theta : ℝ) (he : eta ≠ 0) :
    ((theta + eta) / (2 * eta)) * (-2 * eta) = -(eta + theta) := by
  field_simp
  ring

theorem scalar_threshold (eta omega : ℝ) (heta : eta < 1 / 2)
    (hω : 2 * eta < omega) :
    let saving := min (omega - 2 * eta) (1 / 2 - eta)
    0 < saving ∧ 1 + 2 * eta - omega ≤ 1 - saving ∧
      1 / 2 + eta ≤ 1 - saving := by
  dsimp
  have h₁ := min_le_left (omega - 2 * eta) (1 / 2 - eta)
  have h₂ := min_le_right (omega - 2 * eta) (1 / 2 - eta)
  refine ⟨lt_min (sub_pos.mpr hω) (sub_pos.mpr heta), ?_, ?_⟩
  · linarith
  · linarith

def ScalarTransferSpec (discrepancy error : ℕ → ℂ) (eta : ℝ) : Prop :=
  FareyGoldbach.DirichletGRH → 0 < eta → eta < 1 / 16 →
    ∀ eps : ℝ, 0 < eps → ∃ K : ℝ, 0 < K ∧
      ∀ q : ℕ, q.Prime → Odd q →
        ‖discrepancy q -
          (((q : ℂ) - 2) / ((q : ℂ) - 1)) *
          (((2 * (q : ℝ)) ^ (1 + 2 * eta) : ℝ) : ℂ) * error q‖
          ≤ K * (q : ℝ) ^ (1 / 2 + eta + eps)

end FareyGoldbach.DirichletRatiosBlueprint
```

The intended proofs of `ParityCountSpec` and `ParityOrthogonalitySpec` use the cyclic group of units at a prime, the evaluation at its unique element of order two, and the removal of the trivial character. `DiagonalSpec` records the unique witness in (20). The gcd fixes $g$, cancellation fixes $d',e'$, and positivity of $e'$ fixes $\ell$. All finite Euler identities can be instantiated at the primes in a finite cutoff, excluding $q$. Formula (22) also needs the valuation classification for the four allowed Möbius choices and the finite geometric series for the $\ell$-factor. Normal convergence and identification with the analytic Euler product are separate analytic steps. The direct local identity gives the value one after multiplying over primes in the convergent direct kernel.

For `GammaReflectionSpec`, the intended proof uses nonvanishing of $\Gamma$ when the real part is positive. The two gamma ratios are reciprocal and the two exponential exponents add to zero. At distinct poles, `reflected_pole_arguments` provides the substitutions, and the contour calculation supplies $w_0\ne0$. The analytic residue computation supplies equality of the numerators after multiplication by the reflected $X$ factors and uses $G(w_0)=G(-w_0)$. At that point `distinct_pole_residue_sum` applies the algebra of `pole_residue_sum`. For $w_0=0$, `CoalescedPoleDivisionSpec` uses the coordinates $(a,u)$ with $u=a+b-1$ and a numerator vanishing along $u=0$. The analytic quotient extends the paired model in (26) through the hyperplane.

`ReciprocalZetaAtOneSpec` records the holomorphic reciprocal of $\zeta_q$ at one, its zero there, and its first derivative $(1-q^{-1})^{-1}$. The analytic pole computation supplies these inputs. The zero is used in `degenerate_swap`, and substituting $z=1-u$ gives first coefficient $-(1-q^{-1})^{-1}$ in the differentiated exchanged kernel of Proposition 3.

The exponent lemmas encode the product cutoff for the reciprocals, the two-side rectangular estimate, and the product cutoff after convolution, respectively. If $\eta<1$, the rectangular equality gives $k=1/[2(1-\eta)]$ by division. For $0<\theta<\eta$ the interpolation gap is positive. To instantiate `ScalarTransferSpec`, fix $0<\eta<1/16$ and $\sigma=1/2+\eta$. Take `discrepancy q` to be the left side of (41) and `error q` to be the actual scalar $\mathscr E_\eta(q)$ in (40). In real coordinates $s=\sigma+ix$, $t=\sigma+iy$ this is $(2\pi)^{-2}$ times the integral on $\mathbb R^2$ of $\mathcal W(s,t)(2q)^{i(x+y)}\left.\partial_a\partial_b(E_0-E_1)(a,b;s,t)\right|_{a=s,b=t}$. The mixed derivative on independent numerator disks has a polynomial height bound by Section 4.4, and (39) supplies exponential decay, so the integral is absolutely convergent. The right-hand power in the interface is the transfer error. `scalar_threshold` gives the two required inequalities for (53), using $2\sigma=1+2\eta$.

The analytic instantiation uses `FareyGoldbach.DirichletGRH` in the open critical strip, including conductor one. It also uses classical nonvanishing on $\Re u=1$ for primitive Dirichlet $L$-functions and for $\zeta$ away from its pole. The relevant Mathlib declarations are `DirichletCharacter.LFunction_ne_zero_of_re_eq_one` and `riemannZeta_ne_zero_of_one_le_re`. At $u=1$ the reciprocal of $\zeta_q$ is handled by `ReciprocalZetaAtOneSpec`. The remaining analytic dependencies are the primitive functional equation and uniform Stirling estimates, the uniform GRH bounds, Mellin inversion and contour shifts, joint holomorphic continuation, three lines, and the detector integration. Sutherland's Lean checks concern Alpöge's proof of RH and Dirichlet GRH. This appendix gives the declaration interfaces and proof boundary for the ratios and transfer results.
