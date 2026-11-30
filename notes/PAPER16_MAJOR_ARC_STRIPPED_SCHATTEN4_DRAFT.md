# Major-arc stripping and averaged Schatten bounds for a balanced exponential kernel

**Paper 16 · Proof draft for independent review**

## Abstract

For a prime $q$, let $H=q^{1/2}$ and consider the matrix on $[H,2H)\cap\mathbb Z$ with entries
$$
K(ab)=\sum_{m,y\ge1}W_1(m/H)W_2(y/H)e^{2\pi i abmy/q}.
$$
We give an explicit smooth subtraction of the rational zero modes at denominators $\ll D=q^{1/2-\eta}$. Its entrywise $\ell^1$ cost is $O_\varepsilon(q^{3/2-\eta+\varepsilon})$. The residual $J$ has pointwise bound $O(q/D)$ and an exact localized divisor representation. For $0<\eta<1/4$ we unconditionally bound the fourth Schatten moment of $J(hab)$, averaged over $h\in\mathbb F_q^\times$, by $O_\varepsilon(q^{23/6+\varepsilon})$. The proof combines a lattice count with the hybrid Weyl bound of Petrow and Young. For $1/24\le\eta<1/4$ and $0<\delta<1/24$, one exceptional set of size $O_\varepsilon(q^{5/6+4\delta+\varepsilon})$ suffices for all bounded separated coefficient sequences to enjoy a $q^{3/2-\delta+\varepsilon}$ bound. Under Dirichlet GRH the average is $O_\varepsilon(q^{7/2+\varepsilon})$. For fixed nonzero nonnegative weights it is unconditionally $\gg_\eta q^{7/2}(\log q)^2$, so the GRH upper bound has the sharp power of $q$.

The raw fourth moment is $\gg q^4$ at $h=1$ along infinitely many primes if $F(2)\ne0$, where $F$ is the rational zero-mode integral. Its twist average is $\gg q^4$ when both weights are nonzero. For nonnegative, nonzero $W_1,W_2$ at the asymmetric endpoint $A=1,\ B=q/2$, explicit $0,1$ coefficients give a $\gg q^{3/2}$ bilinear sum. For balanced $h=1$, a flat quadratic-character model rules out an argument based only on generic size bounds. We identify the remaining signed shifted-divisor estimate and its critical Kloosterman parameters. The same residual has an exact incomplete Eisenstein representation on the space of unimodular lattices. Its mean-zero continuous spectrum gives a Haar correlation bound on the common Hecke cover. For $1/24\le\eta<1/4$, the $q^{5/6+\varepsilon}$ short-arc discrepancy square bound (6.9), with the same column weights as the fourth trace, would give a $q^{35/24+\varepsilon}$ bound for the original bilinear form at $h=1$. This short-arc estimate remains open. A finite numerical experiment is reported separately from the proofs.

## 1. Introduction and main results

Throughout $q$ is prime and tends to infinity, $H=\sqrt q$, $e(x)=\exp(2\pi i x)$, and $e_d(x)=e(x/d)$ for every positive integer $d$. The Fourier transform is $\widehat W(\xi)=\int_{\mathbb R} W(x)e(-x\xi)\,dx$. For a character modulo $q$, the Gauss sum is $\tau(\chi)=\sum_{x\bmod q}\chi(x)e_q(x)$, with characters extended by zero at $0$. The test functions $W_1,W_2\in C_c^\infty((0,\infty))$ are fixed, supported in $[1,2]$, and may be complex unless positivity is specified. All constants may depend on the fixed test functions and fixed exponents. The notation $q^\varepsilon$ permits every $\varepsilon>0$, with a corresponding constant. All summation intervals for integer variables are understood as integer points.

Put $I=[H,2H)\cap\mathbb Z$ and $I_A=[A,2A)\cap\mathbb Z$. Define
$$
K(t)=\sum_{m,y\ge1}W_1(m/H)W_2(y/H)e_q(tmy),\qquad
S(q;h,\alpha,\beta)=\sum_{a\in I_A,b\in I_B}\alpha_a\beta_b K(hab).
$$
The ordinary fixed sum uses $h=1$. Here and below a bounded coefficient sequence has entries of modulus at most one. To allow both hard and smooth windows, let $W_0$ be a fixed nonnegative smooth function compactly supported in $(0,\infty)$, with $W_0\ge1$ on $[1,2]$, and write $w_a=W_0(a/H)$. Weighted matrices act on the finite index set of positive integers in the support of $w$. For a kernel $L$ on $\mathbb Z/q\mathbb Z$, set
$$
\begin{aligned}
M_L(h)_{a,b}&=\sqrt{w_a}L(hab)\sqrt{w_b},\\
G_{L,h}(b_1,b_2)&=\sum_a w_a L(hab_1)\overline{L(hab_2)},\\
\mathcal T_{4,L}(h)&=\operatorname{Tr}\big((M_L(h)^*M_L(h))^2\big)
=\sum_{b_1,b_2}w_{b_1}w_{b_2}|G_{L,h}(b_1,b_2)|^2.
\end{aligned}
$$
The order of conjugation in the definition of $G$ does not affect its squared modulus. The hard matrix uses $w=\mathbf 1_I$. For every $h$, this matrix is obtained from the smooth one by restriction and diagonal contractions, since $w\ge1$ on $I$. Its fourth Schatten moment is at most the smooth one. For example, for a right contraction $D_0$ one has $M D_0D_0^* M^*\le MM^*$, and $0\le P\le Q$ implies $\operatorname{Tr}(P^2)\le\operatorname{Tr}(Q^2)$ by $\operatorname{Tr}(Q^2-P^2)=\operatorname{Tr}((Q-P)(Q+P))\ge0$. Use adjoints for left contractions. The norm inequality used for $S$ itself also follows directly from finite Cauchy–Schwarz, as shown in §4.

Define the fixed functions and lattice height
$$
\begin{aligned}
F(x)&=\iint W_1(u)W_2(v)e(xuv)\,du\,dv,\\
\rho(x)&=\int W_1(u)W_2(x/u)\,\frac{du}{u},\\
\Lambda_t&=\{(d,s)\in\mathbb Z^2:s\equiv td\pmod q\},\qquad
\lambda(t)=\min_{(d,s)\in\Lambda_t\setminus\{0\}}\max(|d|,|s|).
\end{aligned}
$$
In particular $F(x)=\int\rho(v)e(xv)\,dv$, and $\rho$ is smooth and supported in $[1,4]$. The argument $t$ in assertions about $\lambda(t)$ or the pointwise cap is a residue class, represented by an integer. For $0<\eta<1/2$, take $D=q^{1/2-\eta}$. Fix $0\le\omega\le1$ smooth on $[0,\infty)$, equal to $1$ on $[0,1]$ and to $0$ on $[5/4,\infty)$. Set
$$
K_{\rm maj}(t)=q\sum_{d\ge1}\frac{\omega(d/D)}d
                \sum_{\substack{j\in\mathbb Z\\(j,d)=1}}
                F(t-qj/d),\qquad J=K-K_{\rm maj}.
$$
The inner series converges rapidly and defines a smooth $q$-periodic function of real $t$. Write $\mathcal T_4(h)=\mathcal T_{4,J}(h)$, $\mathcal T_{4,\mathrm{raw}}(h)=\mathcal T_{4,K}(h)$, and $G=G_{J,1}$ in the fixed-point statements. A twist average always means $(q-1)^{-1}\sum_{h\in\mathbb F_q^\times}$.

### Theorem 1 (endpoint example and smooth major-arc subtraction)

**(a)** For fixed nonnegative nonzero $W_1,W_2$, every sufficiently large prime $q$ admits explicit $0,1$ coefficients with $A=1$, $B=q/2$, and $M=Y=H$ such that $|S(q;1,\alpha,\beta)|\gg q^{3/2}$.

**(b)** For $A=B=H$, the subtraction defined above satisfies
$$
\sum_{a,b\in I}|K_{\rm maj}(hab)|\ll_\varepsilon qDq^\varepsilon\quad(h\ne0),\qquad
\|J\|_{\ell^\infty(\mathbb Z/q\mathbb Z)}\ll q/D.
$$
More precisely $|J(t)|\ll q/\lambda(t)$ when $\lambda(t)>D$, and $J(t)=O_{L,\eta}(q^{-L})$ for every fixed $L>0$ when $\lambda(t)\le D$. The exact additive Fourier coefficient of $J$ is the reduction modulo $q$ of
$$
f_D(n)=\sum_{my=n}
\left[W_1(m/H)W_2(y/H)-\rho(n/q)B_D(m)\right],\qquad
B_D(m)=\sum_{\ell\ge1}\frac{\mu(\ell)}{\ell}\omega(m\ell/D).
$$
For the weighted matrix, the physical diagonal obeys
$$
\sum_b w_b^2|G_{J,h}(b,b)|^2\ll_\varepsilon q^{7/2+\eta+\varepsilon}
\qquad(h\ne0).
$$

### Theorem 2 (fourth-moment spikes of the raw kernel)

**(a)** If $F(2)\ne0$, then $\mathcal T_{4,\mathrm{raw}}(1)\gg q^4$ along infinitely many primes. This holds already for the hard matrix. When $W_1=W_2=W$ and $W(x)=\exp(1-(1-(2x-3)^2)^{-1})$ on $1<x<2$, extended by zero, §3 certifies $\Re F(2)>0.00031$.

**(b)** If both $W_1,W_2$ are nonzero, then $\mathbb E_h\mathcal T_{4,\mathrm{raw}}(h)\gg q^4$ for all sufficiently large primes. The hard and smooth raw moments have upper bound $O_\varepsilon(q^{4+\varepsilon})$. Thus a direct $q^{4-\Delta}$ estimate for the raw fourth moment, either uniformly at $h=1$ in (a) or on average in (b), is excluded. The spike statement concerns the Schatten method and leaves open the optimal bound for the signed bilinear sum.

### Theorem 3 (unconditional twist average and simultaneous coefficient bound)

For every fixed $0<\eta<1/4$, one has
$$
\mathbb E_h\mathcal T_4(h)\ll_\varepsilon q^{23/6+\varepsilon}.
$$
If $1/24\le\eta<1/4$ and $0<\delta<1/24$, then, except for $O_\varepsilon(q^{5/6+4\delta+\varepsilon})$ residues $h\ne0$, the balanced bound
$$
|S(q;h,\alpha,\beta)|\ll_\varepsilon q^{3/2-\delta+\varepsilon}
$$
holds simultaneously for all bounded $\alpha,\beta$ on $I$. In particular an $\varepsilon$ smaller than $1/6-4\delta$ gives a set of relative density tending to one. Its definition does not involve either coefficient sequence.

### Theorem 4 (GRH upper bound and unconditional lower bound)

For $0<\eta<1/4$, Dirichlet GRH implies $\mathbb E_h\mathcal T_4(h)\ll_\varepsilon q^{7/2+\varepsilon}$. If the fixed $W_1,W_2$ are nonnegative and nonzero, the unconditional bound
$$
\mathbb E_h\mathcal T_4(h)\gg_\eta q^{7/2}(\log q)^2
$$
holds already for the hard matrix. The two bounds match in the power of $q$.

### Theorem 5 (a fixed-point norm obstruction and a signed reduction)

**(a)** For $q\equiv1\pmod4$, let $\chi$ be the quadratic character, extended by zero, and $C_*(u)=1+\chi(u-1)$. On units its additive transform is $K_*(t)=\tau(\chi)\chi(t)e_q(t)$, with $|\tau(\chi)|=\sqrt q$. It has the pointwise, additive-Fourier, multiplicative-Fourier and energy sizes of a flat minor-arc kernel, yet the hard matrix $K_*(ab)$ has fourth moment $\gg q^4$. Section 6 states the bounds explicitly and accounts for the transform at $t=0$.

**(b)** Substitution of $f_D$ gives the exact shifted-divisor and fiber-Poisson formulas (1)–(3) in §6. The small-gcd zero frequency vanishes to arbitrary order after the signed $r$-average. In the uncorrected pair of local divisor blocks, a high column ratio $\lambda(b_2/b_1)>q^\theta$ and reduced factor ratio $m_1:m_2=u:v$ of height at most $Q$ give a Gram contribution $\ll_\varepsilon q^{3/2-\theta+\varepsilon}Q^3$. The nonzero frequency blocks with the longest shifts have Kloosterman fraction parameter $(|s|/g)A_\nu/(UV)\asymp1$ in each of the four products from the two-term expression for $f_D$.

**(c)** Section 6.5 gives the exact incomplete Eisenstein representation $J(t)/H=F_D(g_{t,q}\mathbb Z^2)$. The lattice function is orthogonal to the constants and all cusp forms, has $|F_D(L)|\ll 1+\min(H/D,\lambda(L)^{-1})$ and satisfies $\|F_D\|_2^2\ll\log(2H/D)$. Its Haar pairings $\rho_b$ on the common Hecke covers satisfy $\sum_b|\rho_b|^2\ll_\varepsilon q^{1/2+\varepsilon}$.

### Conditional reduction and open problem

For fixed $\eta,\theta>0$ with $2\eta+\theta<1/2$, let $E(b_1,b_2)$ be the signed local shifted-divisor sum in §6, normalized by $G(b_1,b_2)=H E(b_1,b_2)$. The open estimate (4) asks for some $\Delta>0$ such that the weighted square sum of $E$ over $\lambda(b_2/b_1)>q^\theta$ is $O_\varepsilon(q^{3-\Delta+\varepsilon})$. It implies the balanced fixed-$h=1$ bound with saving
$$
\min\!\left(\eta,\frac{\Delta}{4},\frac{1/2-\theta-2\eta}{4}\right).
$$
In the equivalent formulation with a saving $\Delta_{\rm full}$ in the full residual trace, the saving is $\min(\eta,\Delta_{\rm full}/4)$. The twist-averaged theorem leaves (4) open. At the target exponent $23/6$, §6.5 also gives the equivalent short-arc discrepancy condition (6.9), with matching column weights in the discrepancy and trace. Condition (6.9) would give the fixed-$h=1$ bilinear bound $O_\varepsilon(q^{35/24+\varepsilon})$ for $1/24\le\eta<1/4$. The Haar bound is unconditional. The required short-arc discrepancy estimate remains open.

Sections 2–6 prove the stated results. Section 7 specifies a reproducible floating-point experiment and compares the analytic estimates with closely related literature. Appendix A describes the finite Lean certificate and identifies the analytic inputs to its interfaces.

## 2. Proof of Theorem 1

### 2.1. Rational Poisson summation

For a reduced fraction $h/d$, $d\geq 1$, write $s=dt-qh$ and $\lambda=s/d$. Thus $t/q=h/d+\lambda/q$. Split each of $m,y$ into residue classes modulo $d$, and apply Poisson summation to the smooth weight in those two variables. With the Fourier convention in Section 1, this gives
$$
K(t)=\frac{q}{d}\sum_{j,k\in\mathbb Z}e_d(-\bar h jk)
 \iint W_1(u)W_2(v)e\!\left(\lambda uv-\frac Hd(ju+kv)\right)\,du\,dv.
\tag{2.1}
$$
Indeed, the product of the two Poisson scaling factors is $(H/d)^2$, and the complete sum
$$
\sum_{x,y\bmod d}e_d(hxy+jx+ky)=d\,e_d(-\bar h jk)
$$
follows by summing over $y$ and using $(h,d)=1$. For $d=1$ all phases of modulus $1$ are $1$.

The zero-frequency integral in (2.1) is $F(\lambda)$. The function $F$, together with all its derivatives, has Schwartz decay on the real line. For example, differentiating under the integral introduces bounded powers of $uv$, and repeated integration by parts in $v$ gives arbitrary decay because $u\geq1$ on the support. If $|s|\le H/4$, choose the coordinate whose frequency has larger absolute value for every $(j,k)\ne(0,0)$. Its phase derivative has absolute value at least $(H/(2d))\max(|j|,|k|)$, since $u,v\le2$ on the support. The derivative is constant in the integration coordinate with the other coordinate fixed. Integrating by parts $N$ times and summing over $(j,k)\ne(0,0)$ therefore gives, for $N>2$,
$$
K(t)=\frac qd F(s/d)
 +O_{W_1,W_2,N}\!\left(\frac qd(d/H)^N\right).
\tag{2.2}
$$

### 2.2. The endpoint construction

Suppose $W_1,W_2$ are nonnegative and nonzero. Fix $\sigma=1/64$. Then
$$
\inf_{|\lambda|\le \sigma}\Re F(\lambda)>0,
$$
since $1\le u,v\le2$ implies $\cos(2\pi\lambda uv)\ge \cos(\pi/4)>0$ on the support. Let $c>0$ be a sufficiently small constant to be chosen below. For integers $d\in[cH,2cH]$ and $s$ with $0<|s|\le \sigma d$ and $(d,s)=1$, choose the unique integer $0<h<d$ with
$$
qh\equiv -s\pmod d.
$$
For large $q$, these moduli satisfy $1<d<q$ and the congruence is invertible. Define $t=(qh+s)/d$. It is the nearest integer to $qh/d$, satisfies $0<t<q$, and has $|t-qh/d|\le\sigma$. The fraction $h/d$ is reduced.

For each $d$, Möbius inversion counts the positive admissible $s$ as $\sigma\varphi(d)+O(\tau(d))$. The asymptotic $\sum_{d\le x}\varphi(d)=3x^2/\pi^2+O(x\log(2x))$ follows by writing $\varphi(d)=d\sum_{\ell\mid d}\mu(\ell)/\ell$ and summing the multiples of $\ell$. The divisor-pair count gives $\sum_{d\le x}\tau(d)\ll x\log(2x)$. Hence there are $\gg_{c,\sigma} q$ admissible pairs. If two pairs give the same reduced center $h/d$, their denominators and numerators agree, so their $s$ values are congruent modulo $d$. They agree because their difference has absolute value at most $2\sigma d<d$. Distinct centers, after multiplication by $q$, are separated by at least $q/(dd')\ge 1/(4c^2)>2\sigma$ for the choice of $c$ below. Their associated integers $t$ are therefore distinct. The involution $(d,s,h)\mapsto(d,-s,d-h)$ sends $t$ to $q-t$. For odd $q$ it has no fixed point, so half of the resulting integers lie in $(q/2,q)$.

For a concrete choice, take $N=4$ in (2.2), put $a_0=\cos(\pi/4)\int W_1\int W_2$, and let $A_4$ be the bound for the nonzero-frequency sum after extracting $(d/H)^4$. Integration by parts gives the admissible constant
$$
A_4=\pi^{-4}
 \max\bigl(\|W_1^{(4)}\|_1\|W_2\|_1,\|W_1\|_1\|W_2^{(4)}\|_1\bigr)
 \sum_{(j,k)\ne(0,0)}\max(|j|,|k|)^{-4}.
$$
Choose $c=\min(1/16,(a_0/(4(1+A_4)))^{1/4}/2)$. Then $|s|\le2c\sigma H$ and the error after extracting $q/d$ is at most $a_0/4$. Thus $\Re K(t)\gg_{W_1,W_2,c}H$ for every selected $t\in(q/2,q)$. Take $\alpha_1=1$ and let $\beta_b$ be the indicator of the selected $t$'s on $[q/2,q)$. These are explicit $\{0,1\}$ coefficients, and
$$
\Re S(q;1,\alpha,\beta)
=\sum_{\text{selected }t>q/2}\Re K(t)\gg qH=q^{3/2}.
$$
All scale parameters here are exactly $A=1,\ B=q/2,\ M=Y=H$.

### 2.3. A lattice bound for the kernel

For integer $t$, write
$$
\Lambda_t=\{(m,r)\in\mathbb Z^2:r\equiv tm\pmod q\},
\qquad
\lambda(t)=\min_{v\in\Lambda_t\setminus\{0\}}\|v\|_\infty .
$$
This lattice has determinant $q$. A pigeonhole argument applied to the residues $tj$ for $0\le j\le\lceil H\rceil$ shows that $\lambda(t)\ll H$. For large $q$ a shortest vector has nonzero first coordinate and is primitive in $\mathbb Z^2$: a common divisor $g>1$ would be less than $q$, and division by $g$, invertible modulo $q$, would give a strictly shorter vector in $\Lambda_t$. Orient a shortest vector $(d,s)$ with $d>0$.

Poisson summation in $y$ gives the exact identity
$$
K(t)=H\sum_{(m,r)\in\Lambda_t}
 W_1(m/H)\widehat W_2(-r/H).
\tag{2.3}
$$
Let $X\ge1$. For $H\le m\le2H$ and $|r|\le XH$, the determinant $dr-sm$ is a multiple of $q$, of size $O(XH\lambda(t))$. There are $O(1+X\lambda(t)/H)$ possible determinant layers. Any two points on one layer differ by an integer multiple of $(d,s)$, since it is primitive. There are at most $O(1+XH/\lambda(t))$ such points in the indicated box. These two bounds and $\lambda(t)\ll H$ give $O(X^2H/\lambda(t))$ points in the box. Dyadically summing (2.3) with Schwartz decay yields
$$
|K(t)|\ll_{W_1,W_2}\frac q{\lambda(t)}.
\tag{2.4}
$$

### 2.4. Construction and bounds for the analytic subtraction

For every positive $d$ occurring in $K_{\mathrm{maj}}$ and each rational center $qh/d$, set $s=dt-qh$. Take $R=q^{1/2-\eta/2}$, and first consider only centers with $|s|\le R$. For any two such centers at the same integer $t\bmod q$, the determinant $ds'-d's$ is divisible by $q$ and has absolute value $O(DR)=o(q)$. It is therefore zero. Since $(d,s)=1$ is equivalent to $(d,h)=1$ for $d<q$, the centers are the same. In particular the truncated sum has at most one term.

The discarded terms with $|s|>R$ are $O_{L,\eta,W_1,W_2}(q^{-L})$ for each $L>0$, uniformly in $t$. To see this, enlarge the sum at each $d$ to all integers $s$ with $|s|>R$, and use
$$
\sum_{d\le 5D/4}\frac qd \sum_{|s|>R}(1+|s|/d)^{-N}
\ll_N qD(1+R/D)^{1-N}.
$$
As $R/D=q^{\eta/2}$, one can choose $N$ arbitrarily large. On the retained range $|s|\le R$, $R\le H/4$ eventually and $(d/H)^N\ll_N q^{-\eta N}$, so the error in (2.2) is likewise $O_{L,\eta,W_1,W_2}(q^{-L})$.

If $\lambda(t)\le D$, the oriented shortest vector gives a retained reduced center with $\omega(d/D)=1$. Its zero mode is precisely the term in $K_{\mathrm{maj}}$. For every $L>0$,
$$
J(t)=O_{L,\eta,W_1,W_2}(q^{-L}) \qquad (\lambda(t)\le D).
\tag{2.5}
$$
If $\lambda(t)>D$, the retained main term, when present, has absolute value at most a constant times $q/\max(d,|s|)\le q/\lambda(t)$, by the decay of $F$. Together with (2.4) and the tail estimate this gives
$$
|J(t)|\ll_{W_1,W_2,\eta} q/\lambda(t)\qquad(\lambda(t)>D).
\tag{2.6}
$$
Consequently $\|J\|_\infty\ll q/D$ on the integer residue classes.

For the $\ell^1$ bound, let $t$ run through a complete residue system. For each $d<q$, the map $(t,h)\mapsto s=dt-qh$ is injective on that system times $\mathbb Z$, since $t\equiv d^{-1}s\pmod q$. Therefore
$$
\sum_{t\bmod q}|K_{\mathrm{maj}}(t)|
\ll\sum_{d\le5D/4}\frac qd\sum_{s\in\mathbb Z}(1+|s|/d)^{-2}
\ll qD.
\tag{2.7}
$$
Each residue $t$ is attained by at most $O_\varepsilon(q^\varepsilon)$ pairs $a,b\asymp H$ in fixed positive supports. Indeed, $ab=O(q)$ has $O(1)$ positive integer lifts per residue, each with at most $\tau(ab)$ factorizations. Here and below the bound $\tau(n)\ll_\varepsilon n^\varepsilon$ follows by absorbing $\alpha+1$ into $p^{\varepsilon\alpha}$ for large primes $p$, with a bounded product of constants for the remaining primes. Applying (2.7) to the product multiplicities proves $\sum_{a,b\asymp H}|K_{\mathrm{maj}}(ab)|\ll_\varepsilon q^{3/2-\eta+\varepsilon}$. The proof also applies to $K_{\mathrm{maj}}(hab)$ uniformly for $h\ne0\bmod q$, because $t\mapsto ht$ permutes the residue classes.

### 2.5. Exact additive coefficients

Making the change of variable $x=uv$ in $F$ gives
$$
\rho(x)=\int W_1(v)W_2(x/v)\,\frac{dv}{v},\qquad
F(\lambda)=\int_{\mathbb R}\rho(x)e(\lambda x)\,dx ,
$$
where $\rho$ is smooth and supported in $[1,4]$. Let $C_{\mathrm{maj}}(u)=q^{-1}\sum_{t\bmod q}K_{\mathrm{maj}}(t)e_q(-tu)$, with $u$ represented by an integer. Split $h$ modulo $d$ in the definition of $K_{\mathrm{maj}}$. Translating $t$ by multiples of $q$ combines the periodic sums into a sum over all integers. Poisson summation of $F(t-qh/d)e(-tu/q)$ then gives
$$
C_{\mathrm{maj}}(u)
=\sum_d\frac{\omega(d/D)}d
 \sum_{j\in\mathbb Z}\rho(j+u/q)c_d(u+jq),
\tag{2.8}
$$
where $c_d(n)=\sum_{h\bmod d,\ (h,d)=1}e_d(hn)$. The sign of the argument is immaterial because the reduced residues are closed under negation.

The identity $c_d(n)=\sum_{m\mid(d,n)}m\mu(d/m)$ follows by Möbius inversion of the coprimality condition in the Ramanujan sum. Thus
$$
\sum_d\frac{\omega(d/D)}d\,c_d(n)
=\sum_{m\mid n} B_D(m),
\qquad
B_D(m)=\sum_{\ell\ge1}\frac{\mu(\ell)}{\ell}\,\omega(m\ell/D).
$$
On the other hand, the additive coefficient of $K$ at $u$ is $\sum_{my\equiv u(q)}W_1(m/H)W_2(y/H)$, by finite additive orthogonality. The additive coefficient of $J$ is consequently
$$
C_J(u)=\sum_{\substack{n\ge1\\n\equiv u\bmod q}}f_D(n),\qquad
f_D(n)=\sum_{my=n}
\left[W_1(m/H)W_2(y/H)-\rho(n/q)B_D(m)\right].
\tag{2.9}
$$
We also record bounds for use below. The elementary estimate $|c_d(n)|\le(d,n)$ follows prime-power by prime-power from the Ramanujan sum formula and multiplicativity. Since
$$
\sum_{d\le5D/4}\frac{(d,n)}d
=\sum_{\substack{m\mid n\\m\le5D/4}}\frac{\varphi(m)}m
 \sum_{\ell\le5D/(4m)}\frac1\ell
\ll \tau(n)\log(2D),
$$
and $n=qj+u$ in (2.8) is positive and lies in $[q,4q]$, we obtain $\max_u(|C_J(u)|+|C_K(u)|)\ll_\varepsilon q^\varepsilon$. Finite additive Parseval and the product multiplicity bound give
$$
\sum_{t\bmod q}(|J(t)|^2+|K(t)|^2)\ll_\varepsilon q^{2+\varepsilon},
\qquad
\sum_{a,b\asymp H}(|J(hab)|^2+|K(hab)|^2)
\ll_\varepsilon q^{2+\varepsilon}
\tag{2.10}
$$
uniformly for $h\ne0\bmod q$. Smooth bounded weights on the $a,b$ axes preserve these estimates.

### 2.6. The physical diagonal

Fix $b\asymp H$ and a unit twist $h$. For $1\le X\ll H$, if $\lambda(hab)\le X$, choose an oriented shortest vector $(d,s)$, with $1\le d\le X$ and $|s|\le X$. Then $ad\equiv s\overline{hb}\pmod q$. For each of the $O(X)$ choices of $s$ this residue class has $O(1)$ positive lifts $ad=O(HX)=O(q)$, and each lift has $O_\varepsilon(q^\varepsilon)$ factorizations. Thus
$$
\#\{a\asymp H:\lambda(hab)\le X\}\ll_\varepsilon Xq^\varepsilon .
\tag{2.11}
$$
The range $X\ll H$ here means $X\le C H$ for any fixed $C$, so it includes the whole range of the shortest vector. Write $G_h(b,b)=\sum_a w_a|J(hab)|^2$. Use (2.5) on $\lambda(hab)\le D$ and (2.6), (2.11) on the dyadic bands $\lambda(hab)\asymp X$ for $X\ge D$. This gives
$$
\sup_b G_h(b,b)\ll_\varepsilon q^{2+\varepsilon}/D .
$$
Now $w_b\ge0$ is bounded and $\sum_b w_bG_h(b,b)\ll_\varepsilon q^{2+\varepsilon}$ by (2.10), so
$$
\sum_b w_b^2|G_h(b,b)|^2
\le \left(\sup_b w_bG_h(b,b)\right)\sum_b w_bG_h(b,b)
\ll_\varepsilon q^{7/2+\eta+\varepsilon}.
$$
This completes Theorem 1.

## 3. Proof of Theorem 2

For a finite matrix $L$, the diagonal of $L^*L$ gives
$$
\operatorname{tr}((L^*L)^2)\ge\sum_{a,b}|L_{a,b}|^4.
\tag{3.1}
$$
The same trace is at most $\|L\|_{\rm F}^4$ by the singular-value identity. The raw upper bound $O_\varepsilon(q^{4+\varepsilon})$, for each nonzero twist, follows from (2.10). For lower bounds the hard interval $[H,2H)$ suffices, since $W_0\ge1$ there.

### 3.1. Infinitely many prime spikes at the fixed twist

Apply Koukoulopoulos [Kou, Theorem 1.6] to the shift $+1$, with $x=X$, interval length $X/10$, $y=0.60\sqrt X$, $z=0.65\sqrt X$, and any fixed $B\ge2$ in his logarithmic range condition. These parameters satisfy the hypotheses for all large $X$, and the right side of the theorem is positive because there are integers with a divisor in $(y,z]$. Thus there is a prime $q$ such that $q+1\in(0.9X,X]$ and $q+1$ has a divisor $d\in(0.60\sqrt X,0.65\sqrt X]$. The resulting primes are unbounded. Put
$$
a=2d,\qquad b=(q+1)/d.
$$
For large $X$, both $a/\sqrt q$ and $b/\sqrt q$ lie strictly between $1$ and $2$, by the given intervals for $d/\sqrt X$ and $(q+1)/X$. Also $ab=2(q+1)\equiv2\pmod q$. Formula (2.2) with the center $0/1$ shows that
$$
K(2)=qF(2)+O_{L,W_1,W_2}(q^{-L})
$$
for every $L>0$. If $F(2)\ne0$, the entry $(a,b)$ has size $\gg q$, and (3.1) proves the claimed $\gg q^4$ lower bound on that prime subsequence.

### 3.2. The standard bump and an interval certificate

For the numerical weight
$$
W(x)=
\begin{cases}
\exp\!\bigl(1-(1-(2x-3)^2)^{-1}\bigr),&1<x<2,\\
0,&\text{otherwise},
\end{cases}
$$
let $W_1=W_2=W$. The real part of $F(2)$ is the integral over $[1,2]^2$ of $f(u,v)=W(u)W(v)\cos(4\pi uv)$. On $(1,2)$, set $z=2x-3$, $p=(1-z^2)^{-1}$. Then $p'=4zp^2$ and $p''=8p^2+32z^2p^3$. Since $\max_{p\ge1}p^j e^{-p}=(j/e)^j$ for positive integers $j$, we have
$$
\|W'\|_\infty\le16/e,\qquad
\|W''\|_\infty\le4096/e^3+32/e+864/e^2<333.
$$
Using $|W|\le1$ and $u,v\le2$, each pure second derivative of $f$ is bounded by $333+2(16/e)(8\pi)+(8\pi)^2<1300$. These bounds extend to the boundary by smoothness.

The tensor midpoint rule with $n=512$ equal subdivisions on each axis therefore has absolute error at most $2\cdot1300/(24n^2)<0.000414$. This follows from the single-interval midpoint error $\|g''\|_\infty/(24n^3)$ on an interval of length $1/n$, summing over intervals, and applying the rule separately in each axis. The finite midpoint sum lies in the interval $[0.00073134844,0.00073134846]$. The following outward-rounded interval computation reproduces this enclosure. The trigonometric recurrence uses exact addition identities on the underlying reals, and interval arithmetic propagates enclosure at every step.

```python
from mpmath import iv

iv.dps = 32
n = 512
x = [1 + iv.mpf(2*i + 1)/(2*n) for i in range(n)]
w = [iv.exp(1 - 1/(1 - (2*u - 3)**2)) for u in x]
total = iv.mpf(0)
for i, u in enumerate(x):
    angle = 4*iv.pi*u*x[i]
    c, s = iv.cos(angle), iv.sin(angle)
    step = 4*iv.pi*u/n
    dc, ds = iv.cos(step), iv.sin(step)
    for j in range(i, n):
        total += (1 if i == j else 2)*w[i]*w[j]*c
        c, s = c*dc-s*ds, s*dc+c*ds
total /= n*n
assert total > iv.mpf("0.00073134844")
assert total < iv.mpf("0.00073134846")
```

Subtracting the analytic midpoint-error bound gives $\Re F(2)>0.00031$.

### 3.3. Raw lower bound averaged over all twists

For any two nonzero weights allowed in Section 1, $\rho$ is not identically zero. Its Mellin transform is the product of the two entire Mellin transforms of $W_1,W_2$, by the substitution $x=uv$. Neither transform vanishes identically, by Fourier uniqueness in the logarithmic variable, so neither does the product. Fourier uniqueness then gives $F\not\equiv0$. By continuity, choose a fixed nonzero reduced rational $s_0/d_0$ for which $F(s_0/d_0)\ne0$.

For every sufficiently large prime, set $t_0=s_0d_0^{-1}\bmod q$, which is a unit. The integer $h_0=(d_0 t_0-s_0)/q$, with $t_0$ on any fixed representative, is coprime to $d_0$. Formula (2.2), applied to $h_0/d_0$, gives $|K(t_0)|\gg_{W_1,W_2,d_0,s_0}q$. For each $a,b\in[H,2H)$ exactly one $h\in\mathbb F_q^\times$ has $hab=t_0$. Averaging (3.1) over the twists and retaining these entries yields
$$
\frac1{q-1}\sum_{h\ne0}\mathcal T_{4,\mathrm{raw}}(h)
\ge \frac{\#([H,2H)\cap\mathbb Z)^2}{q-1}|K(t_0)|^4
\gg q^4 .
$$
Thus direct use of the unmodified Schatten-four trace encounters a $q^4$-scale contribution even after twist averaging.

## 4. Twist averaging and proof of Theorem 3

Write $N=q-1$ and let characters be extended by zero on multiples of $q$, including the principal character. All finite multiplicative transforms in this section are on $\mathbb F_q^\times$. We use
$$
c(\chi)=\sum_{t\ne0}J(t)\overline{\chi(t)},\qquad
J(t)=\frac1N\sum_\chi c(\chi)\chi(t)\quad(t\ne0),\qquad
U_0(\chi)=\sum_a w_a\chi(a),\quad w_a=W_0(a/H).
$$
The row and column supports lie in a fixed positive interval times $H$, so their elements are units for all sufficiently large $q$. The finitely many smaller primes can be absorbed into the constants. The Fourier and lattice estimates in Section 2 give
$$
\sum_{t\ne0}|J(t)|^2\ll_\varepsilon q^{2+\varepsilon},\qquad
\sum_\chi |c(\chi)|^2\ll_\varepsilon q^{3+\varepsilon}.
\tag{4.1}
$$
We retain the lattice bounds $|J(t)|\ll q/\lambda(t)$ for $\lambda(t)>D$ and $J(t)=O_{B,\eta}(q^{-B})$ for $\lambda(t)\le D$, where $\lambda(t)$ is the least sup-norm of a nonzero vector in $\Lambda_t=\{(d,s)\in\mathbb Z^2:s\equiv dt\pmod q\}$.

### 4.1. Character estimates for the analytic subtraction

The analytic input [PY, Theorem 1.1] is the uniform bound
$$
L(1/2+i\tau,\chi)\ll_\varepsilon (q(1+|\tau|))^{1/6+\varepsilon}
$$
for primitive Dirichlet characters. Every nonprincipal character modulo a prime $q$ is primitive. Let $\kappa$ denote an exponent for which the right side is $(q(1+|\tau|))^{\kappa+\varepsilon}$. Thus $\kappa=1/6$ holds unconditionally, and the generalized Lindelöf consequence of Dirichlet GRH gives $\kappa=0$ [IK, Corollary 5.20]. For a fixed smooth compactly supported function $\psi$ on $(0,\infty)$, $X>0$, and $v\in\mathbb R$, Mellin inversion on $\Re z=1/2$ gives
$$
\sum_{n\ge1}\chi(n)\psi(n/X)(n/X)^{iv}
 \ll_{\psi,\varepsilon} X^{1/2}q^{\kappa+\varepsilon}(1+|v|)^{\kappa+\varepsilon}
\qquad (\chi\ne\chi_0).
\tag{4.2}
$$
Indeed, the integral has integrand $L(z,\chi)X^z\widetilde\psi(z+iv)$, where $\widetilde\psi(z)=\int_0^\infty \psi(x)x^{z-1}\,dx$. Entireness for nonprincipal $\chi$ and rapid vertical decay of the Mellin transform justify moving the contour. On $z=1/2+i\tau$, the growth factor in $\tau$ is absorbed by $(1+|v|)^{\kappa+\varepsilon}$ and the rapid decay in $\tau+v$. In particular $|U_0(\chi)|\ll_{\varepsilon} H^{1/2}q^{\kappa+\varepsilon}$ for $\chi\ne\chi_0$, and $|U_0(\chi_0)|\ll H$.

For the original kernel, put $V_i(\chi)=\sum_{n\ge1}W_i(n/H)\chi(n)$, and define $\tau(\chi)=\sum_{x\ne0}\chi(x)e_q(x)$. A change of variable $tmy\mapsto x$ in the multiplicative transform gives exactly
$$
c_K(\chi)=\tau(\overline\chi)V_1(\chi)V_2(\chi).
$$
Equation (4.2) and $|\tau(\overline\chi)|=\sqrt q$ give $|c_K(\chi)|\ll_\varepsilon q^{1+2\kappa+\varepsilon}$ for $\chi\ne\chi_0$. The principal character has $\tau(\chi_0)=-1$, giving $|c_K(\chi_0)|\ll q$.

For the subtraction, use the parametrization $s=dt-hq$ in its defining sum, with $t$ ranging once modulo $q$. Since all contributing $d<q$, $(s,d)=1$ is equivalent to $(h,d)=1$ and $t=s\overline d$ modulo $q$. Absolute convergence from the decay of $F$ yields
$$
c_{K_{\rm maj}}(\chi)=q\sum_{d\ge1}\frac{\omega(d/D)}{d}\chi(d)
    \sum_{\substack{s\in\mathbb Z\\(s,d)=1}}\overline{\chi(s)}F(s/d).
\tag{4.3}
$$
Here and below $\chi(s)=0$ if $q\mid s$, so the inner sum may be restricted to nonzero $s$.

To bound (4.3) for $\chi\ne\chi_0$, separate the sign of $s$ and insert smooth dyadic partitions $d\asymp L$ and $|s|\asymp R$, using a fixed bump $\phi$ supported in a compact subset of $(0,\infty)$. Expand $1_{(s,d)=1}=\sum_{g\mid(s,d)}\mu(g)$ and write $d=gn$, $s=\pm gm$ with $n,m\ge1$. Since every contributing $g<q$, the factors $\chi(g)$ and $\overline{\chi(g)}$ cancel exactly. After extracting $q/L$ and a constant of modulus one from the sign, the joint weight in $x=gn/L$ and $y=gm/R$ is
$$
\Psi_{L,R}^{\pm}(x,y)=\frac{\phi(x)\phi(y)}{x}\,\omega(Lx/D)\, F\!\left(\pm\frac{R}{L}\frac{y}{x}\right).
$$
Every derivative of this compactly supported weight has bound $O_{A,i,j}((1+R/L)^{-A})$ for any fixed $A$. This follows from rapid decay of $F$ and all its derivatives, with powers of $R/L$ from differentiation absorbed by increasing the decay order. The derivatives of $\omega(Lx/D)$ are uniformly bounded on contributing blocks since $L\ll D$. Fourier inversion in $\log x,\log y$ expresses $\Psi_{L,R}^{\pm}$ as an integral of $x^{iu}y^{iv}$ against a kernel bounded by
$$
\ll_{A,B} (1+R/L)^{-A}(1+|u|)^{-B}(1+|v|)^{-B}.
$$
One may multiply the separated factors by fixed smooth cutoffs that equal one on the supports of $\phi(x)$ and $\phi(y)$. Applying (4.2) to these factors at lengths $L/g$ and $R/g$, and taking $B$ large, bounds the fixed $(L,R,g)$ contribution to (4.3) by
$$
\ll_{A,\varepsilon} q^{1+2\kappa+\varepsilon}
       \frac{\sqrt{R/L}}{g}(1+R/L)^{-A}.
$$
The $g$-sum contributes at most $O(\log(2q))$ since $g\ll L\ll D$. The dyadic $R$-sum of $\sqrt{R/L}(1+R/L)^{-A}$ is bounded uniformly in $L$ for $A>1$, and the number of relevant $L$-blocks is $O(\log(2q))$. This yields $|c_{K_{\rm maj}}(\chi)|\ll_\varepsilon q^{1+2\kappa+\varepsilon}$.

For $\chi=\chi_0$, restoring the terms with $s\equiv0\pmod q$ in (4.3) changes the result by $O(q)$. The term $s=0$ is allowed by coprimality only for $d=1$, and the terms with $s\ne0$ divisible by $q$ are rapidly decreasing. To bound the restored sum, expand coprimality by Möbius inversion and use one-dimensional Poisson with $B=d/g$:
$$
\sum_{(s,d)=1} F(s/d)=\sum_{g\mid d}\mu(g)\sum_{j\in\mathbb Z}F(j/(d/g)),\qquad
\sum_{j\in\mathbb Z}F(j/B)=B\sum_{k\in\mathbb Z}\rho(kB).
$$
The last identity uses $F(\lambda)=\int\rho(x)e(\lambda x)\,dx$. For an integer $B>4$ its right side is zero, and for $1\le B\le4$ it is bounded uniformly. Consequently the restored inner sum is $O(1)$, giving $c_{K_{\rm maj}}(\chi_0)\ll q\log(2q)$. We have proved, for the two values of $\kappa$ used here,
$$
\max_\chi |c(\chi)|\ll_\varepsilon q^{1+2\kappa+\varepsilon}.
\tag{4.4}
$$

### 4.2. Joint ratio count

For $z\in\mathbb F_q^\times$, let $m(z)$ be the number of pairs $(b_1,b_2)$ in the column support with $b_2/b_1=z$. Then $\sum_zm(z)\ll q$. The lattice $\Lambda_z$ gives
$$
m(z)\ll 1+H/\lambda(z),\qquad
\sum_{m(z)>L}m(z)\ll q/L\quad(L\text{ sufficiently large}).
\tag{4.5}
$$
To see the first bound, split the points in a box of radius $O(H)$ into lines parallel to a shortest primitive vector of length $\lambda(z)$. Their determinants with that vector are multiples of $q$, so there are $O(1+H\lambda(z)/q)=O(1)$ lines, and the number of points per line is $O(1+H/\lambda(z))$. For $R$ above an absolute constant, $m(z)>R$ forces $\lambda(z)\ll H/R$. A short vector with nonzero first coordinate determines $z$, so the number of these ratios is $O(q/R^2)$. Summing this count over dyadic ranges of $m(z)>L$ gives the second bound.

Define $P_z(t)=J(t)\overline{J(zt)}$ for $t\ne0$. The structural estimate used in the twist average is
$$
\sum_{z\ne0}m(z)\sum_{t\ne0}|P_z(t)|^2\ll_\varepsilon q^{4+\varepsilon}.
\tag{5}
$$
Terms with $\lambda(t)\le D$ or $\lambda(zt)\le D$ have arbitrary power savings by Section 2. For the remaining terms split $\lambda(t)\asymp X$, $\lambda(zt)\asymp Y$ dyadically. Thus $D\ll X,Y\ll H$. Choose a canonical shortest primitive vector $(d,s)$ for $t$ and $(d',s')$ for $zt$, both with positive first coordinate. These first coordinates are strictly between zero and $q$. The second coordinates are nonzero since $t,zt$ are units. Then
$$
b_2sd'\equiv b_1s'd\pmod q.
$$
Both sides are nonzero integers with absolute value $O(HXY)$. Put $L_*=HXY$. Since $\eta<1/4$, $L_*\gg HD^2=q^{3/2-2\eta}\gg q$. The number of pairs of integers in this range congruent modulo $q$ is $O(L_*(1+L_*/q))=O(L_*^2/q)=O(X^2Y^2)$. For each pair the two products have $O_\varepsilon(q^\varepsilon)$ signed three-factor decompositions, by the standard divisor bound. The resulting sextuple determines $(b_1,b_2,t)$, because $t=s\overline d$ in $\mathbb F_q$. The dyadic block therefore has $O_\varepsilon(X^2Y^2q^\varepsilon)$ triples. Its squared weight is $O(q^4/(X^2Y^2))$ by the lattice bound on $J$. Summing over dyadic blocks proves (5).

### 4.3. Parseval and the simultaneous corollary

Let $f_z(\chi)=\sum_{t\ne0}P_z(t)\overline{\chi(t)}$, and set
$$
G_h(b_1,b_2)=\sum_a w_a J(hab_1)\overline{J(hab_2)},\qquad
\mathcal T_4(h)=\sum_{b_1,b_2}w_{b_1}w_{b_2}|G_h(b_1,b_2)|^2.
$$
Since $G_h(b_1,b_2)=\sum_a w_a P_z(hb_1a)$, multiplicative Fourier inversion and averaging over $h$ give the exact identity
$$
\frac1N\sum_{h\ne0}|G_h(b_1,b_2)|^2=\frac1{N^2}\sum_\chi |U_0(\chi)|^2|f_z(\chi)|^2.
\tag{4.6}
$$
For nonprincipal characters, use (4.2) and $\sum_\chi|f_z(\chi)|^2=N\sum_{t\ne0}|P_z(t)|^2$. With bounded column weights and (5), their contribution to the averaged trace is at most
$$
\ll_\varepsilon \frac{Hq^{2\kappa+\varepsilon}}{N}\sum_zm(z)\sum_{t\ne0}|P_z(t)|^2
\ll_\varepsilon q^{7/2+2\kappa+\varepsilon}.
\tag{4.7}
$$

For the principal character, write $p_z=\sum_{t\ne0}P_z(t)$. Multiplicative Fourier inversion gives $p_z=N^{-1}\sum_\chi |c(\chi)|^2\overline{\chi(z)}$. Thus (4.1), (4.4), and Cauchy–Schwarz give
$$
\sum_z|p_z|^2=\frac1N\sum_\chi|c(\chi)|^4\ll_\varepsilon q^{4+4\kappa+\varepsilon},\qquad
\max_z|p_z|^2\le\left(\sum_{t\ne0}|J(t)|^2\right)^2\ll_\varepsilon q^{4+\varepsilon}.
$$
The principal term in (4.6) has prefactor $|U_0(\chi_0)|^2/N^2\ll 1/q$. Split $z$ at multiplicity $L=q^{1/2-2\kappa}$ and apply (4.5) to the upper tail. The principal contribution to the averaged trace is
$$
\ll_\varepsilon q^{-1}\left(Lq^{4+4\kappa+\varepsilon}+\frac qLq^{4+\varepsilon}\right)
\ll_\varepsilon q^{7/2+2\kappa+\varepsilon}.
\tag{4.8}
$$
With $\kappa=1/6$, (4.7) and (4.8) yield the unconditional exponent $23/6$.

For the simultaneous bound on hard intervals, use the smooth majorizer $W_0\ge1$ on $[1,2]$. Let $M_h$ have entries $\sqrt{w_a}J(hab)\sqrt{w_b}$ and let $P=M_h^*M_h$. For any vector $v$, finite Cauchy–Schwarz gives
$$
\|M_hv\|_2^2=v^*Pv
\le\Big(\sum_{i,j}|P_{ij}|^2\Big)^{1/2}
    \Big(\sum_{i,j}|v_i|^2|v_j|^2\Big)^{1/2}
=\mathcal T_4(h)^{1/2}\|v\|_2^2 .
$$
The matrix on the hard intervals is a restriction after diagonal contractions, so its operator norm is at most $\|M_h\|_{2\to2}\le\mathcal T_4(h)^{1/4}$. For any $|\alpha_a|,|\beta_b|\le1$, their $\ell^2$ norm product is $O(H)$. Testing with $\bar\alpha$ on the left, the contribution of $J$ is therefore at most $O(H\mathcal T_4(h)^{1/4})$. The bound $\sum_t|K_{\rm maj}(t)|\ll qD$, together with the divisor bound for the multiplicity of $ab\bmod q$, bounds the complementary contribution by $O_\varepsilon(q^{3/2-\eta+\varepsilon})$ uniformly in $h$. Indeed multiplication by $h$ permutes the residues.

Declare $h$ exceptional if $\mathcal T_4(h)>q^{4-4\delta}$. Markov's inequality applied to the nonnegative traces gives at most
$$
\ll_\varepsilon q^{1+23/6-(4-4\delta)+\varepsilon}
=q^{5/6+4\delta+\varepsilon}
$$
exceptional twists. For $0<\delta<1/24$, the exceptional fraction tends to zero after taking $\varepsilon$ small. On the common complement, the same matrix bound applies to every pair of bounded coefficient sequences. If $1/24\le\eta<1/4$, adding the major term gives $O_\varepsilon(q^{3/2-\delta+\varepsilon})$, as claimed.

## 5. The GRH upper bound and the proof of Theorem 4

Under Dirichlet GRH, use $\kappa=0$ in (4.2)–(4.8). Both terms of the average then have the bound $O_\varepsilon(q^{7/2+\varepsilon})$, with split $L=H$ in the principal term. The bound is for the twist average of the same analytically subtracted kernel $J$.

For the lower bound suppose $W_1,W_2$ are fixed, nonnegative and nonzero. Then $F(0)>0$. Choose fixed $\gamma,c>0$ small enough that $\Re F(x)\ge F(0)/2$ for $|x|\le\gamma$, that $2\gamma c^2<1$, and that the nonzero frequencies below have modulus at most $F(0)/4$ after extracting $q/d$. For every pair
$$
2D\le d\le cH,\qquad 1\le s\le\gamma d,\qquad (d,s)=1,
$$
take the unique $t\in\mathbb F_q^\times$ with $td\equiv s$, and let $h=(dt-s)/q$ for the representative $0\le t<q$. The pairs give distinct $t$, since equality of residues forces $q\mid ds'-d's$, and the determinant has absolute value below $q$ by the choice of $c,\gamma$. Equality of rational slopes between primitive vectors of positive denominator then forces equality of the pairs.

The same two-dimensional Poisson formula as in Section 2 applies at $h/d$ with $\lambda=s/d$. On the support of the original weights $|\lambda|\le\gamma$. For a nonzero frequency pair $(j,k)$, integrate in the variable with the larger $|j|,|k|$. The derivative of the phase has lower bound a constant times $(H/d)\max(|j|,|k|)$ once $c$ is small. Repeated integration by parts bounds the sum of the nonzero terms in units of $q/d$ by $O_A((d/H)^A)$. The initial choice of $c$ then gives $|K(t)|\gg q/d$.

The analytic subtraction is rapidly decreasing on these residues. A contributing $d'\le 5D/4$ with $|s'|=|d't-qh'|\le q^{1/2-\eta/2}$ would satisfy $q\mid ds'-d's$. The absolute value of this determinant is $o(q)$, so it would force equality of primitive vectors, contrary to $d\ge2D$. The remaining $s'$ terms have arbitrary power savings by the Schwartz tail estimate of Section 2. It follows that $|J(t)|\gg q/d$ on these distinct residues.

On a dyadic shell $L\le d<2L$ wholly inside $[2D,cH]$, the number of the selected pairs is $\gg_\gamma L^2$. To see this, expand $1_{(d,s)=1}$ by Möbius inversion. The number with both variables divisible by $g$ equals the area of $L\le x<2L,\ 0<y\le\gamma x$ divided by $g^2$, with error $O_\gamma(L/g+1)$, by counting the integer $y$'s for each integer $x$. Summing gives the area times $1/\zeta(2)$, with error $O_\gamma(L\log(2L))$. Each shell thus contributes $\gg q^2$ to $\sum_{t\ne0}|J(t)|^2$. There are $\asymp_\eta\log q$ such shells for large $q$, so
$$
\sum_{t\ne0}|J(t)|^2\gg_\eta q^2\log q.
\tag{5.1}
$$

The rank of $M_h$ is $O(H)$. If $\sigma_i(h)$ are its singular values, Cauchy–Schwarz gives $\sum_i\sigma_i(h)^4\gg H^{-1}(\sum_i\sigma_i(h)^2)^2$. Averaging and applying Jensen, we obtain
$$
\frac1N\sum_{h\ne0}\mathcal T_4(h)
\gg H^{-1}\left(\frac1N\sum_{h\ne0}\|M_h\|_F^2\right)^2.
$$
Since $h\mapsto hab$ permutes the units for each $(a,b)$ in the support,
$$
\frac1N\sum_{h\ne0}\|M_h\|_F^2
  =\frac{(\sum_a w_a)(\sum_b w_b)}{N}\sum_{t\ne0}|J(t)|^2.
$$
Each weight sum is $\asymp H$ for the smooth majorizer. The same proof applies verbatim with $w=\mathbf1_I$, when the weight sums are $\#I\asymp H$. Consequently (5.1) gives the unconditional lower bound $\gg_\eta q^{7/2}(\log q)^2$ for either convention. Together with the GRH upper bound, this determines the power exponent of the averaged subtracted trace.

## 6. The fixed twist (Theorem 5 and the Conditional Criterion)

### 6.1. A norm obstruction on the unit group

Let $q\equiv1\pmod4$ be prime, and let $\chi$ be its quadratic character, extended by zero at zero. Set $C_*(u)=1+\chi(u-1)$ and
$$
K_*(t)=\sum_{u\bmod q} C_*(u)e_q(tu).
$$
Thus $0\le C_*(u)\le2$. The quadratic Gauss sum identity gives
$$
K_*(0)=q,\qquad K_*(t)=\tau(\chi)\chi(t)e_q(t)\quad(t\ne0),
\qquad |\tau(\chi)|=H.
$$
Indeed the constant term vanishes for $t\ne0$, and shifting $u$ by $1$ in the character term gives the displayed identity. For a nonprincipal character $\psi$, grouping the two variables in $|\tau(\psi)|^2$ by their ratio gives $\sum_{z\ne0}\psi(z)\sum_{v\ne0}e_q((z-1)v)=q$. For every multiplicative character $\psi$,
$$
\left|\sum_{t\ne0}K_*(t)\overline{\psi(t)}\right|
 = H\,|\tau(\chi\bar\psi)|\le q.
$$
Here the Gauss sum of the principal character is $-1$. Consequently the unit kernel has the required pointwise cap, the full unit-group square mass is $q(q-1)$, and the square mass on the balanced product matrix is $O(q^2)$. The full-field additive coefficients are bounded, and the Mellin coefficient cap meets the GRH exponent used in Section 5. The joint square-energy condition (5) also holds for this flat unit kernel. For each unit ratio $z$, the sum over $t\ne0$ of $|K_*(t)K_*(zt)|^2$ is $q^2(q-1)$, and the total ratio multiplicity is $O(q)$. These size statements do not encode the arithmetic cancellation on specific major arcs. If a pointwise cap on all residues including zero is desired, subtract $q\mathbf 1_{t=0}$ from $K_*$, which replaces $C_*$ by $\chi(u-1)$ and leaves all balanced product matrices and their Mellin coefficients unchanged.

Fix a small absolute $\zeta>0$, for example $1/100$, and take $a,b$ in $[H,(1+\zeta)H]$. Set $\alpha_a=\chi(a)$, $\beta_b=\chi(b)$ there, and set them to zero in the rest of the balanced interval. The character factors cancel. On that shorter rectangle,
$$
1\le ab/q\le(1+\zeta)^2,\qquad
\Re e_q(ab)\ge \cos(2\pi((1+\zeta)^2-1))>0.
$$
After rotation by $\overline{\tau(\chi)}/|\tau(\chi)|$, the real part of the bilinear sum is $\gg H^3$. If $M_*=(K_*(ab))_{a,b\in[H,2H)}$, the two testing vectors each have norm $O(H^{1/2})$, so $\|M_*\|_{\rm op}\gg q$. Therefore $\operatorname{Tr}((M_*^*M_*)^2)\gg q^4$. This also applies to the weighted matrix with $W_0\ge1$ on $[1,2]$, by diagonal contraction.

The corresponding congruence correlation has a precise resonance. For units $b_1,b_2$, solve $b_1 u-b_2 v=r$ for $v$. The two linear character terms each sum to zero, so
$$
\sum_{b_1u-b_2v=r} C_*(u)\overline{C_*(v)}
 =
 q+\chi(b_1/b_2)
 \begin{cases}
 q-1,&r=b_1-b_2,\\
 -1,&r\ne b_1-b_2.
 \end{cases}
$$
To verify the distinct-root case, translating and scaling gives $\sum_x\chi(x(x-1))=-1$. Completing the square, the number of pairs satisfying $y^2=x(x-1)$ is $q-1$, since the resulting difference of squares is a fixed nonzero field element and has one solution for each choice of a nonzero first factor. In the coincident-root case a square contributes $1$ at each of the $q-1$ nonzero arguments. This model shows that the pointwise, energy, additive coefficient, and Mellin magnitude bounds alone do not control the fixed-twist trace. Its coefficients are independent of the local divisor formula proved in Section 2.

### 6.2. The weighted local divisor correlation

Write $w_x=W_0(x/H)$, $\Phi(r)=\widehat W_0(-r/H)$, and use the column Gram convention
$$
G(b_1,b_2)=\sum_a w_a J(ab_1)\overline{J(ab_2)},\qquad
\mathcal T_4(1)=\sum_{b_1,b_2}w_{b_1}w_{b_2}|G(b_1,b_2)|^2 .
$$
The diagonal bounds transfer to the hard interval by contraction. Set
$$
A_{b_1,b_2}(r)=
\sum_{\substack{u,v\bmod q\\ b_1u-b_2v\equiv r\bmod q}}
C_J(u)\overline{C_J(v)}.
$$
By the exact additive coefficient formula in Section 2, and orthogonality modulo $q$,
$$
 A_{b_1,b_2}(r)
 =\sum_{k\in\mathbb Z}\ \sum_{b_1 n_1-b_2 n_2=kq+r}
       f_D(n_1)\overline{f_D(n_2)},\qquad
 G(b_1,b_2)=H\sum_{r\in\mathbb Z}\Phi(r) A_{b_1,b_2}(r).
 \tag{1}
$$
The second identity follows from
$\sum_a w_a e_q(a x)=H\sum_{r\equiv x\bmod q}\widehat W_0(-r/H)$.
The polynomial-weighted averages over $r$ in this section are absolutely convergent. Schwartz decay confines $r$ to $|r|\le Hq^\varepsilon$ with an arbitrary power-saving error after increasing the decay exponent. In that window $|k|\ll H$, and $k$ can also be zero or negative.

In the notation of Section 2,
$$
f_D(n)=\sum_{my=n}
 \left(W_1(m/H)W_2(y/H)-\rho(n/q)B_D(m)\right),\qquad
B_D(m)=\sum_{j\ge1}\frac{\mu(j)}j\omega(mj/D).
$$
Thus the four terms of the product in (1) have local factorisations on both sides. In each factorisation $m_i\asymp L_i$, $y_i\asymp Y_i=q/L_i$, with $L_i\asymp H$ for the original weight and $L_i\ll D$ for the correction. Here and below one can split the factors into smooth dyadic blocks. The factor $B_D(m_i)$ depends only on $m_i$ and may be kept as an arithmetic coefficient when completing over $y_i$. The single-kernel subtraction removes the rational zero mode appearing in Section 2. The two-point zero mode below depends jointly on the two factors and the displacement.

Write $s=kq+r$, $B_i=b_i m_i$, $g=(B_1,B_2)$, $U=B_1/g$, $V=B_2/g$. If $g\nmid s$, there is no point on the integer fibre. Otherwise its $y_1$ coordinates are precisely the progression $y_1\equiv\bar U(s/g)\pmod V$, and $y_2=(B_1y_1-s)/B_2$. After scaling $y_1=Y_1 x$, let $f_{s,B_1,B_2}(x)$ denote the product of the two smooth $y$-weights along this fibre. For instance, in the original-original block with $Y_1=Y_2=H$ it is $W_2(x)\overline{W_2((B_1Hx-s)/(B_2H))}$. Any $m_i$-only coefficients can be factored out of this definition. Poisson on the $y_1$ progression gives exactly
$$
 \mathbf 1_{g\mid s}\frac{Y_1}{V}
     \sum_{\nu\in\mathbb Z}
       \widehat f_{s,B_1,B_2}(\nu Y_1/V)\,
       e_V\!\left(\nu\,(s/g)\bar U\right).
 \tag{2}
$$
The Fourier transform uses $\widehat f(\xi)=\int f(x)e(-x\xi)\,dx$. All smooth seminorms are uniform on these dyadic blocks, since $B_iY_i\asymp qH$ and $s=O(qH)$ in the support of a contributing fibre. The progression modulus is $V\asymp HL_2/g$, the prefactor is $Y_1/V\asymp gH/(L_1L_2)$, and the effective frequency length is $A_\nu=V/Y_1\asymp L_1L_2/(Hg)$. Also $U\asymp HL_1/g$. On the long displacement blocks $|s|\asymp qH$ with nonzero frequencies in their natural range,
$$
 \frac{(|s|/g)A_\nu}{UV}\asymp 1 .
 \tag{3}
$$
Indeed before inserting dyadic scales the left side equals $|s|/(B_1Y_1)$ when $A_\nu=V/Y_1$. Thus shortening a divisor factor reduces both a modulus and the frequency length. If $A_\nu$ is smaller than a negative fixed power of $q$, the nonzero frequencies are negligible by smoothness. Equation (3) concerns the blocks where this argument does not discard them.

### 6.3. Two subcritical parts of the fixed correlation

First, the $\nu=0$ part of (2) is rapidly negligible after the $r$-weight when $g<cH$, for a fixed small $c>0$ depending on the support of $W_0$. For each $k$, put $r_0=-kq\bmod g$. For every integer $j\ge0$,
$$
 \sum_{r\equiv r_0\bmod g}r^j\Phi(r)=0.
$$
Indeed the Fourier transform of $x\mapsto\Phi(x)$ equals $H W_0(H\xi)$, and multiplying by $x^j$ differentiates the transform up to a constant. Poisson on the residue class therefore samples derivatives of $W_0$ at points $Hn/g$. The point $0$ and all nonzero samples are outside its support if $c$ is sufficiently small. The function $\widehat f_{kq+r,B_1,B_2}(0)$ has $j$th $r$-derivative $O_j((qH)^{-j})$. Apply Taylor's formula at $r=0$ and use the preceding vanishing for the polynomial. For any integer order $L$, the resulting $r$-sum is
$$
 \ll_L (qH)^{-L}\sum_{r\in\mathbb Z}|r|^L|\Phi(r)|
 \ll_L H q^{-L}.
$$
To handle all $k$, one can first restrict to $|r|\le q^{3/4}$, incurring arbitrary negative powers since each $r$ meets only $O(H)$ contributing $k$'s. On this window $|k|\ll H$. Extend the $r$-sum in that finite $k$ range back to all integers, again by rapid decay. The prefactor and number of factorisations grow at most polynomially in $q$, so increasing $L$ gives any prescribed negative power after summation. This proves the small-$g$ zero-mode assertion for all four mixed pieces.

Second, let $z=b_2/b_1\bmod q$, and write $\lambda(z)$ for the least nonzero sup-norm of a point of $\Lambda_z=\{(x,y)\in\mathbb Z^2:y\equiv zx\bmod q\}$. If $\lambda(z)>q^\theta$, with $0<\theta<1/2$, consider the original-original part of $G$ restricted to factor pairs with $m_1:m_2=u:v$ in lowest terms and $\max(u,v)\le Q$, where $1\le Q\le 2H$. Write $m_1=du,\ m_2=dv$. Poisson in $y_1,y_2$ yields the common prefactor $H^2$ and the congruences $r_1\equiv ab_1du,\ r_2\equiv ab_2dv\pmod q$, with Schwartz weights in $r_i/H$. For each fixed $(u,v)$, these imply
$$
 (r_1,r_2)\in\Lambda_{zv/u},\qquad \lambda(zv/u)\ge \lambda(z)/Q.
$$
The inequality follows by sending a nonzero $(x,y)\in\Lambda_{zv/u}$ to $(vx,uy)\in\Lambda_z$. Determinant-$q$ lattice counting in a box of side $TH$, followed by the Schwartz weights, bounds the weighted number of such pairs by $O(1+HQ/\lambda(z))$. For the lattice count, decompose along a primitive shortest vector and its parallel translates. The number of translates is $O(1+TH\lambda/q)$, and each contains $O(1+TH/\lambda)$ points. Since $\lambda\ll H$, their product is $O(T^2(1+H/\lambda))$ for $T\ge1$, which is summable against the Schwartz factors. Each $r_1$ specifies $ad\bmod q$ because $b_1u$ is a unit for large $q$. The integer $ad$ has size $O(q)$, giving $O(1)$ lifts, each with $O_\varepsilon(q^\varepsilon)$ divisor pairs. Thus the restricted part is
$$
 \ll_\varepsilon q^{1+\varepsilon}Q^2(1+HQ/\lambda(z))
 \ll_\varepsilon q^{3/2-\theta+\varepsilon}Q^3.
$$
In particular the shared-factor case $m_1=m_2$ is subcritical, and so is the range $Q=q^\gamma$ with $3\gamma<\theta$. This estimate is for the restricted original-original Gram summand.

There is also a direct bound for the sector of small *column* ratios in the actual stripped kernel. If $\lambda(z)\le q^\theta$, a representing primitive pair of height at most $q^\theta$ lifts to an integer proportion of $b_1,b_2$: their determinant is a multiple of $q$ of size $O(Hq^\theta)=o(q)$. At height $j$ there are $O(j)$ primitive pairs, each giving $O(H/j)$ choices of the common factor. The number of these column pairs is $O(Hq^\theta)$. By Cauchy–Schwarz in $a$ and the single-column estimate $G(b,b)\ll_\varepsilon q^{3/2+\eta+\varepsilon}$ from Section 2, their contribution to $\mathcal T_4(1)$ is $O_\varepsilon(q^{7/2+\theta+2\eta+\varepsilon})$.

### 6.4. Scope of the direct spectral estimates

Here we record precise parameter comparisons for the long-displacement block in (2). They do not preclude a bound that retains more of its joint arithmetic structure.

* The affine shifted-divisor theorem of Topaçoğulları [Top, Theorem 1.1] treats full divisor coefficients and imposes $f_i\ll x_i^{1-\varepsilon}$ on the offsets of $r_i n+f_i$. In the coprime column block $b_i\asymp H$, one has $r_i\asymp H,\ x_i\asymp q$, and a shift $s=b_1 f_2-b_2 f_1$ of size $qH$ requires at least one offset $\gg q$. Even a formal application ignoring those hypotheses and setting the Ramanujan exponent to zero gives an error of size $q^{3/4+\varepsilon}$, larger than the $O(H)$ possible integer points in a single coprime fibre. The congruence-averaged result of Blomer–Fouvry–Kowalski–Michel–Milićević [BFKMM, Theorem 3.2] assumes the homogeneous congruence $m\equiv\pm n\bmod q$, prescribed level-one automorphic coefficients, and lengths of product at most $q^{2+\varepsilon'}$. A general additive shift $r$ is outside that congruence hypothesis. Absorbing $b_i$ into the two sequences here produces lengths $qH$ with product $q^3$ and sparse localized divisor coefficients.
* For the original-original block with $g=1$, fix $s\asymp qH$ and apply the Bettin–Chandee trilinear fraction estimate formally with $M=N=q,\ A=H,\ |\vartheta|\asymp qH$, after separation of the smooth weights. The two divisor axes only occupy $H$ values each, so the three $\ell^2$ norms contribute $q^{3/4+\varepsilon}$. The two size terms of [BC, Theorem 1] are both $q^{9/8}$, and the multiplier factor is $O(1)$. After the progression prefactor $H/V\asymp q^{-1/2}$ the bound is $q^{11/8+\varepsilon}$. The absolute budget of the completed fixed-$s$ sum is already $q^{1+\varepsilon}$. The newer estimates of Pascadi [Pas, Corollaries 4.8 and 4.10] have a term $\sqrt A/N\asymp1$ at the combined numerator length $A\asymp q^2,\ N\asymp q$, or $\sqrt{|\vartheta|A}/N\asymp1$ when a large multiplier is kept outside the length. The relevant comparison is (3).
* In the same block, with $(b_1,b_2)=1$, complete $m_1$ modulo $b_2m_2$ for fixed $(\nu,s)$. The phase in (2) is $e_{b_2m_2}(\nu s\overline{b_1}\overline{m_1})$, and the smooth $m_1$-weight at scale $H$ gives a sum of $S(\nu s\,\overline{b_1},\xi;b_2m_2)$ over $|\xi|\lesssim H$, with another factor $H/(b_2m_2)$. The two-cusp Kuznetsov formulation has level $b_1b_2\asymp q$, generalized modulus $b_2m_2\sqrt{b_1}\asymp q^{5/4}$, and Bessel argument of order one on $|\xi|\asymp H,\ |\nu|\asymp H,\ |s|\asymp qH$. In the notation of [Pas, Corollary 4.5], take $X=1$ and $(R,S,C,N,M)\asymp(H,H,H,H,H^4)$, with the level weights at one pair and additive twist zero. The range condition at $X=1$ follows from $W(1)\le\|w\|_1$ in that notation. In this dyadic block with favorable spectral gcd parameter $1$, the normalized $1/m_2$-weighted $(m_2,\xi)$ sum has bound $O_\varepsilon(S\sqrt{RN}\,q^\varepsilon)=O_\varepsilon(q^{1+\varepsilon})$. The two Poisson factors are $H^{-2}$, giving an extra $H^{-1}$ relative to $1/m_2$. This yields $O_\varepsilon(Hq^\varepsilon)$ for fixed $(\nu,s)$ in the stated block and $O_\varepsilon(q^{1+\varepsilon})$ after absolute summation over those $\nu$. The comparison uses the two-cusp normalization of [DI] and [Pas]. A further estimate must use the signs in $\nu$ and the packets $s=kq+r$ jointly.

The last requirement can be checked directly by re-completing the two shift variables. In the original-original coprime block with $B_i=b_i m_i$, let $V_\nu(s)=\widehat f_{s,B_1,B_2}(\nu H/B_2)$ and $\xi=\nu\bar B_1/B_2$. Fourier transformation in $s$ gives
$$
 \widehat V_\nu(\omega)
 =B_2H\,\widehat{\overline{W_2}}(-B_2H\omega)\,
             \widehat W_2(\nu H/B_2+B_1H\omega).
$$
To verify it, change variables $s=B_1 H x-B_2 H y$ inside the integral defining $V_\nu$, at fixed $x$. Poisson first along $s\equiv r\pmod q$ and then in $r$ now gives
$$
 \sum_{k,r}\Phi(r)V_\nu(kq+r)e(\xi(kq+r))
 =
 \frac Hq\sum_{\ell\in\mathbb Z}\widehat V_\nu(\ell/q-\xi)
                \sum_{j\in\mathbb Z}W_0((jq-\ell)/H).
$$
Indeed the first transform produces $q^{-1}\widehat V_\nu(\ell/q-\xi)e_q(\ell r)$, and the second sum produces $H\sum_j W_0((jq-\ell)/H)$. Set
$$
 a=jq-\ell,\quad r_2=q\nu\bar B_1-B_2\ell,\quad
 r_1=(B_1r_2-q\nu)/B_2.
$$
The last expression is integral because $B_1\bar B_1\equiv1\bmod B_2$. It satisfies $r_i\equiv aB_i\bmod q$ and $B_1r_2-B_2r_1=\nu q$. Conversely $a,r_1,r_2$ subject to these conditions give $\ell=(q\nu\bar B_1-r_2)/B_2$, followed by $j=(a+\ell)/q$. Both are integers by the same congruences. The Fourier weights have become $\widehat W_2(-r_1/H)\overline{\widehat W_2(-r_2/H)}$. Their effective ranges are $|r_i|\lesssim H$. Including the $H$ outside (1), the factor $H/B_2$ of (2), $H/q$, and $B_2H$ from the Fourier transform, the total scalar is $q$. Thus completing the shifts reproduces the two original short congruences, with their determinant relation, and their normalization.

### 6.5. Incomplete Eisenstein representation and short-arc discrepancy

Write $\mathcal G=\mathrm{SL}_2(\mathbb R)$, $\Gamma=\mathrm{SL}_2(\mathbb Z)$ and $\mathscr X=\mathcal G/\Gamma$. A point of $\mathscr X$ is the oriented unimodular lattice $g\mathbb Z^2$. Let $\mu$ be Haar probability on $\mathscr X$ and let $\lambda(L)$ be the Euclidean length of a shortest nonzero vector of $L$. Put $\beta=D/H$ and set $F_{\rm maj}(z)=F(z)$, where $F$ is the rational zero-mode integral in §1. For $\mathbf v=(u,w)$ with $u>0$, define
$$
\begin{aligned}
\Phi(\mathbf v)&=\sum_{j\ge1}W_2(ju)\widehat W_1(-jw),\\
\Psi_D(\mathbf v)&=\Phi(\mathbf v)-\frac{\omega(Hu/D)}{u}F_{\rm maj}(w/u),\\
F_D(L)&=\sum_{\substack{\mathbf v=(u,w)\in L_{\rm prim}\\ u>0}}\Psi_D(\mathbf v),
\qquad
g_{t,q}=\begin{pmatrix}H^{-1}&0\\tH^{-1}&H\end{pmatrix}.
\end{aligned}
\tag{6.1}
$$
Here $L_{\rm prim}$ denotes the nonzero lattice vectors that are not positive integer multiples, with multiplier greater than one, of another lattice vector. The sum is over oriented rays. The seed $\Psi_D$ is extended by zero to $u\le0$. The notation $\Phi(\mathbf v)$ in (6.1) denotes the ray sum, distinct from the scalar row weight $\Phi(r)=\widehat W_0(-r/H)$ in (1).

#### 6.5.1. Exact ray identity

Fix $z=w/u$ and set $p_z(x)=W_2(x)\widehat W_1(-zx)$. The support of $W_2$ permits replacing the sum over $j\ge1$ by the sum over all integers. Poisson summation with spacing $u$ gives
$$
\Phi(u,w)=\frac1u\sum_{n\in\mathbb Z}\widehat p_z(n/u),
\qquad
\widehat p_z(0)=\int W_2(x)\widehat W_1(-zx)\,dx
=F_{\rm maj}(z).
\tag{6.2}
$$
The last equality follows by inserting the definition of $\widehat W_1$ and interchanging the compactly supported integrals. Thus the correction in (6.1) subtracts exactly the zero frequency on each ray with factor $\omega(Hu/D)$. In particular it removes the entire zero frequency for $u\le\beta$, and gives the prescribed smooth transition for $\beta<u<5\beta/4$.

To evaluate the lattice sum at $g_{t,q}$, do Poisson summation in $m$ in the defining sum for $K$. For every integer $t$ it gives
$$
\frac{K(t)}H=\sum_{\substack{y\ge1,\ r\in\mathbb Z\\r\equiv ty\pmod q}}
W_2(y/H)\widehat W_1(-r/H).
$$
The lattice $g_{t,q}\mathbb Z^2$ consists exactly of $(y/H,r/H)$ with $r=ty+qk$, $y,k\in\mathbb Z$. Each vector with $y>0$ is a positive integer multiple of exactly one oriented primitive vector. This is the unique decomposition of $(y,k)$ by the positive integer $\gcd(y,k)$. Grouping by that vector gives the sum of $\Phi$ in (6.1). For a primitive vector $(d/H,s/H)$ that contributes to the correction, write $s=td+qk$, with $\gcd(d,k)=1$ and $d\le5D/4<q$. Hence
$$
\gcd(d,s)=\gcd(d,k)=1,\qquad j=(td-s)/q=-k,\qquad (j,d)=1.
$$
Conversely each pair in the rational series for $K_{\rm maj}$ gives such a vector. The correction there, divided by $H$, is
$$
\frac{q}{Hd}\omega(d/D)F(t-qj/d)
=\frac{\omega(Hu/D)}u F_{\rm maj}(w/u),
\qquad (u,w)=(d/H,s/H).
$$
All sums at this lattice converge absolutely by the compact $y$ support and the Schwartz bounds for the transforms. This proves the exact identification
$$
\frac{J(t)}H=F_D(g_{t,q}\mathbb Z^2).
\tag{6.3}
$$

#### 6.5.2. Haar mean, size, and spectral support

For nonnegative integers $A,B$, the support away from zero of $W_2$ gives
$$
|\widehat p_z(\xi)|\ll_{A,B}(1+|z|)^{-A}(1+|\xi|)^{-B}.
$$
Indeed the derivatives in $x$ introduce powers of $z$ that are absorbed by the decay of $\widehat W_1(-zx)$ and its derivatives on $1\le x\le2$. Integrating by parts in $x$ gives the decay in $\xi$. For $0<u\le\beta$, (6.2) and $B>1$ therefore bound $\Psi_D(u,w)$ by $O_{A,B}(u^{B-1}(1+|w/u|)^{-A})$. For $\beta<u\le2$, the defining sum has $O(1/u)$ terms, and every nonzero term has $ju\in[1,2]$. The resulting bound, including the correction, is $O_A(u^{-1}(1+|w/u|)^{-A})$. Both terms vanish for $u>2$. Since $\|(u,w)\|=u(1+(w/u)^2)^{1/2}$, increasing $A$ in these inequalities proves, for each $R>0$,
$$
|\Psi_D(\mathbf v)|\ll_R
\min(\beta^{-1},\|\mathbf v\|^{-1})(1+\|\mathbf v\|)^{-R}.
$$
The constants here are uniform for $0<\beta\le1$.

Choose a shortest primitive vector $\mathbf v_0$ in $L$ and write $\lambda=\lambda(L)$. One has $\lambda\ll1$ uniformly, for instance by applying the fundamental-domain pigeonhole argument to a disk of area greater than one. A vector not on the line of $\mathbf v_0$ has $\|\mathbf v\|\ge1/\lambda$, since the nonzero determinant with $\mathbf v_0$ is an integer. The number of lattice points in a disk of radius $X$ is $O((1+X\lambda)(1+X/\lambda))$. To see this, count the possible determinants with $\mathbf v_0$ and then count points in each determinant layer. For $X\ge\max(1,1/\lambda)$ this is $O(X^2)$, and rapid decay bounds the whole nonparallel contribution by $O(1)$, including the bounded-length range when $\lambda$ is bounded below. On the shortest line at most one of the two primitive orientations has $u>0$. The same argument with absolute values inside the sum proves
$$
\sum_{\substack{\mathbf v\in L_{\rm prim}\\u>0}}|\Psi_D(\mathbf v)|
\ll 1+\min(H/D,\lambda(L)^{-1}).
\tag{6.4}
$$

Let $N$ be the upper unipotent group and $N_\mathbb Z=N\cap\Gamma$. The stabilizer of the oriented vector $e_1$ in $\mathcal G$ is $N$, and in $\Gamma$ it is $N_\mathbb Z$. Oriented primitive integer vectors form the orbit $\Gamma e_1$, by Bézout's identity. Thus (6.1) is precisely the incomplete Eisenstein Poincaré sum
$$
F_D(g\Gamma)=\sum_{\gamma\in\Gamma/N_\mathbb Z}\Psi_D(g\gamma e_1).
$$
This is a possibly non-spherical incomplete Eisenstein series. With a convention requiring a smooth compactly supported seed on $\mathcal G/N$, it is the $L^2$ limit of the incomplete series obtained by cutting the seed off on compact subsets of $u>0$. For fixed $D/H$, (6.4) dominates the full absolute sum uniformly, so dominated convergence justifies this description.

For the unfolding, write a matrix of determinant one by its first column $\mathbf v\ne0$ and its second column $\mathbf v^\perp/\|\mathbf v\|^2+x\mathbf v$, with $\det(\mathbf v,\mathbf v^\perp)=\|\mathbf v\|^2$. Haar measure is a fixed constant times $d\mathbf v\,dx$. Left multiplication has Jacobian one in $\mathbf v$ and translates $x$ by a function of $\mathbf v$. Right multiplication by $N_\mathbb Z$ takes $x$ modulo one. Consequently unfolding the primitive sum in a Haar integral gives a constant multiple of the integral over $\mathbf v$ and the average over $x\bmod1$. In particular the expected number of primitive vectors of length at most $s$ is $O(s^2)$. If $\lambda(L)\le s$ there is such a primitive vector, so $\mu\{\lambda(L)\le s\}\ll s^2$. Integrating this estimate up to the cap $(H/D)^2$ in the square of (6.4) gives
$$
|F_D(L)|\ll 1+\min(H/D,\lambda(L)^{-1}),
\qquad
\|F_D\|_{L^2(\mu)}^2\ll\log(2H/D).
$$
For example, the contribution of the squared minimum is at most a constant plus a constant times $\int_1^{(H/D)^2}dX/X$.

The same unfolding gives $\int_{\mathscr X}F_D\,d\mu$ as a constant times $\int\Psi_D(\mathbf v)\,d\mathbf v$. The ray term is absolutely integrable before cancellation, since the integrated absolute value of its $j$th summand is $O(j^{-2})$. Its integral over $w$ vanishes term by term by $\int_{\mathbb R}\widehat W_1(-jw)\,dw=W_1(0)/j=0$. For the correction, use $w=uz$ and $\int_{\mathbb R}F_{\rm maj}(z)\,dz=\rho(0)=0$. Thus $F_D$ has Haar mean zero.

If $C$ is a cuspidal function on $\mathscr X$, unfolding the pairing with $C$ gives the same integral in $\mathbf v$ times the average of $\overline{C(g_{\mathbf v}n(x)\Gamma)}$ for $x\bmod1$, where $g_{\mathbf v}$ has first column $\mathbf v$ and $n(x)\in N$. The average is zero because inversion to $\Gamma\backslash\mathcal G$ converts it to the defining unipotent constant term of a cusp form. Absolute unfolding is justified by (6.4), which puts the full absolute sum in $L^2$, and Cauchy–Schwarz against $C$. By the full level-one spectral decomposition, the remaining subspace after removing the constants and cuspidal summands is the unitary continuous Eisenstein spectrum. The full-group decomposition in [BHMWW, §3.3 of the preprint] includes every even angular type of the automorphic sum. Odd types vanish because $-I\in\Gamma$.

#### 6.5.3. The common Hecke cover and its Haar pairing

Fix positive $b_1,b_2\asymp H$ and write $b_1=g u$, $b_2=g v$, where $g=\gcd(b_1,b_2)$ and $(u,v)=1$. Put
$$
n=uv,\qquad A=n^{-1/2}\operatorname{diag}(v,u),
\qquad \Gamma_A=\Gamma\cap A\Gamma A^{-1}.
$$
Direct matrix multiplication gives $A^{-1}g_{b_1a,q}A=g_{b_2a,q}$. In the right-quotient convention the two projections on the common cover and their Haar pairing are
$$
\begin{aligned}
p_1(x\Gamma_A)&=x\Gamma,\qquad
p_2(x\Gamma_A)=A^{-1}xA\Gamma,\\
\rho_b&=\int_{\mathcal G/\Gamma_A}
F_D\bigl(p_1(x)\bigr)\overline{F_D\bigl(p_2(x)\bigr)}\,d\mu_A(x),
\qquad b=(b_1,b_2),
\end{aligned}
\tag{6.5}
$$
where $\mu_A$ is Haar probability. Both maps are well defined by the definition of $\Gamma_A$. In fact a matrix of $\Gamma$ belongs to $\Gamma_A$ exactly when its upper-right entry is divisible by $v$ and its lower-left entry is divisible by $u$. Since $g_{b_1(a+q),q}=g_{b_1a,q}\left(\begin{smallmatrix}1&0\\ b_1&1\end{smallmatrix}\right)$ and $u\mid b_1$, the sampled points also have period $q$ on this cover. The left factor $A^{-1}$ in $p_2$ is part of the exact conjugation.

Disintegrate $\mu_A$ into uniform finite fibers over $p_1$. Define $\mathcal L_A f(y)=f(A^{-1}y)$ and let $T_A$ be the probability-normalized Hecke operator that averages $f(x\gamma A\Gamma)$ over $\gamma\in\Gamma/\Gamma_A$. With $\langle f,g\rangle=\int f\overline g\,d\mu$, this gives $\rho_b=\langle F_D,T_A\mathcal L_A F_D\rangle$. The equivariant map $x\Gamma_A\mapsto xA\Gamma$ sends Haar probability to Haar probability. Jensen's inequality on the fibers thus gives $\|T_A f\|_2\le\|f\|_2$. The operator $\mathcal L_A$ is unitary for Haar measure and commutes with the Hecke operators. It also preserves the continuous subspace, since the spectral decomposition is invariant under the group action.

Smith normal form of $\operatorname{diag}(v,u)$, with coprime $u,v$, identifies the fiber with cyclic index-$n$ sublattices, normalized by $n^{-1/2}$ to have covolume one. Each cyclic sublattice is the kernel of a surjection onto $\mathbb Z/n\mathbb Z$. The primitive pairs of residues giving these surjections are counted up to multiplication by a unit, so the degree is
$$
\psi(n)=\frac{n^2\prod_{p\mid n}(1-p^{-2})}{\varphi(n)}
=n\prod_{p\mid n}(1+p^{-1}).
$$
Let $\mathcal U_M$ denote the unnormalized operator summing over *all* index-$M$ sublattices with the same covolume normalization. The unnormalized cyclic operator is $\sum_{k^2\mid n}\mu(k)\mathcal U_{n/k^2}$. This follows by taking the content $k$ of an index-$n$ sublattice in a basis of $L$, dividing it by $k$, and applying Möbius inversion to the square-divisor relation.

To compute the multiplier of $\mathcal U_M$, start with the Eisenstein series formed from the homogeneous primitive-vector seed $\|\mathbf v\|^{-2\sigma}e^{i\ell\arg\mathbf v}$, with $\Re\sigma>1$ and even angular index $\ell$. Under inversion these are the usual angular Eisenstein series up to choice of sign of the angular index and a constant normalization. In a basis beginning with a fixed oriented primitive vector of $L$, a sublattice in which the primitive vector on that ray is $d$ times the original vector has Hermite normal form with columns $(d,0)$ and $(j,M/d)$, $0\le j<d$. There are exactly $d$ choices for each $d\mid M$. Thus the multiplier is $\sum_{d\mid M}d(d/\sqrt M)^{-2\sigma}$. By continuation to $\sigma=1/2+ir$ it is
$$
\sqrt M\sum_{d\mid M}(M/d^2)^{ir}.
\tag{6.6}
$$
This also exhibits the unit-modulus prime parameters $p^{ir},p^{-ir}$. The multiplier bound holds on every angular component of the continuous spectrum, hence by spectral decomposition on its full $L^2$ subspace. The cyclic normalization and (6.6) give there
$$
\|T_A\|\le \frac1{\psi(n)}\sum_{k^2\mid n}\frac{\sqrt n}{k}\tau(n/k^2)
\ll_\varepsilon n^{-1/2+\varepsilon}.
$$
The mean-zero and cuspidal orthogonality statements remove the other spectral components from $\rho_b$. Since $n\asymp (H/g)^2$, Cauchy–Schwarz gives
$$
|\rho_b|\ll_\varepsilon q^\varepsilon(g/H)\log(2H/D),
\qquad
\sum_{b_1,b_2\asymp H}|\rho_b|^2\ll_\varepsilon q^{1/2+\varepsilon}.
\tag{6.7}
$$
For the second estimate there are $O((H/g)^2)$ pairs with a given gcd $g$, which cancels the squared factor $(g/H)^2$. The $O(H)$ possible gcds and the logarithms give the displayed bound after adjusting $\varepsilon$. No Kim–Sarnak factor enters this Haar pairing. The discrete short arc involves a product observable on the common cover and still requires its own discrepancy estimate.

#### 6.5.4. The short-arc discrepancy

Set $Z_b(a)=F_D(g_{b_1a,q}\mathbb Z^2)\overline{F_D(g_{b_2a,q}\mathbb Z^2)}$ and define
$$
\mathcal D_b=H^{-1}\sum_a W_0(a/H)Z_b(a)-\widehat W_0(0)\rho_b.
$$
By (6.3), $J(ab)=H F_D(g_{ab,q}\mathbb Z^2)$. Substituting in the Gram sum and using $H^2=q$ gives
$$
G(b_1,b_2)=qH\bigl(\mathcal D_b+\widehat W_0(0)\rho_b\bigr).
\tag{6.8}
$$
For the same column weights on both sides, the short-arc condition is
$$
\sum_{b_1,b_2}w_{b_1}w_{b_2}|\mathcal D_b|^2
\ll_\varepsilon q^{5/6+\varepsilon}.
\tag{6.9}
$$
It is equivalent to $\mathcal T_4(1)\ll_\varepsilon q^{23/6+\varepsilon}$. In both directions use (6.8) and the triangle inequality in the indicated weighted $\ell^2$ space. The square of $qH$ is $q^3$, while the contribution of the Haar term in this norm before multiplication is $O_\varepsilon(q^{1/2+\varepsilon})$ by (6.7) and the bounded weights. In particular an unweighted discrepancy bound of the same size over the full column support implies (6.9). If one takes only the hard columns $I$ and retains the same smooth rows, the unweighted condition over $I^2$ is exactly equivalent to the corresponding mixed-window trace bound. That trace also suffices for the hard bilinear form by row contraction.

Assuming (6.9), §4.3 bounds the residual bilinear form by $Hq^{23/24+\varepsilon}=q^{35/24+\varepsilon}$. Adding the major arcs by Theorem 1(b) gives
$$
|S(q;1,\alpha,\beta)|\ll_\varepsilon
q^{\max(35/24,\;3/2-\eta)+\varepsilon}
$$
for all bounded separated coefficients. The original-kernel exponent is $35/24=3/2-1/24$ throughout $1/24\le\eta<1/4$.

The limitation of complete sampling is explicit in additive Fourier variables. By periodicity of $Z_b$ and Poisson summation of the row weight,
$$
H^{-1}\sum_a W_0(a/H)Z_b(a)
=\sum_{\ell\in\mathbb Z}\widehat W_0(\ell/H)
\left(\frac1q\sum_{a\bmod q}Z_b(a)e_q(\ell a)\right).
\tag{6.10}
$$
The zero frequency already has the required square budget. Define $\widehat Z_b(0)=q^{-1}\sum_{a\bmod q}Z_b(a)$. For $z=b_2/b_1$ use (6.3), $H^2=q$, and the permutation $t=b_1a$ to get
$$
\widehat Z_b(0)=q^{-2}\left(p_z+|J(0)|^2\right),\qquad
p_z=\sum_{t\in\mathbb F_q^\times}J(t)\overline{J(zt)} .
$$
The principal term of the weighted trace average in (4.6) is exactly $|U_0(\chi_0)|^2/N^2$ times $\sum_{b_1,b_2}w_{b_1}w_{b_2}|p_z|^2$. Since $W_0\ge1$ on the hard window and has fixed compact support, $U_0(\chi_0)\asymp H$. Thus (4.8) with $\kappa=1/6$ bounds that unscaled square sum by $O_\varepsilon(q^{29/6+\varepsilon})$. The same argument applies to hard column weights with the same smooth rows. Also $\lambda(0)=1\le D$ for large $q$, so (2.5) makes the term from $J(0)$ negligible in the weighted square sum. Consequently
$$
\sum_{b_1,b_2}w_{b_1}w_{b_2}|\widehat Z_b(0)|^2
\ll_\varepsilon q^{5/6+\varepsilon}.
$$
Let $\mathcal R_b$ be the sum in (6.10) restricted to integers $\ell\ne0$. Then $\mathcal D_b=\mathcal R_b+\widehat W_0(0)(\widehat Z_b(0)-\rho_b)$. By the zero-frequency bound and (6.7), the weighted $\ell^2$ triangle inequality in both directions makes (6.9) equivalent to
$$
\sum_{b_1,b_2}w_{b_1}w_{b_2}|\mathcal R_b|^2
\ll_\varepsilon q^{5/6+\varepsilon}.
$$
The terms $\ell\ne0$ divisible by $q$ repeat the complete average with rapidly decaying multipliers $\widehat W_0(\ell/H)$ and can also be discarded at this precision.

Under the map $x\Gamma\mapsto\Gamma(x^{-1}\cdot i)$ to the modular curve, $g_{t,q}$ projects to the class of $(t+i)/q$, by the inversion matrix in $\Gamma$. Thus the projected full pair agrees, after reindexing by $b_1a$, with the setting of [BM, Theorem 1.1]. That theorem concerns complete residue sampling on the modular curves under its lattice-height hypothesis. Remark 1.2 of [BM] formulates the Weyl sum for a fixed compactly supported test. The open bound for $\mathcal R_b$ needs effective joint control of additive modes out to the scale $q/H=H$, for a directional and $q$-dependent test on the full lattice space and summed in square mean over column pairs. For a hard column set of size $\asymp H$ this is an average squared discrepancy of order $q^{-1/6+\varepsilon}$.

### 6.6. Conditional Criterion and Open Problem

Let $0<\theta<1/2-2\eta$ and define $E(b_1,b_2)=\sum_r\Phi(r)A_{b_1,b_2}(r)$ with the true $f_D$ of (1). The following estimate, for some fixed $\Delta>0$, is open in this work:
$$
 \sum_{\lambda(b_2/b_1)>q^\theta} w_{b_1}w_{b_2}
           |E(b_1,b_2)|^2
 \ll_\varepsilon q^{3-\Delta+\varepsilon}.
 \tag{4}
$$
If (4) holds, its contribution to the fourth trace is $O_\varepsilon(q^{4-\Delta+\varepsilon})$, since $G=HE$. Section 6.3 handles the complementary column ratios. Thus the full trace has saving $\Delta_{\rm eff}=\min(\Delta,1/2-\theta-2\eta)$ and the original fixed-twist bilinear sum, for all bounded separated coefficients, is
$$
 \ll_\varepsilon q^{3/2-\min(\eta,\Delta_{\rm eff}/4)+\varepsilon}.
$$
In this implication the operator estimate applies to the stripped matrix, and the main-arc contribution is bounded by its entrywise $\ell^1$ norm. More generally, a full-trace saving $\Delta$ directly gives the saving $\min(\eta,\Delta/4)$. The extra minimum above accounts for the sector split in (4).

To quantify the unresolved cancellation, a constant-in-$r$ component of $A_{b_1,b_2}(r)$ vanishes against $\Phi$, by Poisson and the support of $W_0$. Even a hypothetical pointwise square-root error $O_\varepsilon(q^{1/2+\varepsilon})$ in that correlation would, on taking absolute values over the $Hq^\varepsilon$ effective $r$'s, give $E=O_\varepsilon(q^{1+\varepsilon})$. There are $O(q)$ column pairs. This leads exactly to $q^{3+\varepsilon}$ on the left of (4), or $q^{4+\varepsilon}$ in the trace. The simultaneous almost-all-twists theorem does not specify whether $h=1$ belongs to its exceptional set.

The lattice formulation in §6.5 characterizes the target $\mathcal T_4(1)\ll_\varepsilon q^{23/6+\varepsilon}$ by (6.9), with matching column weights and with no choice of $\theta$. The reference Haar term in (6.8) contributes at most $O_\varepsilon(q^{7/2+\varepsilon})$ to the trace budget. For the shifted-divisor route (4), the high- and low-ratio trace budgets reach the same target when
$$
\Delta\ge 1/6,\qquad \theta+2\eta\le 1/3.
$$
In this route a positive $\theta$ requires $\eta<1/6$. For either route, the bound $q^{35/24+\varepsilon}$ for the original kernel requires $\eta\ge1/24$ in the present major-arc estimate. For example, $\eta=1/16$ is admissible in both routes. In (4) one can then choose $0<\theta\le5/24$, including $\theta=1/8$, with $\Delta\ge1/6$. Both (4) and (6.9) remain open.

## 7. Numerical checks and relation to earlier work

### 7.1. Experiment design

This section uses the hard interval $I$ and the standard bump $W$ from Theorem 2, with $W_1=W_2=W$. The sample consists of all 1,204 primes in $[100,10000]$, with $q=25601$ evaluated separately. Each calculation uses three matrices.

1. $K(ab)$, the original kernel.
2. $K(ab)\mathbf1_{\{|K(ab)|\le2q^{0.6}\}}$, the hard amplitude cutoff.
3. $J(ab)$, the analytic subtraction from §1 with $D=q^{0.4}$, hence $\eta=1/10$.

For the third matrix, use $\omega(x)=s(5-4x)$, where $s(x)=0$ for $x\le0$, $s(x)=1$ for $x\ge1$, and
$$
s(x)=\left(1+\exp\left(\frac1x-\frac1{1-x}\right)\right)^{-1}
\quad(0<x<1).
$$
For each denominator, enumerate integers $r$ with $(d,r)=1$, $|r|\le20d$, and add $(q/d)\omega(d/D)F(r/d)$ to residue $r\bar d\bmod q$. This implements the periodized zero-mode series up to its specified numerical cutoff. Tensor Gauss–Legendre quadrature was used for $F$. Across all 33,201 nonnegative frequency entries $r/d$ in the numerical table ($1\le d\le73$, $0\le r\le20d$, $(d,r)=1$), the maximum absolute difference between 84 and 120 nodes per axis was about $2.0373\times10^{-14}$. For $q\in\{101,1009,5003,9973,25601\}$, reducing the cutoff from 20 to 12 altered the computed field kernel by at most about $5.8497\times10^{-4}$ in sup norm. Both diagnostics are reproduced in §7.3 and use floating-point arithmetic. The separate interval enclosure in §3 supplies the certified lower bound for $\Re F(2)$.

For a matrix $X$, put $A=X^*X$. Regress the natural logarithms of $\sum_b|A_{bb}|^2$, $\sum_{b_1\ne b_2}|A_{b_1b_2}|^2$, and their sum on $\log q$, with an intercept and equal weights per prime. Primes at $q=25601$ are excluded from the regressions.

### 7.2. Results

| Prime window | Matrix | Diagonal slope | Off-diagonal slope | Total slope |
|---|---|---:|---:|---:|
| $100$–$10000$ (1,204) | Raw | 3.658 | 3.692 | 3.675 |
| | Hard cutoff | 3.538 | 3.583 | 3.561 |
| | Analytic subtraction | 3.515 | 3.555 | 3.534 |
| $1000$–$10000$ (1,061) | Raw | 3.669 | 3.692 | 3.681 |
| | Hard cutoff | 3.464 | 3.507 | 3.486 |
| | Analytic subtraction | 3.522 | 3.547 | 3.535 |

The hard-cutoff operator norm at $q=25601$ is approximately $1.403q^{3/4}$.

| Matrix | Diagonal trace / $q^{7/2}$ | Off-diagonal trace / $q^{7/2}$ | Operator norm / $q^{3/4}$ | Schatten-4 norm / $q^{7/8}$ |
|---|---:|---:|---:|---:|
| Raw | 0.347 | 0.304 | 1.886 | 0.898 |
| Hard cutoff | 0.174 | 0.191 | 1.403 | 0.777 |
| Analytic subtraction | 0.099 | 0.104 | 1.162 | 0.672 |

The largest raw entry at this prime occurs at $a=228,\ b=262$. Its residue is $t=8534$, with $3t-q=1$. The entry has modulus approximately $0.081095q$, and its fourth power accounts for about $1.06\%$ of the raw fourth moment. This illustrates how a finite-window slope below $4$ can coexist with the rigorous raw $q^4$ subsequence. The residual slopes describe a finite range and provide no asymptotic estimate for the open fixed-point problem.

### 7.3. Reproduction code

The following Python program computes the tables and diagnostics without input or output files. It uses NumPy, SciPy, and SymPy. Signed modular products are reduced before the FFT, and the nonnegative trace pieces are computed separately.

~~~python
import math
import numpy as np
from scipy.special import roots_legendre
from sympy import isprime, primerange

def bump(x):
    z = 2*x - 3
    w = np.zeros_like(z, dtype=float)
    keep = np.abs(z) < 1
    w[keep] = np.exp(1 - 1/(1-z[keep]**2))
    return w

def omega(x):
    u = 5 - 4*x
    if u <= 0:
        return 0.0
    if u >= 1:
        return 1.0
    return 1/(1 + math.exp(min(700.0, 1/u - 1/(1-u))))

def F_batch(freq, order=84):
    x, quadrature = roots_legendre(order)
    u = (x+3)/2
    w = quadrature*bump(u)/2
    phase = (2j*np.pi*np.outer(u, u)).ravel()
    weights = np.outer(w, w).ravel()
    result = np.empty(len(freq), dtype=complex)
    for start in range(0, len(freq), 96):
        chunk = slice(start, start+96)
        result[chunk] = np.exp(freq[chunk, None]*phase) @ weights
    return result

primes = list(map(int, primerange(100, 10001)))
extra = 25601
assert len(primes) == 1204 and isprime(extra)
d_max = math.ceil(1.25*extra**0.4)
pairs = [(d, r) for d in range(1, d_max+1)
         for r in range(20*d+1) if math.gcd(d, r) == 1]
freq = np.array([r/d for d, r in pairs])
values84 = F_batch(freq)
values120 = F_batch(freq, order=120)
assert len(pairs) == 33201
print("quadrature", len(pairs), np.max(np.abs(values84-values120)))
arc_table = {d: [] for d in range(1, d_max+1)}
for (d, r), value in zip(pairs, values84):
    arc_table[d].append((r, value))
    if r:
        arc_table[d].append((-r, value.conjugate()))
for d, entries in arc_table.items():
    arc_table[d] = (np.array([r for r, _ in entries], dtype=np.int64),
                    np.array([v for _, v in entries], dtype=complex))

def major_kernel(q, cutoff=20):
    D = q**0.4
    major = np.zeros(q, dtype=complex)
    for d in range(1, math.ceil(1.25*D)):
        r, value = arc_table[d]
        keep = np.abs(r) <= cutoff*d
        residues = (r[keep]*pow(d, -1, q)) % q
        np.add.at(major, residues, (q/d)*omega(d/D)*value[keep])
    return major

tail_primes = (101, 1009, 5003, 9973, 25601)
print("cutoff", tail_primes,
      max(np.max(np.abs(major_kernel(q)-major_kernel(q, cutoff=12)))
          for q in tail_primes))

def traces(X):
    gram = X.conj().T @ X
    diag = np.diag(gram)
    off = gram - np.diag(diag)
    d = np.sum(np.abs(diag)**2)
    o = np.sum(np.abs(off)**2)
    return np.array([d, o, d+o])

def matrices(q):
    H = math.sqrt(q)
    I = np.arange(math.ceil(H), math.ceil(2*H), dtype=np.int64)
    residues = np.outer(I, I) % q
    w = bump(I/H)
    density = np.bincount(residues.ravel(), np.outer(w, w).ravel(),
                          minlength=q)
    K = q*np.fft.ifft(density)
    raw = K[residues]
    hard = np.where(np.abs(raw) <= 2*q**0.6, raw, 0)
    return raw, hard, (K-major_kernel(q))[residues]

data = {q: np.array([traces(X) for X in matrices(q)]) for q in primes}
for lower in (100, 1000):
    window = [q for q in primes if q >= lower]
    values = np.array([data[q] for q in window]).reshape(len(window), 9)
    slopes = np.polyfit(np.log(window), np.log(values), 1)[0]
    print(lower, len(window), slopes.reshape(3, 3))
at_extra = matrices(extra)
for X in at_extra:
    moments = traces(X)
    print(moments[:2]/extra**3.5,
          np.linalg.svd(X, compute_uv=False)[0]/extra**0.75,
          moments[2]**0.25/extra**0.875)
raw = at_extra[0]
i, j = np.unravel_index(np.abs(raw).argmax(), raw.shape)
i0 = math.ceil(math.sqrt(extra))
a, b = i0 + int(i), i0 + int(j)
print("peak", a, b, a*b % extra, abs(raw[i,j])/extra,
      abs(raw[i,j])**4/traces(raw)[2])
~~~

### 7.4. Relation to the literature

Koukoulopoulos [Kou] supplies the shifted-prime subsequence for the raw fixed-point spike. The averaged raw spike follows from the rational zero-mode calculation. Petrow–Young [PY] supplies a uniform short-character input for the averaged upper bound. The weighted lattice count (5) and the ratio multiplicity truncation turn this input into a simultaneous matrix estimate.

The divisor-correlation and Kloosterman-fraction papers in §6 provide comparison theorems with concrete length and conductor constraints. [BFKMM, Theorem 3.2] also assumes a homogeneous congruence. The direct [Pas, Corollary 4.5] comparison uses $X=1$ and is confined to the favorable gcd and frequency block specified in §6.4. These substitutions leave (4) open. The principal bilinear theorems of [FKMS] concern fixed trace kernels under monodromy hypotheses. Their §11.12 discusses separate arguments for selected rank-one phases. A double Poisson expansion here has a growing collection of reciprocal rank-one terms. A theorem for each term would still have to be combined with cancellation in the frequency collection. The unipotent mixing theorem of [BM] treats joint equidistribution of Hecke or horocycle points. Section 6.5.4 controls the complete additive zero frequency unconditionally. The signed mean square of the remaining short-arc frequencies is the open part of (6.9).

## Appendix A. Lean 4.36.0 finite-certificate blueprint

**Proposed module.** `FareyGoldbach/MajorArcSchatten4.lean`, inside the existing Lean package. The target repository pins Lean `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`. The blueprint gives exact finite contracts and a Lean-checked arithmetic excerpt. It does not claim a machine-checked formalization of the analytic theorems. The module names in the table below are proposed declarations, not existing Mathlib API names.

### A.1. Finite contracts

Use finite row and column types with nonnegative weights. Define the squared Frobenius norm as a sum of squared complex moduli and define the fourth Schatten moment as the squared Frobenius norm of the Gram matrix. The finite proofs can use this definition throughout, so they do not require a singular-value API.

| Proposed declaration | Contract and proof primitives |
|---|---|
| `gram_fourth_eq` | For $M$ over $\mathbb C$, identify $\operatorname{Tr}((M^*M)^2)$ with $\sum_{i,j}\lvert (M^*M)_{ij}\rvert ^2$. Use conjugate symmetry of $M^*M$, the definition of matrix multiplication, and finite-sum reindexing. |
| `bilinear_fourth_le` | Prove $\lvert x^*My\rvert ^4\le \lVert x\rVert _2^4\lVert y\rVert _2^4 T_4(M)$. Apply Cauchy–Schwarz to $x^*(My)$ and then to the $(i,j)$-sum for $y^*M^*My$, using $\sum_{i,j}\lvert y_i\rvert ^2\lvert y_j\rvert ^2=\lVert y\rVert _2^4$. Use $\bar x$ in place of $x$ if the input has transpose instead of adjoint. |
| `reduced_center_unique` | For a prime $q$, a common integer $t$, $1\le d,d'<q$, and reduced numerators $h,h'\in\mathbb Z$, put $s=dt-qh$ and $s'=d't-qh'$. If $\lvert ds'-d's\rvert<q$, then $(d,h,s)=(d',h',s')$. The determinant is a multiple of $q$, and a reduced fraction with positive denominator has a unique numerator and denominator. Bounds $d,d'\le U$ and $\lvert s\rvert,\lvert s'\rvert\le R$ with $2UR<q$ suffice. |
| `ramanujan_mobius_rearrange` | Assume $n\ge1$ and finitely supported weights $a_d$ on positive integers. Expand $c_d(n)$ by Möbius inversion and use finite additive orthogonality to get $c_d(n)=\sum_{m\mid(d,n)}m\mu(d/m)$. Reindex $d=m\ell$ to obtain $\sum_d(a_d/d)c_d(n)=\sum_{m\mid n}\sum_{\ell\ge1}a_{m\ell}\mu(\ell)/\ell$. |
| `local_divisor_coeff` | Given the sample identity (2.8) for every residue $0\le u<q$, take $a_d=\omega(d/D)$ and use the vanishing of $\rho$ off $[1,4]$ so only $n=u+jq\in[q,4q]$ contribute. Apply the preceding identity and finite orthogonality to the transform of the finitely supported product weight for $K$. Subtract the two coefficients to obtain (2.9) for every $u$. |
| `major_minor_bilinear_le` | Assume $q>1$, $H>0$, $H^2=q$, hard index subsets $A_0,B_0$ of cardinalities at most $C_AH,C_BH$, and row and column weights nonnegative on the full sets and at least $1$ on the hard subsets. For the matrix $M_h$ with entries $\sqrt{w_a}J(hab)\sqrt{w_b}$, the diagonal factors $\mathbf1_{A_0}(a)/\sqrt{w_a}$ and $\mathbf1_{B_0}(b)/\sqrt{w_b}$, set to zero outside their subsets, are contractions and give exactly the hard residual on restriction. For $\lvert\alpha_a\rvert,\lvert\beta_b\rvert\le1$, take as inputs $\sum_{a\in A_0,b\in B_0}\lvert K_{\rm maj}(hab)\rvert\le C_M q^{3/2-\eta}$ and $T_4(M_h)\le C_Tq^{4-\Delta}$. The bound is $C_Mq^{3/2-\eta}+(C_AC_B)^{1/2}C_T^{1/4}q^{3/2-\Delta/4}$. For a residue-class bound as in (2.7), separately assume $h$ is a unit and supply the maximum product multiplicity on $A_0\times B_0$ before deriving the matrix budget. |
| `twist_parseval` | For a prime $q$, $N=q-1>0$, row and column maps into $(\mathbb Z/q\mathbb Z)^\times$, and $z=b_2/b_1$, define $P_z,f_z,U_0$ as in §4 with unnormalized transforms. For every column pair, expand $G_h=N^{-1}\sum_\chi\chi(h)\chi(b_1)U_0(\chi)f_z(\chi)$. Unit-group orthogonality under uniform probability and $\lvert\chi(b_1)\rvert=1$ give (4.6) with factor $N^{-2}$. Ordinary Parseval gives $\sum_\chi\lvert f_z(\chi)\rvert^2=N\sum_{t\ne0}\lvert P_z(t)\rvert^2$. |
| `markov_card_le` | For a finite nonempty twist set $X$, $f\ge0$, and $L>0$, prove $L\#\{x:f(x)>L\}\le\sum_X f$. When $X$ is the unit group and $f=T_4$, the $23/6$ average and $4-4\delta$ threshold give the count exponent $5/6+4\delta$. To get relative density one, take $0<\varepsilon<1/6-4\delta$. The exceptional set depends only on $T_4$. |
| `trace_rank_floor` | For nonempty finite column and twist sets $B,X$, prove $\sum_{h\in X}T_4(M_h)/\#X\ge(\sum_{h\in X}\lVert M_h\rVert_F^2/\#X)^2/\#B$. Apply Cauchy–Schwarz to the squared column norms, then again across $X$. With $\#B\le C_BH$, $H^2=q$, and mean squared Frobenius norm $\gg q^2\log q$, the exponent is $4-1/2=7/2$ and the logarithm squares. |
| `quadratic_model_transform` | On `ZMod q`, given $q$ prime and the quadratic character with its zero extension, prove the shifted additive-transform identity $K_*(t)=e_q(t)\overline{\chi(t)}\tau(\chi)$ for $t\ne0$. Prove the Gauss modulus from finite orthogonality and the substitution $u=tv$. Treat the additive zero residue separately. |
| `quadratic_model_incidence` | Expand both factors of $C_*$. Use $\sum_u\chi(u-\alpha)\chi(u-\beta)=q-1$ if $\alpha=\beta$, and $-1$ otherwise. In the latter case the bijection $u\mapsto(u-\alpha)/(u-\beta)$, summed outside $u=\beta$, reduces the assertion to the zero sum of a nontrivial character. This proves the exceptional $r=b_1-b_2$ identity in §6. |
| `quadratic_model_fourth_lower` | On a fixed short initial subinterval of $I$, use the separated character signs and the bound $\Re e_q(ab)\ge1/2$, with an overall unit phase if needed. The latter can be derived from the elementary real cosine inequality by $ab/q\in[1,1.01^2]$. Apply `bilinear_fourth_le` in reverse to the resulting lower bound. The argument uses finite character sums and elementary inequalities. |
| `fiber_poisson_scale_ratio` | For positive parameters with $U=B_1/g,\ V=B_2/g,\ A_\nu=V/Y_1$, prove the exact simplification $(\lvert s\rvert /g)A_\nu/(UV)=\lvert s\rvert /(B_1Y_1)$ by cancellation. The outer exponents $\lvert s\rvert \asymp q^{3/2}$ and $B_1Y_1\asymp q^{3/2}$ therefore yield exponent zero. The identity is independent of the Poisson proof. |
| `fixed_criterion_reduction` | For a prime $q$, positive $H$ with $H^2=q$, and every column pair with nonnegative column weights, suppose $G=HE$. With $0<\theta<1/2-2\eta$, take (4) as an explicit hypothesis on the weighted square sum of $E$ at heights $>q^\theta$ and the low-sector trace bound as a separate hypothesis at heights $\le q^\theta$. Multiplication by $H^2=q$ gives the high-sector trace bound. Add the two sector budgets and apply `major_minor_bilinear_le` with $\Delta_{\rm eff}$ from §6.6. |
| `d3_lattice_coordinates` | For $H>0$ and $H^2=q$, show that $g_{t,q}(d,k)^{\mathsf T}$ has coordinates $(d/H,(td+qk)/H)$. On integer pairs with $d>0$, prove the bijection given by positive gcd extraction and verify $\gcd(d,td+qk)=\gcd(d,k)$ when $\gcd(d,q)=1$. This is the finite ray and rational-center reindexing in (6.3). |
| `d3_cover_conjugacy` | Prove $A^{-1}g_{b_1a,q}A=g_{b_2a,q}$ from $b_1=gu$, $b_2=gv$ and the diagonal ratio $v/u$. Verify the two divisibility conditions for $\Gamma_A$ and the lattice-coordinate translation at $a+q$. Haar projection and unfolding are separate analytic interfaces. |
| `d3_cyclic_count` | Use integer Smith and Hermite normal forms for the finite Hecke fibers. Count the $d$ index-$M$ sublattices with first ray intersection $d\mathbb Z e_1$ for $d\mid M$. Separate sublattices by their integer content and use finite Möbius inversion over square divisors. |
| `d3_gcd_budget` | Group column pairs by $g=\gcd(b_1,b_2)$. Verify $\sum_{1\le g\le R}(H/g)^2(g/H)^2=R$ for positive $H$ and integer $R\ge0$. Taking $R=O(H)$, a supplied bound for $\lvert\rho_b\rvert$ with factor $g/H$ then costs $H$ in its squared sum, apart from the explicit logarithm and epsilon factors. |
| `d3_sample_gram` | Assume $H>0$, $H^2=q$, finite integer row and column sets, and for every row integer $a$ and column integer $b$ the equality $J(ab)=HF_D(g_{ab,q}\mathbb Z^2)$ at the sample (6.3). Use the real nonnegative row weight $w_a=W_0(a/H)$ and define $\mathcal D_b$ for every column pair with the given scalars $\rho_b$ and $\widehat W_0(0)$ as in §6.5.4. Expanding the finite Gram sum gives (6.8) pointwise. |
| `d3_discrepancy_to_trace` | Given the pointwise Gram identity and the independent weighted Haar square budget in A.3, use the weighted $\ell^2$ triangle inequality in both directions with the same nonnegative column weights. Then $(qH)^2=q^3$, and the explicit hypothesis (6.9) gives trace exponent $23/6$. The corresponding bound for the original bilinear form follows with $1/24\le\eta<1/4$ by `major_minor_bilinear_le`. |

The finite additive and multiplicative orthogonality identities can be shared across these contracts. In the normalized average of §4, the finite Parseval factor is $(q-1)^{-2}$. Passing to the squared norm of the unit-group function returns one factor of $q-1$.

### A.2. Exponent ledger

The following arithmetic is over $\mathbb Q$. The Weyl and GRH exponents refer to a *supplied* short-character exponent $\kappa$, with choices $1/6$ and $0$. The nonprincipal exponent is $4-1+(1/2+2\kappa)=7/2+2\kappa$. The principal ratio cutoff exponent is $1/2-2\kappa$. Its low and high contributions have exponents $3+4\kappa+(1/2-2\kappa)$ and $4-(1/2-2\kappa)$, respectively. Both are $7/2+2\kappa$. This yields $23/6$ and $7/2$, with unconditional saving $4-23/6=1/6$ in the averaged trace and threshold $1/24$ after the fourth root. For D3, the gcd multiplicity cancels the square of the Haar factor $g/H$ for each $g$, leaving a total of size $H$. The squared Gram normalization adds $3$ to the discrepancy exponent $5/6$ and to the Haar square-sum exponent $1/2$. The trace exponent $23/6$ then yields $35/24$ in the bilinear form.

~~~lean
import Mathlib

namespace FareyGoldbach.MajorArcSchatten4

open scoped BigOperators

theorem principal_balance (kappa : ℚ) :
    3 + 4 * kappa + (1/2 - 2 * kappa) = 7/2 + 2 * kappa ∧
    4 - (1/2 - 2 * kappa) = 7/2 + 2 * kappa := by
  constructor <;> ring

theorem weyl_trace_exponent : (7/2 : ℚ) + 2 * (1/6) = 23/6 := by
  norm_num

theorem coefficient_threshold : (4 - 23/6 : ℚ) / 4 = 1/24 := by
  norm_num

theorem exception_exponent (δ : ℚ) :
    1 + 23/6 - (4 - 4 * δ) = 5/6 + 4 * δ := by
  ring

theorem exception_sublinear (δ : ℚ) (h : δ < 1/24) :
    5/6 + 4 * δ < 1 := by
  linarith

theorem grh_trace_exponent : (7/2 : ℚ) + 2 * 0 = 7/2 := by
  norm_num

theorem rank_lower_exponent : (2 : ℚ) * 2 - 1/2 = 7/2 := by
  norm_num

theorem fiber_ratio_exponent (l₁ l₂ g : ℚ) :
    (3/2 - g) + (l₁ + l₂ - 1/2 - g)
      - ((1/2 + l₁ - g) + (1/2 + l₂ - g)) = 0 := by
  ring

theorem fiber_ratio_identity (s B₁ B₂ g Y₁ : ℚ)
    (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hg : g ≠ 0) (hY₁ : Y₁ ≠ 0) :
    (|s| / g) * ((B₂ / g) / Y₁) / ((B₁ / g) * (B₂ / g))
      = |s| / (B₁ * Y₁) := by
  field_simp

theorem high_sector_exponent (Δ : ℚ) :
    1 + (3 - Δ) = 4 - Δ := by
  ring

theorem low_sector_gap (η θ : ℚ) :
    4 - (7/2 + θ + 2 * η) = 1/2 - θ - 2 * η := by
  ring

theorem schatten_cut_exponent (Δ : ℚ) :
    1/2 + (4 - Δ)/4 = 3/2 - Δ/4 := by
  ring

theorem d3_lattice_second_coordinate (H t d k : ℚ) (hH : H ≠ 0) :
    (t / H) * d + H * k = (t * d + H ^ 2 * k) / H := by
  field_simp

theorem d3_hecke_lower_left (H g u v a : ℚ) (hH : H ≠ 0) (hu : u ≠ 0) :
    ((g * u * a) / H) * (v / u) = (g * v * a) / H := by
  field_simp

theorem d3_gcd_count_cancellation (H g : ℚ) (hH : H ≠ 0) (hg : g ≠ 0) :
    (H / g)^2 * (g / H)^2 = 1 := by
  field_simp

theorem d3_gcd_sum (H : ℚ) (R : ℕ) (hH : H ≠ 0) :
    (∑ i ∈ Finset.range R,
      (H / ((i : ℚ) + 1))^2 * (((i : ℚ) + 1) / H)^2) = (R : ℚ) := by
  calc
    _ = ∑ i ∈ Finset.range R, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact d3_gcd_count_cancellation H ((i : ℚ) + 1) hH (by positivity)
    _ = (R : ℚ) := by simp

theorem d3_gram_square (q H : ℚ) (h : H ^ 2 = q) :
    (q * H)^2 = q^3 := by
  calc
    (q * H)^2 = q^2 * H^2 := by ring
    _ = q^3 := by
      rw [h]
      ring

theorem d3_discrepancy_exponent : (3 : ℚ) + 5/6 = 23/6 := by
  norm_num

theorem d3_haar_trace_exponent : (3 : ℚ) + 1/2 = 7/2 := by
  norm_num

theorem d3_fixed_cut_exponent : (1/2 : ℚ) + (23/6)/4 = 35/24 := by
  norm_num

theorem d3_major_handoff (η : ℚ) (h : 1/24 ≤ η) :
    3/2 - η ≤ 35/24 := by
  linarith

end FareyGoldbach.MajorArcSchatten4
~~~

### A.3. Analytic interfaces and review gates

The finite module can be implemented without adding conjectures to the Lean environment. Analytic results should enter as explicit arguments to conditional interface lemmas, carrying the exact normalization and dependency of each bound. This makes the finite consequence checkable even when the upstream estimate is outside the scope of the module.

| Analytic input | Boundary of the finite certificate |
|---|---|
| Smooth one- and two-dimensional Poisson summation, Schwartz estimates, uniform integration by parts and the lattice layers | Supply the main-arc identity, the pointwise cap and inverse-height estimates from §2. Supply (2.8) for each residue $u$ as the Poisson input to `local_divisor_coeff`. The finite module proves the reduced-center uniqueness and the Ramanujan–Möbius reindexing. |
| Koukoulopoulos [Kou, Theorem 1.6] | Supply the shifted-prime sequence. The factor-range checks and the implication from one matrix entry to the trace lower bound are finite. The interval computation of $F(2)$ has its own certificate in §3. |
| Petrow–Young [PY, Theorem 1.1], short-character Mellin inversion and lattice counting | Supply the separate hypotheses for `twist_moment_bound` below. Finite Parseval and the multiplicity split then give the two moment budgets. |
| Dirichlet GRH | Use it only in the conditional proof of the $\kappa=0$ short-character bound. The finite derivation of the exponent $7/2$ and the Jensen comparison can be verified independently. |
| One-dimensional ray Poisson summation and incomplete Eisenstein unfolding | Supply (6.2), (6.3) for every integer sample argument $t$, the absolute lattice bounds and the vanishing of the mean and cusp projections. The finite module verifies the oriented rays, the substitutions $t=ab$, and the Gram identity separately. |
| Level-one spectral decomposition and normalized Haar pairing on the common cover | Use the pairing (6.5). Supply the continuous-subspace interpretation of (6.6) and the analytic estimate for every $\rho_b$. The finite gcd aggregation gives (6.7) and hence the independent weighted Haar input below. |
| Row Poisson sampling in (6.10) | Supply the absolute convergence and the sample equality for every column pair. The finite residue permutation gives the zero-mode identity. With the principal budget from (4.8) and the negligible value at $J(0)$ from (2.5), the zero mode and Haar term already meet the scale in (6.9). |
| The signed shifted-divisor condition (4) and short-arc discrepancy condition (6.9) | Pass each as a distinct explicit hypothesis as specified below. The unconditional twist average has its own quantifier over the unit-group twist set. |

**Average-moment inputs.** For `twist_moment_bound` use $q$ prime, $H^2=q$, the unit-group transforms of A.1, bounded nonnegative weights, and $0\le\kappa<1/4$. For each $\varepsilon>0$, uniformly in sufficiently large $q$, accept the following as separate hypotheses with independent constants.

- The two bounds (4.1), $\sum_{t\ne0}|J(t)|^2\ll_\varepsilon q^{2+\varepsilon}$ and $\sum_\chi|c(\chi)|^2\ll_\varepsilon q^{3+\varepsilon}$, and (4.4), $\max_\chi|c(\chi)|\ll_\varepsilon q^{1+2\kappa+\varepsilon}$.
- For every unit ratio $z$, the pointwise part of (4.5), $m(z)\ll 1+H/\lambda(z)$. Independently supply its tail part $\sum_{m(z)>L}m(z)\ll q/L$ for every real $L\ge L_0$, with fixed $L_0$. The split itself uses the tail.
- The joint bound (5), $\sum_z m(z)\sum_{t\ne0}|P_z(t)|^2\ll_\varepsilon q^{4+\varepsilon}$.
- The principal row bound $|U_0(\chi_0)|\ll H$ and the nonprincipal bound $|U_0(\chi)|\ll_\varepsilon H^{1/2}q^{\kappa+\varepsilon}$ for every $\chi\ne\chi_0$.

The output bounds the principal and nonprincipal contributions to $N^{-1}\sum_{h\in\mathbb F_q^\times}\mathcal T_4(h)$ separately by $O_\varepsilon(q^{7/2+2\kappa+\varepsilon})$. Apply (4.6), ordinary Parseval, and $p_z=N^{-1}\sum_\chi |c(\chi)|^2\overline{\chi(z)}$. The principal split uses $L=q^{1/2-2\kappa}\ge L_0$ for sufficiently large $q$. Assign smaller epsilon losses to the supplied bounds when they are multiplied.

**Fixed-twist inputs.** Fix the cutoffs and parameters. For each $\varepsilon>0$ the following estimates use constants independent of $q$. For (4), supply $G=HE$ for every column pair, the low-sector trace bound $O_\varepsilon(q^{7/2+\theta+2\eta+\varepsilon})$, and as a separate hypothesis
$$
\sum_{\lambda(b_2/b_1)>q^\theta}w_{b_1}w_{b_2}|E(b_1,b_2)|^2
\le C_{4,\varepsilon}q^{3-\Delta+\varepsilon}.
$$
Use the same nonnegative column weights in the low sector, the high sector and the trace. Pass this hypothesis to `fixed_criterion_reduction`.

For (6.9), supply (6.3) at every integer product $ab$ in the chosen row and column sets, and use the definitions of $\mathcal D_b$ and $c_0=\widehat W_0(0)$ in §6.5.4. Write $\|Y\|_w^2=\sum_{b_1,b_2}w_{b_1}w_{b_2}|Y_{b_1,b_2}|^2$ with the same nonnegative column weights throughout. The independent Haar hypothesis from (6.7) is $\|\rho\|_w^2\le C_{\mathrm{Haar},\varepsilon}q^{1/2+\varepsilon}$. Take (6.9) as an explicit additional parameter $\|\mathcal D\|_w^2\le C_{6.9,\varepsilon}q^{5/6+\varepsilon}$. By (6.8) and $(qH)^2=q^3$ the finite implications are
$$
\begin{aligned}
\mathcal T_4(1)&\le
2q^3\left(\|\mathcal D\|_w^2+|c_0|^2 C_{\mathrm{Haar},\varepsilon}q^{1/2+\varepsilon}\right),\\
\|\mathcal D\|_w^2&\le
2q^{-3}\mathcal T_4(1)+2|c_0|^2 C_{\mathrm{Haar},\varepsilon}q^{1/2+\varepsilon}.
\end{aligned}
$$
These are the two directions in `d3_discrepancy_to_trace`. This interface needs no height cutoff $\theta$. In either interface the matrix major-arc input of A.1 is applied after the trace estimate.

Acceptance for an implemented module means compiling the declarations against the pinned toolchain and checking `#print axioms` on each exported proof. The finite declarations should depend on at most the standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx` or custom analytic axioms. The conditional theorem must keep its open hypothesis in the theorem statement. See the official Lean validation guide [Lean].

## References

- **[BC]** S. Bettin and V. Chandee, *Trilinear forms with Kloosterman fractions*, Advances in Mathematics 328 (2018), 1234–1262. [Preprint](https://arxiv.org/abs/1502.00769).
- **[BFKMM]** V. Blomer, É. Fouvry, E. Kowalski, P. Michel, and D. Milićević, *On moments of twisted $L$-functions*, American Journal of Mathematics 139 (2017), 707–768. [Preprint v3](https://arxiv.org/abs/1411.4467v3).
- **[BHMWW]** A. Bisain, P. Humphries, A. Mandelshtam, N. Walsh, and X. Wang, *Subconvexity implies effective quantum unique ergodicity for Hecke–Maaß cusp forms on $\mathrm{SL}_2(\mathbb Z)\backslash\mathrm{SL}_2(\mathbb R)$*, Essential Number Theory 3 (2024), 101–144. [Preprint v2](https://arxiv.org/abs/2402.14050v2).
- **[BM]** V. Blomer and P. Michel, *The unipotent mixing conjecture*. [Preprint v3](https://arxiv.org/abs/2305.02287v3).
- **[DI]** J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, Inventiones Mathematicae 70 (1982), 219–288. [DOI](https://doi.org/10.1007/BF01390728).
- **[FKMS]** É. Fouvry, E. Kowalski, P. Michel, and W. Sawin, *Bilinear forms with trace functions*. [Preprint v4](https://arxiv.org/abs/2511.09459v4).
- **[IK]** H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004. [DOI](https://doi.org/10.1090/coll/053).
- **[Kou]** D. Koukoulopoulos, *Divisors of shifted primes*, International Mathematics Research Notices 2010, 4585–4627. [Preprint v3](https://arxiv.org/abs/0905.0163v3).
- **[Lean]** *The Lean Language Reference*, v4.36.0, “Validating a Lean Proof.” [Versioned documentation](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/).
- **[Pas]** A. Pascadi, *Sums of Kloosterman fractions and applications*, November 2026. [Preprint v1](https://arxiv.org/abs/2611.34917v1).
- **[PY]** I. Petrow and M. P. Young, *The fourth moment of Dirichlet $L$-functions along a coset and the Weyl bound*, Duke Mathematical Journal. [Preprint v3](https://arxiv.org/abs/1908.10346v3).
- **[Top]** B. Topaçoğulları, *On a certain additive divisor problem*, Acta Arithmetica 181 (2017), 143–172. [Preprint v2](https://arxiv.org/abs/1512.05770v2).
