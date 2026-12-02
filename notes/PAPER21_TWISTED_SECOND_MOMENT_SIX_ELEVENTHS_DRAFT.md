# The six-elevenths threshold for height averages of hard-cutoff Möbius-twisted second moments

## Abstract

For prime conductor $q$, we evaluate the height average of the second moment of primitive Dirichlet $L$-functions twisted on both sides by a single-piece Möbius polynomial. The two polynomial cutoffs can be sharp and independent. For each parity and each fixed length exponent $\kappa<6/11$, the error has a power saving in $q$ for entire windows of controlled exponential type. For compactly supported smooth windows at fixed width or width $(\log q)^{-b_{\rm win}}$, $1/2<b_{\rm win}<1$, the error saves every fixed power of $\log q$. The proof separates the two length contributions of the inverse spectral large sieve before summing the spectral parameter. An oscillatory completion estimate at the exact integer endpoints and a local Möbius splitting handle the remaining blocks.

## 1. Statement and notation

Let $q\ge5$ be prime, $\ell=\log q$, $p\in\{0,1\}$, and $c_p=(1/2+p)/2$. Write $\mathcal X_p(q)$ for the primitive characters modulo $q$ with $\chi(-1)=(-1)^p$. Its cardinality is $(q-3)/2$ for $p=0$ and $(q-1)/2$ for $p=1$. Set

$$
\omega_i(n)=\mu(n)\mathbf 1_{n\le X_i}
     P_i\!\left(\frac{\log(X_i/n)}{\log X_i}\right),\qquad
M_i(\chi)=\sum_{n\ge1}\frac{\omega_i(n)\chi(n)}{\sqrt n},
\qquad 2\le X_i\le X .
$$

The $P_i$ may be fixed complex polynomials, including constants with $P_i(0)\ne0$. More generally the smooth parts of the profiles may vary subject to uniform bounds through each fixed logarithmic derivative order used in the proof, including order zero. At a cutoff the smooth part must extend across the endpoint in the normalized logarithmic coordinate with the same bounds. This extension is used solely to interpolate between adjacent integer arguments. The values in $M_i$ are defined by the sharp indicators.

For $\omega=(\omega_1,\omega_2)$ put

$$
\begin{aligned}
I_p(\omega;\alpha,\beta)
  &=\frac1{|\mathcal X_p(q)|}\sum_{\chi\in\mathcal X_p(q)}
     L(1/2+\alpha,\chi)L(1/2+\beta,\bar\chi)
     M_1(\chi)\overline{M_2(\chi)},\\
D_\omega(\alpha,\beta)
  &=\sum_{d\ge1}\sum_{\substack{a_0,b_0\ge 1\\(a_0,b_0)=1}}
    \frac{\omega_1(da_0)\overline{\omega_2(db_0)}}{
           d\,a_0^{1+\beta}b_0^{1+\alpha}},\\
X_p(\alpha,\beta)
  &=(q/\pi)^{-\alpha-\beta}
       \frac{\Gamma(c_p-\alpha/2)\Gamma(c_p-\beta/2)}
            {\Gamma(c_p+\alpha/2)\Gamma(c_p+\beta/2)},\\
\mathcal D_p(\omega;\alpha,\beta)
  &=\zeta(1+\alpha+\beta)D_\omega(\alpha,\beta)
      +X_p(\alpha,\beta)\zeta(1-\alpha-\beta)D_\omega(-\beta,-\alpha).
\end{aligned} \tag{1.1}
$$

The two zeta poles cancel on $\alpha+\beta=0$, where $X_p=1$ and the two finite sums agree. On this line the continued value is

$$
\mathcal D_p(\omega;it,-it)=
 \sum_{d,(a_0,b_0)=1}\frac{\omega_1(da_0)\overline{\omega_2(db_0)}}{da_0b_0}
 \left(\frac{a_0}{b_0}\right)^{it}
 \bigl(\log(q/\pi)+\Re\psi(c_p+it/2)+2\gamma-\log(a_0b_0)\bigr),
\tag{1.2}
$$

where $\psi=\Gamma'/\Gamma$ and $\gamma$ is Euler's constant. All complex powers of positive reals use the real logarithm. We use $e(u)=\exp(2\pi i u)$, $e_v(n)=e(n/v)$, $u_+=\max(u,0)$, and the Fourier transform $\widehat f(\xi)=\int_{\mathbb R}f(x)e(-x\xi)\,dx$, except for the angular-frequency convention in the window transfer.

**Theorem 1 (Height averages with hard cutoffs).** Fix $0<\kappa<6/11$ and $X=q^\kappa$. For both parities, and with the coefficient profiles above,

$$
\int_{\mathbb R}w_\tau(t)I_p(\omega;it,-it)\,dt
 =\int_{\mathbb R}w_\tau(t)\mathcal D_p(\omega;it,-it)\,dt+\mathcal E,
\qquad
w_\tau(t)=\tau^{-1}w(t/\tau).
\tag{1.3}
$$

**(a)** Let $w$ be real on $\mathbb R$, even, entire, and satisfy

$$
 |w(u+iv)|\le C_D(1+|v|)^D e^{B_{\rm win}|v|}(1+|u|)^{-D}
 \quad(u,v\in\mathbb R)
\tag{1.4}
$$

for a sufficiently large fixed $D$. If $0<\tau\le1$, $\tau^{-1}=o(\ell)$ and $B_{\rm win}/\tau=o(\ell)$, then $\mathcal E=O(q^{-\Delta})$ for some fixed $\Delta>0$. For a family of windows, the statement is uniform when $C_D$ is uniformly bounded and the little-oh bounds are uniform. The letter $B_{\rm win}$ denotes the exponential type, distinguished from the dyadic coefficient scale $B$ below.

**(b)** Let $w\in C_c^\infty(\mathbb R)$ be fixed, real and even. For $\tau=\ell^{-b_{\rm win}}$ with $1/2<b_{\rm win}<1$, or for $\tau=1$, one has $\mathcal E=O_{A,w,\kappa,b_{\rm win},P_1,P_2}(\ell^{-A})$ for every fixed $A>0$, with the corresponding profile seminorm dependence for general profiles.

Paper 20 [P20] gives the same two-residue main term and reaches $\kappa<15/28$ for these height averages. The new length gain is $6/11-15/28=3/308$. Relative to the $51/101$ prime-modulus benchmark of [BPRZ], the numerical gain is $45/1111=0.040504\ldots$. The comparison concerns length exponents. The result of [BPRZ] has a different coefficient class and is at the central point. The present proof uses the oriented contour shift of [P20] and the inverse spectral arithmetic of [P6], with three changes. It completes the reciprocal phase while preserving the integer endpoints, chooses the numerator factorization threshold separately for each block, and sums the regular spectrum separately for the two terms of the sequence square root. This last step isolates the spectral cost that belongs to the common diagonal. The main term is determined on the real height line.

## 2. Reduction to oriented nonzero Poisson frequencies

### 2.1. Approximate functional equation and block geometry

Write $e(x)=e^{2\pi i x}$, $\epsilon_p=(-1)^p$, and $(\alpha,\beta)=(z+it,z-it)$. We first take $|z|=\ell^{-1}$. For $\gamma=(\gamma_1,\gamma_2)$ with $\gamma_1+\gamma_2=\pm2z$ put

$$
\begin{aligned}
G_z(s)&=e^{s^2}(1-s^2/z^2),\\
\mathcal G_p(s;\gamma)&=G_z(s)
\frac{\Gamma(c_p+(\gamma_1+s)/2)\Gamma(c_p+(\gamma_2+s)/2)}
     {\Gamma(c_p+\gamma_1/2)\Gamma(c_p+\gamma_2/2)},\\
V_\gamma(y)&=\frac1{2\pi i}\int_{(\eta)}\mathcal G_p(s;\gamma)y^{-s}\,\frac{ds}{s}.
\end{aligned}\tag{2.1}
$$

For a primitive character the product of its completed $L$-function and that of its conjugate is entire. Start the integral for the completed product at shifts $(\alpha+s,\beta+s)$ on a line of absolute Dirichlet-series convergence, pass through $s=0$, and apply the functional equations on the reflected line. The root numbers multiply to one and $G_z$ is even. This gives two Dirichlet sums with character factor $\chi(m)\overline{\chi(n)}$. Their weights are $m^{-1/2-\alpha}n^{-1/2-\beta}V_{(\alpha,\beta)}(\pi mn/q)$ and $X_p(\alpha,\beta)m^{-1/2+\beta}n^{-1/2+\alpha}V_{(-\beta,-\alpha)}(\pi mn/q)$, respectively. For sufficiently large primes $q$ satisfying $1/\ell<\min(\eta,1/2)$, one has $\Re(c_p\pm z/2)\ge 1/4-1/(2\ell)>0$ and $\Re(c_p+(\gamma_i+s)/2)>0$ on $\Re s\ge\eta$ for real $t$, with $|z|<\eta$, so the gamma quotients are regular on and between the positive Mellin lines and the weight integrals can use (2.1).

For $q\nmid UV$, primitive parity orthogonality gives

$$
\sum_{\chi\in\mathcal X_p(q)}\chi(U)\overline{\chi(V)}
=\frac{q-1}{2}\big(\mathbf1_{U\equiv V\bmod q}+\epsilon_p\mathbf1_{U\equiv -V\bmod q}\big)-\mathbf1_{p=0}.
\tag{2.2}
$$

Use smooth partitions of unity in the logarithms of the four summation variables. Their scales are $A,B$ for the coefficients and $M,N$ for $m,n$, with fixed support ratios. The two coefficient cutoffs remain integer conditions. Fix small $\delta>0$, then $0<\eta\ll\delta$, and take the height exponent $\xi>0$ sufficiently small. At real heights $|t|\le q^\xi$ we retain $MN\le C q^{1+\eta_1}$ with arbitrary power accuracy, where $\eta_1>\xi$ and $\eta_1=O(\eta+\xi)$. On the line $\Re s=L>0$, Stirling and the Gaussian bound the integrated gamma quotient by $O_L(\ell^2(1+|t|)^{L+C_0})$ with $C_0$ independent of $L$. Taking $L$ large gives the truncation. At $\Re s=\eta$ each fixed scaled seminorm costs $q^{O(\eta)+O(\xi)+\varepsilon}$.

Write $D=ABMN$. For fixed Mellin variable $s$, a signed off-diagonal block has the form

$$
\frac{1}{\sqrt D}
\sum_{a_{\rm int}m-\sigma b_{\rm int}n=qr_{\rm int},\ r_{\rm int}\ne0}
\beta_{a_{\rm int}}\gamma_{b_{\rm int}}W_1(m/M)W_2(n/N),
\qquad \sigma\in\{1,-1\}.\tag{2.3}
$$

The parity weights on $\sigma=1,-1$ are $1,\epsilon_p$. The positive sign also has the equality diagonal. The absolute off-diagonal is $O_\varepsilon(q^{-1+\varepsilon}\sqrt D)$ before the smooth seminorm losses. For each $0<|r_{\rm int}|\ll\max(AM,BN)/q$, enumerate the smaller product and apply the divisor bound to the other product determined by the equation. The equality diagonal is absolutely bounded by $O_\varepsilon(q^\varepsilon)$ using $a_{\rm int}=da_0$, $b_{\rm int}=db_0$, $m=b_0k$, $n=a_0k$ and summing $(da_0b_0k)^{-1}$. The unrestricted block is $O(\sqrt D)$ by absolute values. It follows that the normalized congruence coefficient in (2.2) can be replaced by one and the principal subtraction by $(1+\epsilon_p)/q$, with power-saving errors. In either congruence, if one of $m,n$ is divisible by $q$, so is the other since $a_{\rm int},b_{\rm int}<q$. The product cutoff excludes those pairs. In the unrestricted term, writing one variable as $qj$ bounds the absolute weighted sum over the moment variables with $q\mid mn$ by $O(q^{-1/2+O(\eta_1)+\varepsilon})$. Multiplication by the coefficient sum and the principal factor $O(q^{-1})$ is harmless.

Assign each retained block to the first applicable region in

$$
\begin{array}{ll}
\mathcal A_1& D\le q^{2-2\delta},\\
\mathcal A_{2,<}& BM\le q^{1-6\delta+\eta_1},\quad A\le q^{-2\delta}N,\quad M\le q^{-2\delta}B,\\
\mathcal A_{2,>}& AN\le q^{1-6\delta+\eta_1},\quad B\le q^{-2\delta}M,\quad N\le q^{-2\delta}A,\\
\mathcal A_3&\text{the other retained blocks}.
\end{array}\tag{2.4}
$$

Fixed support ratios affect these inequalities only by fixed constants. The divisor count gives the saving on $\mathcal A_1$. In $\mathcal A_{2,<}$ the equality diagonal is absent since $AM/BN\le q^{-4\delta}$. For each sign apply [BPRZ, Proposition 3.2 and the proof of (3.10)–(3.11)] in $n\bmod q$. Its zero term is the unrestricted weighted block divided by $q$ with the $n$-sum replaced by its integral. The error before seminorm losses is

$$
O_\varepsilon\!\left((q/(BM))^{-1/6+\varepsilon}
       +q^\varepsilon(\sqrt{A/N}+\sqrt{M/B})\right)
=O(q^{-\delta+O(\eta_1)+O(\varepsilon)}).\tag{2.5}
$$

The proposition allows arbitrary divisor-bounded coefficient sequences on fixed-ratio intervals. Its nonzero-frequency proof uses the supremum norms of $W_1$ and the transform of $W_2$ and finitely many derivatives to truncate the Fourier expansion. Using it per sign at real height therefore costs $q^{O(\eta)+O(\xi)+\varepsilon}$. The exchanged argument in $\mathcal A_{2,>}$ integrates $m$. Section 6.1 treats these continuum terms and the principal subtraction.

On $\mathcal A_3$ the product and the two excluded easy regions give

$$
\begin{gathered}
A,B\gg q^{1-\kappa-2\delta-O(\eta_1)},\qquad
q^{2-3\kappa-8\delta-O(\eta_1)}\ll M,N\ll q^{\kappa+6\delta+O(\eta_1)},\\
\max(N/M,M/N)\ll q^{4\kappa-2+14\delta+O(\eta_1)}.
\end{gathered}\tag{2.6}
$$

For the coefficient lower bounds use $AB\gg q^{1-2\delta-\eta_1}$ and $A,B\ll q^\kappa$. If $N$ exceeds a sufficiently large fixed multiple of $q^{\kappa+6\delta}$, the upper bound on $MN$ gives the three $\mathcal A_{2,<}$ conditions. Exchanging sides deals with $M$. The lower moment scales follow from $D>q^{2-2\delta}$, and the ratio from $N/M=N^2AB/D$ and its exchange.

### 2.2. The exact Poisson remainder

In each $\mathcal A_3$ block exchange $(a_{\rm int},m)$ with $(b_{\rm int},n)$ if necessary to arrange $AM\le BN$. Carry the weights, shifts and integer coefficient supports under the relabeling. Let $\epsilon_B=1$ in the original orientation and $-1$ after an exchange. In oriented variables put

$$
a=\log_q A,\qquad b=\log_q B,\qquad r=\log_q(N/M),\qquad h=b-a+r\ge0.\tag{2.7}
$$

For $d=(a_{\rm int},b_{\rm int})$ write $a_{\rm int}=du$ and $b_{\rm int}=dv$. Since $(d,q)=1$, the oriented displacement in (2.3) has the form $r_{\rm int}=dr_0$. Poisson summation in $m\bmod v$ uses $m\equiv qr_0\bar u\bmod v$ and gives

$$
\sum_{g\in\mathbb Z}e_v(qr_0g\bar u)
\int_{\mathbb R}W_1(vx/M)W_2\big(\sigma(ux-qr_0/v)/N\big)e(-gx)\,dx.\tag{2.8}
$$

Here $e_v(y)=e(y/v)$ and the integration variable corresponds to $m=vx$. The identity applies to the full weight by absolute convergence of the $s$-integral. Let $\mathscr S(z,t)$ be the exact off-diagonal block for the chosen sign and branch and $\mathscr Z(z,t)$ its expression at $g=0$, using the original coefficients and hard cutoffs in both. Set $\mathscr R(z,t)=\mathscr S(z,t)-\mathscr Z(z,t)$ before factorizing any Möbius coefficient or truncating any Poisson frequency. The zero-frequency measure satisfies $dx=|dm|/v=|dn|/u$, so $\mathscr Z$ can be put back in the original orientation before recombination.

The Poisson weight has $x\asymp X_d=dM/B$. The bounds $uX_d/N\ll AM/(BN)\le1$ and $q|r_0|/(vN)\ll1$ give a factor $X_d^{-1}$ per $x$-derivative, times the appropriate smooth seminorm. For any fixed frequency padding $\chi>0$, repeated integration by parts will remove $|g|>Cq^\chi/X_d$ with an arbitrary power error, using sufficiently many derivatives. Their height cost is absorbed by taking $\xi$ small relative to $\chi$ and the derivative orders. The retained nonzero integers satisfy

$$
0<|r_0|\ll \frac{BN}{dq},\qquad
0<|g|\ll q^\chi\frac{B}{dM},\qquad
0<|k_1|=|r_0g|\ll q^\chi\frac{B^2N}{d^2qM}.\tag{2.9}
$$

For fixed $x$, Fourier separate the smooth weights on bounded logarithmic boxes in $u,v,|r_0|$ for each displacement sign. The smooth separating transforms have absolute integrals $q^{O(\eta)+O(\xi)+\varepsilon}$, including any fixed polynomial in their Fourier variables if one takes enough seminorms. Grouping $r_0g$ gives a divisor-bounded frequency coefficient and integrating in $x$ costs $O(X_d)$. The two hard cutoffs remain in the integer coefficients until a factorization requires separating a product cutoff.

### 2.3. Displacement of the remainder in height

Put $H_\eta=1/2-\eta$. At $\Re s=\eta$ and $|\Im t|\le H_\eta$, the direct gamma numerator arguments have real parts at least $\eta-1/(2\ell)$. Combine $X_p(\alpha,\beta)$ with the reflected weight first. Its gamma numerator then has arguments $c_p+(-z\pm it+s)/2$ and the denominator is the same as for the direct weight. The reflected numerator has the same real-part lower bound. The common denominator arguments have real parts at least $\eta/2-1/(2\ell)$, and the additional conductor factor is $(q/\pi)^{-2z}$. Both weights are holomorphic on a neighborhood of the closed strip. For $t=t_1+it_2$, the sum of the absolute imaginary parts of the numerator pair before division by two is at least $2|t_1|$. The corresponding denominator sum is at most $2|t_1|+2|\Im z|$. Stirling bounds the exponential factor uniformly, and the Gaussian makes the remaining powers integrable. The original $\mathscr S$ and $\mathscr Z$ are holomorphic there by termwise integration on fixed positive supports and finite integer sums.

The $t$-dependent powers in either branch and orientation contain

$$
m^{-i\epsilon_B t}n^{i\epsilon_B t}=(N/M)^{i\epsilon_B t}
   \left(\frac{n/N}{m/M}\right)^{i\epsilon_B t}.\tag{2.10}
$$

The last factor has smooth seminorms polynomial in $1+|t_1|$ within the strip. The scalar in front factors out of both $\mathscr S$ and $\mathscr Z$. Apply Cauchy's theorem to $w_\tau(t)\mathscr R(z,t)$ between the real segment over $|t_1|\le q^\xi$ and the segment with

$$
\Im t=H_\eta\epsilon_B\operatorname{sgn}(r),\qquad
\big|(N/M)^{i\epsilon_B t}\big|=q^{-|r|/2+\eta|r|}.\tag{2.11}
$$

For $r=0$ use the real segment. The exact zero term used in the main term stays on the real axis. Apply the nonzero-frequency truncation on the displaced segment. The normalization of a bound for the finite sum divided by $A'B'$, with $A'=A/d$ and $B'=B/d$, is

$$
\frac{X_d A'B'}{\sqrt{ABMN}}q^{-|r|/2}
=d^{-1}q^{-h/2-|r|/2},\tag{2.12}
$$

up to the factor $q^{\eta|r|}$, which is a small power by (2.6).

The window hypothesis gives $|w_\tau(t_1+it_2)|\ll q^{o(1)}(1+|t_1|)^{-D_w}$ in this strip, where $D_w$ is the window decay order $D$ in (1.4). The scaling contributes at most $\tau^{-1}(1+H_\eta/\tau)^{D_w}e^{B_{\rm win}H_\eta/\tau}=q^{o(1)}$. The exact block expressions have polynomial bounds in $q$ and $1+|t_1|$ by term counts and the bounds for the weight. With $D_w$ large after $\xi$ is fixed, the vertical sides give an arbitrary prescribed power saving after summing all blocks, and both horizontal segments have window $L^1$ norms $q^{o(1)}$. On the real axis, $|M_i(\chi)|\ll X^{1/2}$ and $|L(\sigma+it,\chi)|\ll q(1+|t|)$ for $1/4\le\sigma\le3/4$, by partial summation using bounded character partial sums. The combined kernel $\mathcal D_p$ has a polynomial bound there by the gamma and zeta estimates on $|z|=\ell^{-1}$ and removal of the singularity at $z=0$. The real-height tails $|t|>q^\xi$ are negligible with the same choice of $D_w$.

## 3. The blockwise numerator threshold

On an oriented hard block write $A=q^a,\ B=q^b,\ r=\log_q(N/M)$, and $h=b-a+r\ge0$. We use $x=\kappa-a,\ y=\kappa-b$. Fixed support constants perturb the scale exponents by $O(1/\ell)$. We state the exponent computations at exact scales, with $x,y\ge0$, and record the allowances below. The height displacement multiplies the nonzero first Poisson contribution by $q^{-|r|/2+\eta |r|}$. We keep $q^{-|r|/2}$ in the exponents and absorb $q^{\eta|r|}$ using the hard-block geometry.

The displacement and nonzero first Poisson frequency at fixed gcd $d$ have product $k_1\ne0$. Before a frequency dyadic subdivision the lengths satisfy

$$
 R\ll\frac{BN}{dq},\qquad
 G_{\rm P}\ll q^\chi\frac B{dM},\qquad
 J\ll q^\chi\frac{B^2N}{d^2qM}.
\tag{3.1}
$$

Here $\chi>0$ is frequency padding. For fixed first Poisson integration variable, the smoothly localized weight separates in the logarithms of the two reduced coefficients and the displacement. Indeed the three normalized arguments are bounded on the oriented block, and finitely many scaled derivatives and Fourier inversion give an $L^1$ loss $q^{O(\eta+\xi)+\varepsilon}$. Grouping the two nonzero integers by their signed product then gives a divisor-bounded coefficient of $k_1$. The integration variable has length $X_d=dM/B$. Sharp coefficient cutoffs admit the following exact separation when needed. On a fixed logarithmic product box, interpolate the step from its value at $K=\lfloor X_i\rfloor$ to its value at $K+1$, using a smooth transition of width $\asymp (K+1)^{-1}$ in the logarithmic coordinate. With a fixed smooth envelope the resulting profile $F$ satisfies $\|F\|_1+\|F'\|_1\ll1$ and $\|F''\|_1\ll K+1$. Thus

$$
 |\widehat F(\xi)|\ll\min\{1,|\xi|^{-1},(K+1)|\xi|^{-2}\},
 \qquad \|\widehat F\|_1\ll\log(2K).
\tag{3.2}
$$

Fourier inversion separates the product into factor phases while preserving every integer value. The first Poisson truncation precedes this separation. We retain the sharp interval directly when completing a smooth factor.

### 3.1. The elementary fourth moment

Put $Y_0=q^{\kappa/2}$ and $\mu_0=\mu\mathbf1_{[1,Y_0]}$. For $n\le q^\kappa$,

$$
 \mu(n)=2\mu_0(n)-(\mu_0*\mu_0*\mathbf1)(n).
\tag{3.3}
$$

For the identity, $\mathbf1*\mu_0-\delta_1$ is supported above $Y_0$, so its convolution square, followed by convolution with $\mu$, vanishes up to $Y_0^2$. Expanding gives (3.3). The term $2\mu_0$ vanishes on the hard block since $a\ge1-\kappa-O(\delta+\eta_1)>\kappa/2$. Apply the convolution only on the oriented numerator. In a factor box collect the largest-scale variable in one slot and the other two in the second slot. The latter has scale $O(A^{2/3})$. For two slots of scale $O(q^c)$ use (3.2). If the largest slot exceeds $q^c$ and $c>\kappa/2$, it is the coefficient-one variable and its partner has scale $O(Aq^{-c})$.

In a balanced box with scales $A_1,A_2$, allocate the gcd by $d_1=(a_1,d),\ d_2=d/d_1$, writing $a_i=d_i a'_i$. The exact residual condition is $(a'_1,d_2)=1$. This follows by taking the minimum of the valuations of $a_1,d$ at each prime. Put $U_0=B/d$, and let $S_0\le T_0$ be $A_1/d_1,A_2/d_2$ in increasing order. Thus $S_0T_0\asymp A/d$. The separated sum $\Omega$ is over a modulus $u\asymp U_0$, $0<|k|\ll J$, and the two factor slots of lengths $S_0,T_0$, with $(s_0t_0,u)=1$, phase $e_u(qk\overline{s_0t_0})$ and divisor-bounded coefficients. The modulus is coprime to $q$. We have

$$
 |\Omega|^4\ll_\varepsilon q^\varepsilon
     (U_0JS_0)^2(U_0JS_0+J^2S_0^2)(U_0T_0^4+U_0^2T_0^2).
\tag{3.4}
$$

To see this, let $N_u(v)$ count pairs $(k,s_0)$ with $qk\bar s_0\equiv v\bmod u$, and let $F_u(v)$ be the weighted $t_0$-sum with phase $e_u(v\bar t_0)$. Hölder gives the factors $(\sum N_u)^2,\ \sum N_u^2,\ \sum|F_u|^4$, with divisor losses. The first sum is $O(U_0JS_0)$. For the second, a nonzero $k_1s_2-k_2s_1$ has $q^\varepsilon$ admissible divisors $u$. Equality is counted by the divisor bound on the common nonzero product. For the fourth moment in $F_u$, orthogonality contributes $u$ and the congruence

$$
 u\mid(t_1+t_2)t_3t_4-(t_3+t_4)t_1t_2.
$$

If the integer vanishes, fix $t_1,t_2$ and reduce $1/t_1+1/t_2=A_0/B_0$. The possible $t_3,t_4$ satisfy $(A_0t_3-B_0)(A_0t_4-B_0)=B_0^2$, so there are $q^\varepsilon$ of them. For nonzero integers use the modulus divisor bound. These are the last two terms in (3.4). All integers used in divisor bounds have polynomial size in $q$.

The hard-block bound $N/M\ll q^{4\kappa-2+14\delta+O(\eta_1)}$ and $S_0\ll\sqrt{A/d}$ give

$$
 \frac{JS_0}{U_0}
 \ll d^{-3/2}q^{11\kappa/2-3+14\delta+O(\eta_1)+\chi+o(1)} .
\tag{3.5}
$$

This ratio is bounded for each fixed $\kappa<6/11$ after the losses are chosen. Taking fourth roots gives $\ll q^\varepsilon U_0(JS_0T_0)^{3/4}(T_0^{1/4}+(U_0/T_0)^{1/4})$. Multiplication by $X_d/\sqrt{ABMN}$ brings the prefactor

$$
 \frac{X_d}{\sqrt{ABMN}}U_0(JS_0T_0)^{3/4}
 \ll q^{-3/4+3\chi/4}d^{-9/4}A^{1/4}B(N/M)^{1/4}.
$$

Since $T_0\ll q^c$ and $U_0/T_0\asymp(B/A)S_0\ll (B/A)q^c$, summation over $d$ and its allocations is absolute. Before the height shift and small losses the resulting bound is

$$
 q^{-3/4}\big(A^{1/4}B+B^{5/4}\big)(N/M)^{1/4}q^{c/4}.
\tag{3.6}
$$

### 3.2. The long numerator factor

In the long branch allocate the gcd first to the rough variable. If the long smooth factor and its partner are $a_1,a_2$, take $d_2=(a_2,d),\ d_1=d/d_2$ and $a_i=d_i a'_i$. The residual gcd mask $(a'_2,d_1)=1$ belongs to the rough coefficient. The smooth variable $a'_1$ retains the exact integer upper bound $\lfloor X_{\rm num}/(d a'_2)\rfloor$. At fixed $d_i,a'_2,u,k_1$ and first Poisson integration variable, extend its weight by zero on the other integers. Its discrete total variation is $O(q^\varepsilon)$, with the localized derivative losses understood. This follows by integrating the bounded normalized first derivative across the smooth support and adding the jump at each endpoint.

The zero completion coefficient modulo $u\asymp B/d$ has size $O(q^\varepsilon A_1/(d_1u))$. A nonzero coefficient is $O(q^\varepsilon/\min(\ell_0,u-\ell_0))$, by finite summation by parts. The complete sums have one argument $qk_1\overline{a'_2}$ and second argument $\ell_0$. The Ramanujan bound is $O(q^\varepsilon(u,k_1))$ at zero and the Weil bound is $O(q^\varepsilon u^{1/2}(u,k_1)^{1/2})$ otherwise [Est]. For either $\sigma=1/2$ or $1$, the divisor expansion gives $\sum_{u\asymp U_0}(u,k_1)^\sigma\ll q^\varepsilon U_0$, since the count of multiples of each nonzero divisor $m$ is $O(U_0/m)$ whenever there are any. Summing the coefficients and using $X_dRG_{\rm P}\ll q^\chi BN/(dq)$, the Weil multiplier in the $d$-sum is $d^{-5/2}/d_2$ and the Ramanujan multiplier is $d^{-2}$. For instance the Weil contribution before summing $d$ is

$$
 q^{\chi+\varepsilon}\frac{BN}{dq\sqrt{ABMN}}\,
       \frac{A_2}{d_2}\left(\frac Bd\right)^{3/2}.
$$

The zero branch replaces $(B/d)^{3/2}$ by $A_1/d_1$. With $A_2\ll Aq^{-c}$ the resulting bounds, before the height shift and small losses, are

$$
 q^{-1}A^{1/2}B^2q^{-c}(N/M)^{1/2},
 \qquad
 q^{-1}\sqrt{AB}(N/M)^{1/2}.
\tag{3.7}
$$

These completion frequencies are distinct from the zero frequency of the first Poisson summation. The first Poisson zero is evaluated in §6.1 on the original coefficients.

### 3.3. Choice of threshold and geometry

Define

$$
\begin{gathered}
 e=\frac{17\kappa-9}{12},\qquad
 L=\frac{x}{6}+y+\frac{\min(x,y)}4+\frac{|r|}2-\frac r4,\\
 W=-1-\frac a6+2b+\frac{r-|r|}{2},\qquad
 \rho_{\rm req}=W_+,\qquad
 c=\frac{2a}{3}+\rho_{\rm req}+\rho_0,\qquad
 E=L-\frac{\rho_{\rm req}}4 ,
\end{gathered}
\tag{3.8}
$$

where $\rho_0>0$. We use $e$ without an argument for the scale budget and $e(u)$ for the additive character. Since

$$
 W=\frac{11\kappa-6}{6}+\frac x6-2y+\frac{r-|r|}{2},
 \qquad \rho_{\rm req}\le\frac{x}{6},
 \qquad
 E\ge \frac x8+y+\frac{\min(x,y)}4+\frac{|r|}2-\frac r4 ,
\tag{3.9}
$$

the threshold $q^c$ exceeds the lengths of both $\mu_0$ factors by a fixed power. Indeed the hard-block lower bound for $a$ gives $c-\kappa/2\ge (4-7\kappa)/6+\rho_0-O(\delta+\eta_1)\ge 1/33+\rho_0-O(\delta+\eta_1)>0$. Any fixed multiplicative factor-box overlap is absorbed by this gap or by $q^{o(1)}$ at a splitting threshold.

Multiply (3.6) and (3.7) by the height factor. Their exponents, in the same order and before the small analytic allowances, are

$$
\begin{aligned}
 &-\tfrac34+\tfrac a6+b+\tfrac{\max(a,b)}4+\tfrac r4-\tfrac{|r|}2+
        \tfrac{\rho_{\rm req}+\rho_0}4
      =e-E+\tfrac{\rho_0}4,\\
 &W-W_+-\rho_0\le-\rho_0,\qquad
 -1+\tfrac{a+b}2+\tfrac{r-|r|}2\le\kappa-1.
\end{aligned} \tag{3.10}
$$

Use the elementary estimates on $E>e+\lambda$, where the first exponent is at most $-\lambda+\rho_0/4$. On $E\le e+\lambda$, estimate the original nonzero Poisson block by factoring the denominator, before expanding the numerator. Here and below $\lambda>0$ is a small fixed margin. If $\kappa<9/17$, take $\lambda<-e$, and (3.9) leaves all hard blocks in the elementary case. For the spectral estimates we therefore take $9/17\le\kappa\le6/11$.

Write $d=q^{\delta_d}$, $A'=A/d=q^{a'}$, $B'=B/d=q^{b'}$, $c_*=a'+b'-1$, and $J=q^j$ on a nonempty signed frequency dyad. In the exact scale model with frequency allowance $\chi$,

$$
 0\le j\le c_*+h+\chi=2b'-1+r+\chi,\qquad
 t_0'=\min\{b'/3,(1-2a'+b')/3\}-1/44.
\tag{3.11}
$$

At $\lambda=\chi=0$, (3.9) gives $x,h\le8e,\ |r|\le4e,\ y\le e$. For $h$ use $h\le x+r_+\le8E$. From (3.11) we obtain $b'\ge(1-r)/2\ge5/11$. Also $x\le2\kappa-1$ by the hard-block lower bound for $a$ in its zero-loss form, so $a'-b'/2=b'/2-x+y\ge3/22$. The other bounds we need are

$$
 b\ge\kappa-e\ge23/44,\qquad
 t_0'\ge \min\{17/132,13/132\}=13/132,\qquad
 c_*\le2\kappa-1\le12/132 .
\tag{3.12}
$$

For actual blocks $x,h\le8(e+\lambda)+O(\gamma_{\rm geo})$, $|r|\le4(e+\lambda)+O(\gamma_{\rm geo})$, $y\le e+\lambda+O(\gamma_{\rm geo})$, where $\gamma_{\rm geo}=\delta+\eta_1+O(1/\ell)$ can be taken nonnegative. The $O(1/\ell)$ allowance also covers fixed dyadic overlap. Up to $O(\gamma_{\rm geo})$, the explicit remaining allowances are

$$
\begin{aligned}
 b'&\ge 5/11-2\lambda-\chi/2,\\
 a'-b'/2&\ge3/22-\lambda-\chi/4,\qquad b\ge23/44-\lambda,\\
 t_0'&\ge13/132-2\lambda/3-\chi/6,\qquad c_*\le 12/132,\\
 j-b'/2&\le -1/11+4\lambda+\chi,\qquad a'+h=b'+r\le7/11+4\lambda .
\end{aligned} \tag{3.13}
$$

These follow by repeating (3.11)–(3.12) with $e+\lambda$ and using $\kappa\le6/11$. In particular $b>1/2$, $t_0'>0$, and $a'>b'/2$ hold with positive margins. Approximate scale equalities can be substituted into the displayed bounds by the Lipschitz property of finite sums, minima and positive parts. Thus the constants implicit in $O(\gamma_{\rm geo})$ are uniform over the admissible blocks.

## 4. Denominator factorization and completion

In the spectral region the finite sum, after fixing $d$ and a signed dyad $J=q^j$, is a superposition of sums

$$
 \mathcal S=
 \sum_{\substack{u\asymp A',\ v\asymp B'\\(u,v)=1,\ (uv,d)=1}}
 \beta_u\mu(v)\sum_{|k_1|\asymp J}\omega_{k_1} e_v(qk_1\bar u).
\tag{4.1}
$$

Only squarefree $d$ contribute. For these, $\mu(du)\mu(dv)=\mu(u)\mu(v)\mathbf1_{(uv,d)=1}$. The factor $\mu(u)$, the sharp numerator interval, and all separated $u$-weights can be put in $\beta_u$. The $v$-weight, including its sharp interval, is retained in the $v$-slot until the factorization is chosen. The smooth separation costs and divisor bounds are as in §3. Relative to $\mathcal S/(A'B')$, the block prefactor is

$$
 \frac{X_d A'B'}{\sqrt{ABMN}}\,q^{-|r|/2}
   =d^{-1}q^{-h/2-|r|/2}.
\tag{4.2}
$$

The factor $d^{-1}$ is always external. For the denominator Möbius decomposition let $R_0=q^{t_0'}$, $\mu_s=\mu\mathbf1_{[1,R_0]}$ and $\mu_l=\mu-\mu_s$. The exact identity

$$
 \mu=\mu_l*\mu_l*\mathbf1+2\mu_s-\mu_s*\mu_s*\mathbf1
\tag{4.3}
$$

follows from $\mu*\mathbf1=\delta_1$. The single short term vanishes on $v\asymp B'$. Group the two short factors in the last convolution into one factor $f$. If $f\le R_0$, the other variable has coefficient one, giving Type I. If $f>R_0$, the remaining variable is also $\gg R_0$, since $R_0^3<B'$ with a fixed power margin. The first convolution gives two variables $\gg R_0$ by placing one long Möbius factor in each slot. After dyadic factorization, the shorter scale $D_0=q^t$ and longer scale $M_0=B'/D_0$ satisfy $t_0'\le t\le b'/2$ up to fixed support constants. We use $t$ for the short-factor exponent in §§4–5. The height has already been fixed on its displaced segment.

### 4.1. An oscillatory completion lemma for an integer interval

Fix a modulus $u\ge1$, a length $L_m\gg1$, a real number $\theta$, and a smooth weight on a fixed positive multiple of $[L_m,2L_m]$, restricted to an arbitrary integer interval. In the scaled coordinate $x=n/L_m$, suppose the weight and its first two derivatives have bound $M_A$. Extend across the hard endpoints on the interval of length $1/L_m$ between adjacent sampling points. If $n_{\max}$ is the last included integer, multiply by a smooth step that equals one through $n_{\max}/L_m$ and vanishes from $(n_{\max}+1)/L_m$ onward. Use the reversed step at the lower end. Their products with the smooth weight and a fixed positive-support envelope give $A\in C_c^\infty((0,\infty))$, agreeing with the required values at every $n/L_m$. Each transition has length $O(1/L_m)$ and scaled derivatives $O(L_m)$, $O(L_m^2)$, respectively. Consequently

$$
 \|A\|_\infty+\|A'\|_1\ll M_A,\qquad
 \|A''\|_1\ll M_A(1+L_m).
\tag{4.4}
$$

There is no jump in this interpolation. When $L_m\asymp1$, one can shorten the transitions by a fixed factor to keep the support in a fixed subinterval of $(0,\infty)$. The bounds (4.4) are unchanged.

Put $H=L_m/u,\ T=1+|\theta|$, and

$$
 I(\xi)=\int_{\mathbb R} A(x)e(\theta/x-\xi x)\,dx .
$$

For $|\theta|\ge1$, $|\Phi''(x)|=|2\theta/x^3|\asymp T$ on the fixed positive support, where $\Phi(x)=\theta/x-\xi x$. The part where $|\Phi'(x)|\le\sqrt T$ has length $O(T^{-1/2})$. On each complementary interval use one integration by parts. Boundary terms are $O(\|A\|_\infty T^{-1/2})$, the amplitude derivative term is $O(T^{-1/2}\|A'\|_1)$, and the variation of $1/\Phi'$ is $O(T^{-1/2})$ by monotonicity. For $|\theta|<1$ use $\|A\|_1\ll M_A$. In particular

$$
 |I(\xi)|\ll M_A T^{-1/2}\qquad (|\xi|\le C_0T).
\tag{4.5}
$$

For $|\xi|>C_0T$ with a sufficiently large fixed $C_0$, $|\Phi'|\gg|\xi|$ and $\Phi''$, $\Phi'''$ are $O(T)$. One integration by parts gives $O(M_A/|\xi|)$. Two give a bound by a constant times

$$
 \frac{\|A''\|_1}{|\xi|^2}
 +\frac{T(\|A'\|_1+\|A\|_1)}{|\xi|^3}
 +\frac{T^2\|A\|_1}{|\xi|^4}
 \ll \frac{M_A L_m}{|\xi|^2}.
$$

The outside boundary terms vanish by compact support. The factor $L_m$ in the second estimate accounts for the endpoint derivatives.

For $0\le\ell_0<u$, the exact completion coefficient of the integer weight, with phase $\theta/(n/L_m)$, is

$$
 \widehat a_u(\ell_0)
 =\frac1u\sum_n A(n/L_m)e(\theta/(n/L_m))e_u(-\ell_0n)
 =H\sum_{N\equiv\ell_0\bmod u} I(NH).
\tag{4.6}
$$

The sum uses positive $n$ on the support. The Poisson series is absolutely convergent. Retain the zero coefficient as the exact weighted integer sum divided by $u$. For the other classes, sum absolute values over all $N\ne0$. The range $|NH|\le C_0T$ contains at most $2\lfloor C_0T/H\rfloor$ such integers, so costs $O(M_A\sqrt T)$ after the factor $H$. The remainder is bounded by

$$
 M_A\left(\sum_{1\le|N|\le u}\frac1{|N|}
       +u\sum_{|N|>u}\frac1{N^2}\right)\ll M_A\log(2u).
$$

Here we used the bound $M_A/|NH|$ below $|N|=u$ and $M_AL_m/(NH)^2$ above it. Hence

$$
 \sum_{\ell_0\ne0}|\widehat a_u(\ell_0)|
     \ll M_A(\sqrt T+\log(2u)).
\tag{4.7}
$$

This form includes small $T$, intervals containing a single integer, and either sign of the reciprocal phase.

### 4.2. The Type I exponents

In (4.1) put $v=fm_0$ in Type I. Additive reciprocity writes

$$
 e_{fm_0}(qk_1\bar u)
   = e_u(-qk_1\bar f\bar m_0)\, e(qk_1/(ufm_0)).
$$

Expand $\mathbf1_{(m_0,d)=1}$ using divisors $v_d\mid d$ and set $m_0=v_dn$. Since $(u,d)=1$, $f v_d$ is invertible modulo $u$ on the nonzero summands. The parameters in the lemma are

$$
 L_m=B'/(fv_d),\qquad H=L_m/u,\qquad
 \theta=qk_1/(ufv_dL_m),\qquad T=1+|\theta|\ll q^{h+\chi+o(1)}.
\tag{4.8}
$$

The last bound follows from $1+j-a'-b'=j-c_*$ and (3.11). The sharp interval for $v$ gives an exact integer interval for $n$. The smooth profile and any smooth logarithmic separation modes have the seminorms in (4.4), with the mode dependence integrated using finitely many weighted Fourier $L^1$ norms. Only the smooth factors are separated before applying the lemma. Formula (3.2) is used for the sharp product in Type II.

At $\ell_0=0$ use the exact weighted count $O(M_A L_m/u)$ and the Ramanujan bound $\ll q^\varepsilon(u,qk_1)$. At the other residues, Weil gives $\ll q^\varepsilon u^{1/2}(u,qk_1)^{1/2}$ uniformly [Est]. The divisor average in $u\asymp A'$ costs $O(q^\varepsilon A')$ for either gcd power $1$ or $1/2$. Summing $f,v_d,k_1$ and applying (4.7), we obtain, for the zero and nonzero parts of $\mathcal S/(A'B')$, exponents

$$
 j-a',\qquad j+t_0'+a'/2-b'+h/2+\chi/2,
\tag{4.9}
$$

apart from arbitrarily small seminorm and divisor losses. For the zero term the factor count is $\sum_{f\ll R_0}1/f\ll\log(2R_0)$, and the $v_d^{-1}$ contributes at most a divisor loss. For the other terms the count is $O(R_0)$, with the divisor loss for $v_d$. This is where the oscillatory completion saves $h/2$ in the exponent.

After (4.2) and (3.11), the nonzero exponent is bounded by

$$
\begin{aligned}
 F_{\rm I}
 &\le \frac{7\kappa-4}{6}-\frac1{44}
       +\frac x6-\frac{4y}{3}+r-\frac{|r|}2-\frac{7\delta_d}6
       +\frac{3\chi}2\\
 &\le \frac{7\kappa-4}{6}-\frac1{44}+2(e+\lambda)+\frac{3\chi}2 .
\end{aligned} \tag{4.10}
$$

Indeed $x/6+r-|r|/2\le2E$ by (3.9). The zero exponent is at most $\kappa-1+4(e+\lambda)+\chi$. At the upper endpoint with no allowances these bounds are $-1/132$ and $-4/11$.

### 4.3. The two elementary Type II terms

For Type II we place the separated $v$-phases in the short and long coefficients. For a short factor $f\asymp D_0$, keep the notation $s=(f,q)$, $f=sf'$, $D_s=D_0/s$, $P=q/s$. These strata cost at most a constant for prime $q$. Cauchy–Schwarz in $u$ and $m_0\asymp M_0$ costs $O(q^\varepsilon A'M_0)$ before the square. Insert fixed smooth nonnegative majorants $W_A(u/A')$ and $W_M(m_0/M_0)$. The $u,m_0$ coefficients and their independent hard cutoffs have been removed by the inequality. The coprimality $(u,fm_0)=1$ remains inside the short-factor sum. For two reduced short factors write $f'_1=g_0\alpha,\ f'_2=g_0\beta$ with $(\alpha,\beta)=1$, and put

$$
 Q_c=g_0\alpha\beta,\qquad
 \Delta=\beta k_{1,1}-\alpha k_{1,2}.
\tag{4.11}
$$

The paired phase is $e_{Q_cm_0}(P\Delta\bar u)$, with $(u,Q_cm_0)=1$ and $(P,Q_c)=1$. Write $T_f=D_s/g_0$. For $\Delta\ne0$ let $A_\Delta$ be its grouped coefficient at the fixed pair, and let $V$ be the dyadic size of $|\Delta|$. Each fibre of the map in (4.11) is a segment of a translate of the lattice $\mathbb Z(\alpha,\beta)$. Its cardinality is $O(1+J/T_f)$. There are $O(J^2)$ ordered pairs in total. Thus

$$
 \|A_{\pm V}\|_2^2\ll q^\varepsilon
 \min\!\left\{J^2(1+J/T_f),\ V(1+J/T_f)^2\right\},
 \qquad V\ll JT_f .
\tag{4.12}
$$

This holds on both sides of $J=T_f$. At $\Delta=0$ we have $k_{1,1}=\ell_0\alpha,\ k_{1,2}=\ell_0\beta$ with $0<|\ell_0|\ll J/T_f$. At fixed $g_0$ the number is $O(JT_f)$ since there are $O(T_f^2)$ reduced pairs. A $g_0$-dyad therefore costs $O(JD_s)$, up to divisor losses. Trivial summation in $u,m_0$, normalization and the outer square root give exponent at most $(j-t)/2$ for $\mathcal S/(A'B')$.

For $\Delta\ne0$ apply Poisson in $u$ modulo $Q_cm_0$, giving

$$
 \frac{A'}{Q_cm_0}
 \sum_{k\in\mathbb Z}S(P\Delta,k;Q_cm_0)
       \widehat W_A(kA'/(Q_cm_0)),
\qquad
 S(a,b;c)=\sum_{x\bmod c}^{*}e_c(a\bar x+bx).
\tag{4.13}
$$

The zero Fourier mode has

$$
 \sum_{m_0\asymp M_0}\frac{|S(P\Delta,0;Q_cm_0)|}{Q_cm_0}
     \ll q^\varepsilon \frac{(Q_c,\Delta)}{Q_c}.
$$

Use $(Q_cm_0,P\Delta)\le(Q_c,\Delta)(m_0,P\Delta)$ and the divisor bound in $m_0$. To sum the right hand side over short pairs, bound it by

$$
 \frac{(g_0,\Delta)(\alpha,k_{1,1})(\beta,k_{1,2})}
          {g_0\alpha\beta}.
$$

Within a $g_0$-dyad, sum in $g_0$ at fixed $\alpha,\beta,k_{1,1},k_{1,2}$, and then sum in $\alpha,\beta$. Each operation uses $\sum_{n\asymp D}(n,L')/n\ll\tau(|L'|)$ for a nonzero fixed integer $L'$. In the first operation $\Delta\ne0$ is independent of $g_0$, and in the other operations both $k_{1,i}$ are nonzero. This gives $O(q^\varepsilon J^2)$ before the factor $A'$ and the Cauchy–Schwarz cost. The normalized exponent is $j-t/2-b'/2$. Thus after (4.2) both elementary Type II terms are bounded by

$$
 F_{\rm II,el}\le \frac{c_*-t_0'}{2}+\chi
        \le -\frac1{264}+\frac{\lambda}{3}+\frac{13\chi}{12}
\tag{4.14}
$$

before geometric and seminorm losses. The second term uses the additional summand $(a'-1+h)/2\le0$ supplied by (3.13). These arguments hold throughout $j\ge0$. The remaining terms have $\Delta k\ne0$.

## 5. The nonzero Type II spectrum

### 5.1. Separation and inverse Kuznetsov

Fix a short-factor pair and a nonzero difference dyad from §4. Let $A_n$ denote the coefficients for $n=|\Delta|$, with the sign of $\Delta$ fixed. Put $C=Q_cM_0$ and $K=C/A'$, and localize the nonzero second Poisson frequency to a signed dyad of scale $K'$. Write $\epsilon_k$ for the fixed sign of this frequency and $\varsigma$ for the product of the two signs. We write $k>0$ for its absolute value. The dyadic cutoff $\psi_2(k/K')$ will be part of the coefficient in $k$. After extracting $A'/C$, the weight on the sum over $n,k,c$ is

$$
 W(z_1,z_2,z_3)=\frac{W_M(z_3)}{z_3}
      \widehat W_A\!\left(\epsilon_k\frac{K'}{K}\frac{z_2}{z_3}\right),
 \qquad (z_1,z_2,z_3)=(n/V,k/K',c/C).
 \tag{5.1}
$$

Include fixed smooth cutoffs in $z_1,z_2$ that are one on the two coefficient supports. The support of $W_M$ gives fixed positive bounds on $z_3$. The change to the positive first index uses $S(-m,-n;c)=S(m,n;c)$. Integration by parts in $W_A$ gives the individual frequency cutoff with padding $\chi/2$. Absorbing dyadic overlaps into $\chi$ yields $K'\ll Kq^\chi$. For a fixed power saving in the discarded tail, the number of derivatives needed is finite, since all remaining lengths and counts are bounded by fixed powers of $q$.

Set $Y=4\pi\sqrt{PVK'}/C$, and define

$$
 \begin{aligned}
 W^\sharp(z_1,z_2,z_3)
   &=\frac{\sqrt{z_1z_2}}{z_3}
     W\!\left(z_1,z_2,\frac{\sqrt{z_1z_2}}{z_3}\right),\\
 \phi_{\xi,\xi'}(y)
   &=\iint W^\sharp(z_1,z_2,y/Y)e(-z_1\xi-z_2\xi')\,dz_1\,dz_2 .
 \end{aligned}
 \tag{5.2}
$$

Fourier inversion writes the sum with weight (5.1) as $C$ times the integral against the separated coefficients $A_n e(n\xi/V)$ and $\psi_2(k/K')e(k\xi'/K')$ of

$$
 \sum_{Q_c\mid c}\frac{S(Pn,\varsigma k;c)}{c}\,
       \phi_{\xi,\xi'}(4\pi\sqrt{Pnk}/c).
 \tag{5.3}
$$

The factor $C$ follows because the prefactor in the first line of (5.2), at $y=4\pi\sqrt{Pnk}/c$, is $c/C$. For each pair of nonnegative integers $B,i$,

$$
 \operatorname{supp}\phi_{\xi,\xi'}\subset [c_1Y,c_2Y],
 \qquad
 Y^i\|\phi_{\xi,\xi'}^{(i)}\|_\infty
 \ll_{B,i} (1+|\xi|)^{-B}(1+|\xi'|)^{-B},
 \tag{5.4}
$$

with fixed $0<c_1<c_2$. The chain rule gives this estimate by integrating by parts in the two Fourier variables. Every derivative of the Poisson factor introduces at most one extra power of $K'/K$, which is absorbed by the Schwartz seminorms of $\widehat W_A$ because $z_2/z_3$ is bounded above and below. Thus there is no loss in (5.4) from the fixed padding in $K'$. This is the separation in [P6, (Sp.2)–(Sp.3)].

Use the inverse Kuznetsov formula at the cusp $\infty$ of $\Gamma_0(Q_c)$, with trivial character and width-one scaling. For Maass forms let $\rho_f(n)$ be the coefficient of $W_{0,it_f}(4\pi|n|y)e(nx)$. For holomorphic weight $\mathfrak k$ let $a_f(n)$ be the coefficient of $e(nz)$. The normalized coefficients in the inverse formula are

$$
 R_f(n)=\sqrt{|n|}\rho_f(n)
 \quad\text{or}\quad
 R_f(n)=
 \left(\frac{\Gamma(\mathfrak k)}{(4\pi)^{\mathfrak k-1}}\right)^{1/2}
 n^{-(\mathfrak k-1)/2}a_f(n),
 \tag{5.5}
$$

respectively, with orthonormal bases for the unnormalized hyperbolic measure. For Eisenstein series put $R_{\mathfrak a}(n,u)=\sqrt{|n|}\rho_{\mathfrak a}(n,u)/\sqrt{\cosh(\pi u)}$, with the incoming constant term normalized to one. For any compactly supported $\phi=\phi_{\xi,\xi'}$ define

$$
 \begin{aligned}
 \dot\phi(\mathfrak k)&=i^{\mathfrak k}\int_0^\infty J_{\mathfrak k-1}(y)\phi(y)\frac{dy}{y},\\
 \mathcal B_+(u)&=\frac{i}{2\sinh(\pi u)}
       \int_0^\infty \bigl(J_{2iu}(y)-J_{-2iu}(y)\bigr)\phi(y)\frac{dy}{y},\\
 \mathcal B_-(u)&=\frac{2}{\pi}\cosh(\pi u)
       \int_0^\infty K_{2iu}(y)\phi(y)\frac{dy}{y}.
 \end{aligned}
 \tag{5.6}
$$

The value at $u=0$ is by continuity. For $m,n>0$, the transform of the Kloosterman sum with indices $m,\varsigma n$ is

$$
 \begin{aligned}
 &\sum_{Q_c\mid c}\frac{S(m,\varsigma n;c)}{c}\,
       \phi(4\pi\sqrt{mn}/c)\\
 &\quad=
 \frac{\mathbf 1_{\varsigma=+1}}{\pi}
   \sum_{\mathfrak k\in 2\mathbb Z_{>0}}\dot\phi(\mathfrak k)
   \sum_{f\in\mathcal B_{\mathfrak k}(Q_c)}\overline{R_f(m)}R_f(n)\\
 &\qquad+
 4\pi\sum_{f\in\mathcal B_{\rm M}(Q_c)}
   \frac{\mathcal B_{\varsigma}(t_f)}{\cosh(\pi t_f)}
          \overline{R_f(m)}R_f(\varsigma n)\\
 &\qquad+
 \int_{\mathbb R}\mathcal B_{\varsigma}(u)
   \sum_{\mathfrak a}\overline{R_{\mathfrak a}(m,u)}
          R_{\mathfrak a}(\varsigma n,u)\,du .
 \end{aligned}
 \tag{5.7}
$$

Here $\mathcal B_{\mathfrak k}(Q_c)$ and $\mathcal B_{\rm M}(Q_c)$ are orthonormal cuspidal bases. Formula (5.7) is [BHM, (2.10)–(2.12)] in (5.5). The induced Hecke basis gives the same continuous pairing as the cusp basis by unitarity [BHM, §2.1.1]. Reflection at $\infty$ acts by a sign on Maass newforms of definite parity and commutes with dilation. On the continuous spectrum it preserves the quadratic norms by unitarity. The spectral estimates therefore apply to both signs. The constant eigenfunction has zero coefficients at the indices in (5.7).

### 5.2. The Bessel scale and the discrete sieve

For a nonnegative even $B$ let $M_{\phi,B}=\max_{i\le B+1}Y^i\|\phi^{(i)}\|_\infty$, and put $Z=1+Y$. For the regular spectrum let $T_*$ denote $|u|$ or the holomorphic weight. The estimates used below are

$$
 |\mathcal B_\pm(u)|,\ |\dot\phi(\mathfrak k)|
 \ll_B M_{\phi,B}\,\frac{1+|\log Y|}{Z}
           \min\!\left(1,\left(\frac{Z}{1+T_*}\right)^B\right),
 \tag{5.8}
$$

where the minimum uses $M_{\phi,0}\le M_{\phi,B}$. To see this for $B=0$, one integration by parts gives
$\left|\int \phi(y)e^{-wy}\,dy/y\right| \ll M_{\phi,0}\min(1,(Y|w|)^{-1})$ for $\Re w\ge0$. The integer-order $J$ representation uses $w=\pm i\sin v$. For the same-sign Maass kernel use the connection formula

$$
 \frac{i(J_{2iu}(y)-J_{-2iu}(y))}{2\sinh(\pi u)}
   =\frac{K_{2iu}(iy)+K_{2iu}(-iy)}{\pi}.
$$

Taking the boundary limits of the $K$ representation from the right half-plane gives $w=\pm i\cosh v$. For the opposite sign use evenness in $u$, take $u\ge0$, and shift the $K$ integral in $v$ by $i\pi/2$. The factor $e^{-\pi u}\cosh(\pi u)$ is bounded. To justify the shift, first move to $v+i\alpha$ with $0<\alpha<\pi/2$. The vertical sides vanish before taking $\alpha\uparrow\pi/2$, and $|\cosh(v+i\alpha)|\ge|\sinh v|$ provides the integrable majorant after integration in $y$. The integrals of $\min(1,(Y|\sin v|)^{-1})$ on a finite period and of the two hyperbolic analogues are $O((1+|\log Y|)/Z)$. This follows by splitting at distance $Y^{-1}$ from each simple zero for $Y\ge1$, and at $|v|\asymp 1+|\log Y|$ for the hyperbolic integrals with $Y<1$.

For $B>0$, transfer $B/2$ applications of the Bessel differential operator in $dy/y$ to $\phi$. The operators are $(y\partial_y)^2+y^2$ for $J$ and $(y\partial_y)^2-y^2$ for $K$, with eigenvalues $(\mathfrak k-1)^2$ or $-4u^2$. There are no boundary terms by (5.4). The transferred function has first scaled seminorm $O_B(Z^B M_{\phi,B})$, giving (5.8) for $T_*>1$. The range $T_*\le1$ follows from $B=0$. This proves the bound of [P6, (Sp.8)] in the normalization above.

For the exceptional parameter $u=i\theta$ with $0<\theta\le\nu=7/64$ [KS], one has

$$
 |\mathcal B_\pm(i\theta)|
 \ll M_{\phi,0}(1+|\log Y|)(1+Y^{-2\nu}).
 \tag{5.9}
$$

For $y\le1$, split the integral for $K_{2\theta}(y)$ at $v=\log(2/y)$. The earlier part is $O((1+|\log y|)y^{-2\theta})$. Translate the lower limit of the tail to zero to majorize the integrand by a constant times $y^{-2\theta}\exp(2\nu v-e^v)$ for $v\ge0$. For the $J$-difference, the mean value theorem in the order and $\sin(\pi\theta)\asymp\theta$ reduce to an order derivative. For real order $|\alpha|\le2\theta$, the power series gives the bound $O((1+|\log y|)y^{-2\theta})$, since the factorial decay is uniform after differentiating the coefficients. For $y\ge1$, the $K$ integral is bounded, and Schläfli's integral for the order derivative of $J$ has a bounded finite-interval part and a tail dominated by $O((1+v)\exp(2\nu v-\sinh v))$. This gives (5.9) uniformly as $\theta\downarrow0$.

At primitive level $Q_0\mid Q_c$, let $u_0,v_0\mid Q_c/Q_0$ be the dilations in the two coefficient slots. Their joint multiplier is

$$
 O_\varepsilon\!\left(q^\varepsilon\frac{Q_0}{Q_c}\sqrt{u_0v_0}\right).
 \tag{5.10}
$$

Indeed the level-index normalization on each side contributes the square root of the ratio of the two congruence-group indices. The ratio of the factors $\prod_{p\mid Q_0}(1+1/p)$ and $\prod_{p\mid Q_c}(1+1/p)$ is at most one. The normalized coefficient at index $m$ under dilation by $u_0$ is $\sqrt{u_0}R_f(m/u_0)\mathbf 1_{u_0\mid m}$, by (5.5). For holomorphic weight the corresponding form is $u_0^{\mathfrak k/2}f(u_0z)$. The orthonormal oldform coefficients in the level-normalized dilations are $O_\varepsilon(q^\varepsilon)$ [BM, §6] [KY, §3.5]. Bound these coefficients in absolute value before the two spectral squares to obtain sequences independent of the newform. The number of levels, oldform basis indices and dilations is divisor-bounded.

Because $(P,Q_c)=1$, the first dilation requires $u_0\mid n$. At $l=n/u_0$, Möbius inversion in the unramified Hecke identity gives

$$
 R_f(Pl)=\sum_{r_M\mid(P,l)}\mu(r_M)\lambda_f(P/r_M)R_f(l/r_M).
 \tag{5.11}
$$

Fix $r_M$. The first spectral square is at the single index $P/r_M$. On the surviving indices $u_0r_M\mid n$ and $v_0\mid k$, put $l_1=n/(u_0r_M)$ and $l_2=k/v_0$, where $k$ is the absolute second Poisson frequency. In the second square the two remaining Hecke factors are grouped by
$\lambda_f(l_1)\lambda_f(l_2)=\sum_{f_0\mid(l_1,l_2),\,(f_0,Q_0)=1}\lambda_f(l_1l_2/f_0^2)$, using the principal character in the newform Hecke relation. The two normalized first coefficients give $|R_f(1)|^2$. Thus, with the appropriate spectral measure and after discarding bounded oldform multipliers, Cauchy–Schwarz acts on the product of $R_f(P/r_M)$ and $\sum_m d_{\rm seq}(m)R_f(m)$. Here $d_{\rm seq}$ is the grouped sequence, including the two Fourier phases. It has length at most $O(VK'/(u_0v_0r_M))$ and satisfies

$$
 \|d_{\rm seq}\|_2\ll_\varepsilon
 q^\varepsilon(K'/v_0)^{1/2}\|A_{u_0r_M\cdot}\|_2 .
 \tag{5.12}
$$

For a fixed $f_0$, the grouping is multiplicative convolution with lengths at most $V/(u_0r_Mf_0)$ and $K'/(v_0f_0)$. Cauchy–Schwarz over the divisors of each resulting index bounds its square norm by $q^\varepsilon K'/(v_0f_0)$ times the square norm of the subsequence on multiples of $u_0r_Mf_0$. Summing the norms over $f_0$ and applying Cauchy–Schwarz gives a harmonic sum in $f_0$ and a divisor multiplicity for each coefficient of $A_{u_0r_M\cdot}$. Both costs are absorbed in $q^\varepsilon$.

For $T_*\le U$, $U\ge1$, the discrete large sieves at $\infty$ bound the two squares by

$$
 \begin{aligned}
 &q^\varepsilon U^\varepsilon(U^2+D_1^{\rm sz}),\qquad
 q^\varepsilon U^\varepsilon(U^2+D_2^{\rm sz})\|d_{\rm seq}\|_2^2,\\
 &D_1^{\rm sz}=\frac{\sqrt{P/r_M}}{Q_0},\qquad
 D_2^{\rm sz}=\frac{VK'}{u_0v_0r_MQ_0}.
 \end{aligned}
 \tag{5.13}
$$

Use the singleton bound [Pas, Lemma G] with $(P/r_M,Q_0)=1$ and the sequence bound [DI, Theorem 2] [Pas, Lemma H]. The cusp parameter is $1/Q_0$. If the sequence covers several dyads, apply the sieve on each and Cauchy–Schwarz over the $O(\log q)$ dyads. Both are positive squares, so a newform subset is bounded by the full square at $Q_0$. On the exceptional spectrum use $U=1$, by [Pas, (3.28) with $X=1$ and Lemma H]. In the continuous pairing, the Hecke basis gives $|\lambda_u(P/r_M)|\le\tau(P/r_M)$. Apply the continuous large sieve in the two remaining slots, of lengths $V/r_M$ and $K'$, at level $Q_c$. The full continuous factor at regular cutoff $U$, apart from $q^\varepsilon U^{2+\varepsilon}$, is

$$
 (K')^{1/2}\|A\|_2(1+V/Q_c)^{1/2}(1+K'/Q_c)^{1/2}.
 \tag{5.14}
$$

All continuous spectral parameters are real.

For the discrete spectrum the two sieves must be combined in their additive form (5.13). For every $U\ge1$ and $D_1^{\rm sz},D_2^{\rm sz}\ge0$,

$$
 \sqrt{U^2+D_1^{\rm sz}}\sqrt{U^2+D_2^{\rm sz}}
 \le\sqrt{1+D_1^{\rm sz}}\bigl(U^2+U\sqrt{D_2^{\rm sz}}\bigr).
 \tag{5.15}
$$

The first square root is at most $U\sqrt{1+D_1^{\rm sz}}$, and the second is at most $U+\sqrt{D_2^{\rm sz}}$. Equality at $D_1^{\rm sz}=D_2^{\rm sz}=0$ shows that the constant $1$ is optimal. In the four-term expansion of the alternative upper bound $(U+\sqrt{D_1^{\rm sz}})(U+\sqrt{D_2^{\rm sz}})$, the terms $U^2$ and $U\sqrt{D_1^{\rm sz}}$ belong to the common diagonal. The terms $U\sqrt{D_2^{\rm sz}}$ and $\sqrt{D_1^{\rm sz}D_2^{\rm sz}}$ belong to the density contribution. The first pair is bounded by $\sqrt2 U^2\sqrt{1+D_1^{\rm sz}}$, and the second by $\sqrt2 U\sqrt{1+D_1^{\rm sz}}\sqrt{D_2^{\rm sz}}$. In (5.15) the common diagonal and the density contributions are bounded by $U^2\sqrt{1+D_1^{\rm sz}}$ and $U\sqrt{1+D_1^{\rm sz}}\sqrt{D_2^{\rm sz}}$, respectively.

Use the full cutoff $U=Z$ for $T_*\le Z$ and cutoffs comparable to $2^mZ$ on the higher dyads. Equivalently one may sum dyadic bounds below $Z$. For the layer exponent $p_{\rm lay}=1,2$ and $0<\varepsilon<1$, (5.8) with $B=0,4$ gives

$$
 \frac1Z\sum_{U\ {\rm dyadic}}U^{p_{\rm lay}+\varepsilon}
             \min\{1,(Z/U)^4\}
 \ll \frac{Z^{p_{\rm lay}+\varepsilon}+
          Z^4\sum_{m\ge0}(2^mZ)^{p_{\rm lay}-4+\varepsilon}}{Z}
 \ll_\varepsilon Z^{p_{\rm lay}-1+\varepsilon}.
 \tag{5.16}
$$

The factor $M_{\phi,4}(1+|\log Y|)$ is common. The length bounds $V\ll JD_s/g_0$, $K'\ll (C/A')q^\chi$ and $Q_c\asymp D_s^2/g_0$ give

$$
 Y^2\ll q^{j-c_*+\chi}\ll q^{h+O(\chi)} .
 \tag{5.17}
$$

The retained $Y$ and $Y^{-1}$ are both polynomially bounded, so $Z^\varepsilon(1+|\log Y|)$ is absorbed after reducing the divisor-loss exponent. The $p_{\rm lay}=1$ sum therefore costs $q^\varepsilon$, while $p_{\rm lay}=2$ costs $q^\varepsilon Z$. The exceptional bound (5.9) at $U=1$ applies to the unit and length terms individually. In particular their combined discrete bound, apart from (5.10), is

$$
 \ll_\varepsilon q^\varepsilon M_{\phi,4}
       (K'/v_0)^{1/2}\|A_{u_0r_M\cdot}\|_2
       \sqrt{1+D_1^{\rm sz}}\,(1+Y^{-2\nu})
       \bigl(Z+\sqrt{D_2^{\rm sz}}\bigr).
 \tag{5.18}
$$

The $Z$ term pays $h/4$ after the external Type II square root, up to padding and arbitrarily small powers. The continuous estimate (5.14) uses $p_{\rm lay}=2$ in (5.16) and pays the same $h/4$. Equation (5.4) permits integration of these bounds over both Fourier variables.

### 5.3. The spectral exponents

Write $S,G,Q,Q_0^\flat,U_0,V_0,R_M,X_V,K_V$ for the base-$q$ logarithms of $s,g_0,Q_c,Q_0,u_0,v_0,r_M,V,K'$, respectively. Use exact exponent inequalities first, with fixed support constants, padding and divisor losses restored at the end. The constraints are

$$
 \begin{gathered}
 Q=2t-2S-G,\qquad S+G\le t,\qquad
 0\le X_V\le X_0=j+t-S-G,\\
 0\le K_V\le K_0+\chi,\qquad K_0=b'+t-a'-2S-G,\qquad
 Q_0^\flat+U_0,\ Q_0^\flat+V_0\le Q,\qquad R_M\ge0.
 \end{gathered}
 \tag{5.19}
$$

For $B_1'$ measuring the power of $Y^{-2}$, put the following bounds. In particular $D_1$ is an exponent upper bound for $1+D_1^{\rm sz}$. The exact positive-part exponent is $((1-S)/2-R_M/2-Q_0^\flat)_+$, which is at most $D_1$ since $R_M\ge0$.

$$
 \begin{gathered}
 R_{\rm fib}=(j-t+S+G)_+,\qquad m_2=\min(2j+R_{\rm fib},X_V+2R_{\rm fib}),\\
 D_1=((1-S)/2-Q_0^\flat)_+,\qquad
 B_1'=(2(Q+b'-t)-(1-S)-X_V-K_V)_+,\\
 \alpha_0=(j-t)_+,\qquad \mathfrak B=2(t-b'-2S-G).
 \end{gathered}
 \tag{5.20}
$$

The fibre estimate of §4 gives $\|A\|_2^2\ll q^{m_2+\varepsilon}$. Here $R_{\rm fib}\le S+G+\alpha_0$, and $X_0-Q=j-t+S$ gives $(X_0-Q)_+\le S+\alpha_0$. The product of the Cauchy–Schwarz, Poisson and separation prefactors after squared normalization is

$$
 \frac{A'M_0(A'/C)C}{(A'B')^2}=\frac1{D_0 B'}.
 \tag{5.21}
$$

On a $g_0$-dyad there are $O(D_0^2/(s^2q^G))$ short-factor pairs. Equation (5.21) and this count give $\mathfrak B$ in four times the final exponent, before the Bessel scale factor and the moment normalization. We use four times the exponent because of the square roots in the sieves and the external Type II square root. The factor $d^{-1}$ stays outside every exponent.

For either discrete term the additional common part is
$2(Q_0^\flat-Q)+U_0+V_0+D_1+2\nu B_1'$.
The further additions from the unit and length terms of (5.18) are respectively

$$
 K_V-V_0+m_2,\qquad
 2K_V+X_V+m_2-U_0-2V_0-R_M-Q_0^\flat .
 \tag{5.22}
$$

For the unit term,

$$
 2(Q_0^\flat-Q)+U_0+D_1
 \le ((1-S)/2-Q)_+
 \le (1/2-2t)_++3S/2+G.
 \tag{5.23}
$$

For the first inequality set $z=Q-Q_0^\flat\ge0$, use $U_0\le z$, and apply $-z+(w+z)_+\le w_+$ with $w=(1-S)/2-Q$. The second follows from (5.19). Move $K_V$ to $K_0+\chi$, since its net slope is at least $1-2\nu>0$. Replacing $K_0+\chi$ by $K_0$ in the resulting expression costs at most $O(\chi)$, including when $K_0$ is negative. At $K_0$ one has $B_1'=(c_*-j+X_0-X_V)_+$.

The maximum of $m_2+2\nu B_1'$ is at $X_V=2j-R_{\rm fib}$ by the slopes on the two sides of this point. To check its feasibility for all $j,t$, put $w=t-S-G\ge0$. Then $X_0=j+w$, $R_{\rm fib}=(j-w)_+$, and $2j-R_{\rm fib}=\min(2j,j+w)$ lies in $[0,X_0]$ for $j\ge0$. At this point $X_0-X_V=(w-j)_+\le(t-j)_+$. Substitution of (5.23) and $R_{\rm fib}\le S+G+\alpha_0$ leaves $-7S/2-G$ in addition to the common diagonal bound below.

For the length term, use $Q_0^\flat+D_1\le Q+((1-S)/2-Q)_+$ and $m_2\le2j+S+G+\alpha_0$. Move both $X_V,K_V$ to their upper endpoints. The net slopes from $X_V+2K_V+2\nu B_1'$ are at least $1-2\nu$ and $2-2\nu$ and $m_2$ is nondecreasing. At the unpadded endpoints $B_1'=(c_*-j)_+$. The second bound of (5.23) now leaves the nonpositive terms $-9S/2-2G-V_0-R_M$.

For the continuous spectrum, (5.14) and the fibre bound give

$$
 \mathfrak B+2j+R_{\rm fib}+K_V+(X_V-Q)_++(K_V-Q)_+.
 \tag{5.24}
$$

This is nondecreasing in both endpoint variables. We use $(K_0-Q)_+=(b'-a'-t)_+$, $(X_0-Q)_+\le S+\alpha_0$, and the bound for $R_{\rm fib}$ above. The terms $-4S-2G$ remaining after substitution are nonpositive. Thus the three estimates before the Bessel scale and the moment normalization are

$$
 \begin{array}{c|l}
 \text{Contribution}&\text{bound in four times the exponent}\\ \hline
 \text{Discrete density}
   &3j+3t-2a'+(1/2-2t)_++2\nu(c_*-j)_++\alpha_0\\
 \text{Discrete common diagonal}
   &2j+3t-a'-b'+(1/2-2t)_+
                    +2\nu(c_*-j)_++2\nu(t-j)_++\alpha_0\\
 \text{Continuous spectrum}
   &2j+3t-a'-b'+(b'-a'-t)_++2\alpha_0 .
 \end{array}
 \tag{5.25}
$$

At fixed $t$, these expressions increase in $j$ with slope at least $2-4\nu$. At fixed $j$, they are nondecreasing in $t$. In the first two rows the slope before the $\alpha_0$ addition is at least $1$, and in the last it is at least $2$. The $\alpha_0$ terms can reduce these slopes by at most $1,1,2$, respectively. This permits $t=b'/2$ over the entire Type II range. Using the upper frequency bound $j\le c_*+h$ gives at this endpoint

$$
 j-b'/2
 \le \frac32\kappa-1-\frac32(y+\delta_d)+r
 \le -\frac1{11}
 \tag{5.26}
$$

in the unpadded spectral region, since $r\le4e\le1/11$ and $\kappa\le6/11$. Hence $\alpha_0=0$ at the endpoint. This upper bound still has a fixed negative margin after the small enlargement by $\lambda$ and the frequency padding. The $j$ endpoint can be written $\max(0,c_*+h)$, after paying $O(\chi)+o(1)$. If $c_*+h<0$ on a retained block, its absolute size is already $O(\chi)+o(1)$. At $t=b'/2$ the terms $(c_*-j)_+$ and $(b'-a'-t)_+$ vanish, using $h\ge0$ and $a'>b'/2$. Also $(t-j)_+\le b'/2$.

Add the moment normalization $-h/2-|r|/2$. The unit and continuous terms also pay $h/4$ from (5.17). Writing $F$ for the final exponent, the bounds at the endpoints become

$$
 \begin{aligned}
 F_{\rm dens}&\le \frac{a'}4+\frac{9b'}8-\frac34+
       \frac{(1/2-b')_+}{4}+\frac h4-\frac{|r|}2,\\
 F_{\rm diag}&\le \frac{a'}4+\frac{5b'}8-\frac12+
       \frac{(1/2-b')_+}{4}+\frac h4-\frac{|r|}2+\frac{\nu b'}4,\\
 F_{\rm cont}&\le \frac{a'}4+\frac{5b'}8-\frac12+
       \frac h4-\frac{|r|}2 .
 \end{aligned}
 \tag{5.27}
$$

In the spectral region $b\ge\kappa-e\ge23/44$ at zero allowance, and this remains $>1/2$ with the small allowance. Hence $(1/2-b')_+\le\delta_d$. Substitute $a'=\kappa-x-\delta_d$, $b'=\kappa-y-\delta_d$ and $h=x-y+r$ in (5.27) to obtain

$$
 \begin{aligned}
 F_{\rm dens}&\le
    \frac{11\kappa-6}{8}
    -\frac{11y}{8}+\frac r4-\frac{|r|}{2}-\frac{9\delta_d}{8},\\
 F_{\rm diag}&\le
    \frac{7\kappa-4}{8}+\frac{\nu\kappa}{4}
    -\left(\frac78+\frac{\nu}{4}\right)y
    +\frac r4-\frac{|r|}{2}
    -\left(\frac58+\frac{\nu}{4}\right)\delta_d,\\
 F_{\rm cont}&\le
    \frac{7\kappa-4}{8}
    -\frac{7y}{8}+\frac r4-\frac{|r|}{2}-\frac{7\delta_d}{8}.
 \end{aligned}
 \tag{5.28}
$$

The $x$-terms cancel in all three bounds. Each displayed remainder is nonpositive. At $\kappa=6/11$ the resulting upper bounds are $0,-1/128,-1/44$, respectively. The derivation uses only piecewise affine operations with finitely many slopes, so the fixed support constants give $o(1)$ and the endpoint padding gives $O(\chi)$ in the exponents. The number of dyads is logarithmic, the remaining discrete choices in (5.10)–(5.13) are divisor-bounded, and $\sum_{d\le X}d^{-1}\ll\log q$. These costs are absorbed for each fixed $\kappa<6/11$.

A sharper zero-loss common diagonal bound follows by retaining $t-j=1-3b'/2-r>0$ in (5.25) at $t=b'/2,\ j=c_*+h$. In the common diagonal inequality of (5.27), replace $\nu b'/4$ by $(\nu/2)(1-3b'/2-r)$. Substitution as in (5.28) then gives

$$
 F_{\rm diag}\le\frac{7\kappa-4}{8}
     +\frac{\nu}{2}(1-3\kappa/2)
     -\left(\frac78-\frac{3\nu}{4}\right)y
     +\left(\frac14-\frac{\nu}{2}\right)r-\frac{|r|}{2}
     -\left(\frac58-\frac{3\nu}{4}\right)\delta_d .
\tag{5.29}
$$

The residual terms are nonpositive. At $6/11$, the resulting upper bound is $-9/704$.

## 6. Recombination and the window theorem

### 6.1. Recombination at real height

We work on $|z|=\ell^{-1}$ at real $|t|\le q^\xi$. Return the exact first zero frequencies of (2.8) to the original orientation. In each block and each approximate-functional-equation branch let $\mathfrak C$ denote the unrestricted integer sum with both original coefficient windows, both moment windows, and the branch weight. Let $\mathfrak C_{\rm cont}$ replace the sums over $m,n$ in $\mathfrak C$ by the corresponding integrals. We show that the signed zero frequency on $\mathcal A_3$ is

$$
\frac{1+\epsilon_p}{q}\mathfrak C_{\rm cont}+\mathfrak Z_{\rm reg},\tag{6.1}
$$

and evaluate the sum of $\mathfrak Z_{\rm reg}$ together with the true diagonal. We give the calculation for the direct branch. Substituting $(-\beta,-\alpha)$ and multiplying by $X_p(\alpha,\beta)$ gives the other branch.

Let $\phi(y)$ be the fixed smooth partition function for the moment variables and $\widetilde\phi(u)=\int_0^\infty\phi(y)y^u\,dy/y$. For $\gcd(a_0,b_0)=1$ write the original coefficients at $da_0,db_0$. In the exact Poisson zero term use $m=b_0 x$, $n=\sigma(a_0x-qr_0/b_0)$, and then $x=q|r_0|y/(a_0b_0)$. With $u,v$ the Mellin variables of the two moment windows, put

$$
U=\tfrac12+\alpha+s+u,\qquad
V=\tfrac12+\beta+s+v,\qquad Z=U+V-1.
$$

The pairs $(\sigma,\operatorname{sgn}r_0)=(1,1),(1,-1),(-1,1)$ give the beta integrals of $y^{-U}(y-1)^{-V}$ on $(1,\infty)$, $y^{-U}(1+y)^{-V}$ on $(0,\infty)$, and $y^{-U}(1-y)^{-V}$ on $(0,1)$, respectively. There is no positive support for the fourth pair. The three beta factors are

$$
B_+=\frac{\Gamma(Z)\Gamma(1-V)}{\Gamma(U)},\qquad
B_-=\frac{\Gamma(Z)\Gamma(1-U)}{\Gamma(V)},\qquad
B_0=\frac{\Gamma(1-U)\Gamma(1-V)}{\Gamma(1-Z)}.\tag{6.2}
$$

Set $H_1=B_++\epsilon_p B_0/2$ and $H_2=B_-+\epsilon_p B_0/2$. The common factor of the two Mellin integrands, with the coefficient windows implicit, is

$$
\mathcal A(s,u,v)=
\frac{\omega_1(da_0)\overline{\omega_2(db_0)}}{da_0b_0}
\widetilde\phi(u)\widetilde\phi(v)M^uN^v
\frac{\mathcal G_p(s;\alpha,\beta)}{s}
\left(\frac q\pi\right)^s
\left(\frac q{a_0}\right)^{-(U-1/2)}
\left(\frac q{b_0}\right)^{-(V-1/2)}.\tag{6.3}
$$

Each term of displacement magnitude $m_0\ge1$ contributes $\mathcal A H_j m_0^{-Z}$ integrated with the measures $ds\,du\,dv/(2\pi i)^3$. On the initial lines $(\Re s,\Re u,\Re v)=(\eta,0,\eta)$ for $H_1$ and $(\eta,\eta,0)$ for $H_2$, we have $\Re U,\Re V<1$ and $\Re Z>0$. Hence the beta integrals and the window inversions are valid. For each branch and sign the original window integral vanishes for all sufficiently large displacements. Stirling bounds the beta factors by powers of their arguments on the chosen lines, since the exponential terms are bounded by the triangle inequality. Together with the Gaussian and the rapid decay of $\widetilde\phi$ this justifies the contour integrals and their rearrangements, with fixed powers of $1+|t|$.

Consider $H_1$. Move $s$ to $\Re s=1/2-\eta/3$ separately for each displacement magnitude. The crossed pole $V=1$ has $s$-residue factor $-c$, with $c=1+\epsilon_p/2$. At this pole $Z=U$, so the other beta factors in the residue cancel identically and the residue is holomorphic in $u$ between $0$ and $2\eta$ before the displacement sum. Move its $u$-line to $2\eta$. Now both right-contour expressions have $\Re Z>1$. Sum the resulting right contour and residue over all displacements, including the ones whose initial window integrals vanish. This inserts $\zeta(Z)$ by absolute convergence. Move the right $s$-line back to $\eta$ with $\zeta(Z)$ present. The new $V=1$ residue uses $\Re u=0$, and the pole $Z=1$ is also crossed. In particular the difference of the two gamma-residue terms is $c$ times the integral on $\Re u=2\eta$ minus the one on $\Re u=0$, at $s=1/2-\beta-v$, with the factor $\zeta(U)$ in both. The signs follow from $\int_{\rm right}-\int_{\rm left}=2\pi i\sum\operatorname{Res}$ for upward-oriented lines.

The $u$-pole of this difference is at $u=v-\alpha+\beta$. At its residue both $U$ and $V$ equal one, and the arithmetic factor in (6.3) becomes $\omega_1(da_0)\overline{\omega_2(db_0)}/(dq\sqrt{a_0b_0})$. The remaining factors are exactly the Mellin integrand of the unrestricted double integral divided by $q$. Indeed its two moment integrals at fixed $s$ are

$$
M^{1/2-\alpha-s}\widetilde\phi(1/2-\alpha-s)\,
N^{1/2-\beta-s}\widetilde\phi(1/2-\beta-s),
$$

and $v=1/2-\beta-s$ identifies the remaining measure after reversing the line. One may move the continuum integral in $s$ to $\Re s=\eta$ since its other factors are regular in the intervening positive strip. Therefore this difference contributes $c\,\mathfrak C_{\rm cont}/q$. Exchanging $u,v$ and $\alpha,\beta$ in this contour argument gives a second copy of the same continuum term from $H_2$.

On $Z=1$, the beta factors reduce to $H_1=2/(\alpha-\beta+u-v)$ and $H_2=-2/(\alpha-\beta+u-v)$ away from the common pole at $U=V=1$. The $s$-residue of $\zeta(Z)$ is $1/2$. Put $w=u+v$, so $\Re w=\eta$ in both residues. At each $w$ the difference of the two $u$-lines is the line $\Re u=0$ minus the line $\Re u=\eta$, across $u=(w-\alpha+\beta)/2$. Its residue has the negative sign and the factor $1/2$ from $(\alpha-\beta+2u-w)^{-1}$. The change $dw=2\,dv$ at the pole cancels that factor. The $Z=1$ residues combined thus contribute $-\mathfrak C_{\rm cont}/q$. The multiplier is $2c-1=1+\epsilon_p$, proving (6.1). The term $\mathfrak Z_{\rm reg}$ consists of the two integrals of $\mathcal A H_j\zeta(Z)$ back on the initial lines.

To cancel the principal subtraction, compare the continuum and integer terms on $\Re s=\eta$ by Euler summation. A fixed smooth normalized cutoff in a variable of scale $M$ incurs one relative scale factor $M^{-1}$ in the absolute bound, with a constant depending on a first derivative of the smooth weight. For example $\sum_m m^{u-1}\phi(m/M)=M^u\widetilde\phi(u)+O((1+|u|)M^{\Re u-1})$. In the unrestricted term all such derivatives have a fixed polynomial cost in $1+|t|+|\Im s|$. Consequently, on $\mathcal A_3$, (2.6) gives

$$
\frac{|\mathfrak C_{\rm cont}-\mathfrak C|}{q}
\ll (1+|t|)^C q^{\kappa-1/2+O(\eta_1)+\varepsilon}(M^{-1}+N^{-1})
\ll (1+|t|)^C q^{4\kappa-5/2+8\delta+O(\eta_1)+\varepsilon}.\tag{6.4}
$$

On $\mathcal A_{2,<}$ the zero term from (2.5) only replaces the $n$-sum. Its Euler error is $O((1+|t|)^C q^{-1+O(\eta_1)+\varepsilon}\sqrt{ABM/N})$, which is $O((1+|t|)^C q^{-1/2-4\delta+O(\eta_1)+\varepsilon})$ by the easy-region inequalities. The exchanged bound holds on $\mathcal A_{2,>}$. On $\mathcal A_1$ the principal subtraction itself is $O((1+|t|)^C q^{-\delta+O(\eta_1)+\varepsilon})$ by the product bound. Thus (6.1) and the two easy-region zero frequencies cancel the principal subtraction up to power-saving errors.

We extend the sum of $\mathfrak Z_{\rm reg}$ to the full geometric grid of $M,N$. On lines of real parts $(\lambda,\mu,\nu)=(\Re s,\Re u,\Re v)$ with $\Re U,\Re V<1$, $0<\Re Z<1$, and $\lambda>0$, its absolute scale bound is

$$
(1+|t|)^C q^{-\lambda-\mu-\nu+\varepsilon}
A^{\lambda+\mu}B^{\lambda+\nu}M^\mu N^\nu.\tag{6.5}
$$

Here the $O(\ell^{-1})$ shifts in the coefficient and conductor powers have bounded cost. The sum over $d$ is convergent uniformly on the fixed lines below since the $d$-exponent apart from $-1$ is $-\Re Z<0$. Each coefficient block has polynomial size and bounded coefficient profile. Move the initial lines to each of the following triples within the same region of regularity.

$$
(\eta,\tfrac12-2\eta,\tfrac12-2\eta),\qquad
(\tfrac12-2\eta,0,-\tfrac12+3\eta),\qquad
(\tfrac12-2\eta,-\tfrac12+3\eta,0).\tag{6.6}
$$

They yield, for scales of polynomial size and bounded below by a positive constant, the bound

$$
(1+|t|)^C q^{O(\eta)+\varepsilon}
\min\!\left(\frac{\sqrt{ABMN}}q,\sqrt{A/N},\sqrt{B/M}\right).\tag{6.7}
$$

In particular the added easy regions have an error of size $O((1+|t|)^C q^{-\delta+O(\eta)+\varepsilon})$ by (2.4). For $M,N$ bounded below and $MN>Cq^{1+\eta_1}$, translate the first triple by $(L,-L,-L)$, $L>0$. This leaves $U,V,Z$ fixed and supplies $(q/(\pi MN))^L$ at the cost $O_L((1+|t|)^{L+C_0})$ in the gamma factors. Since $\eta_1>\xi$, a sufficiently large fixed $L$ gives arbitrary power accuracy after summing the geometric tails.

For small $M$, keep the exact powers of the first two choices in (6.6). The two $N$-factors are $N^{a_1}$ and $N^{-a_2}$ with $a_1=1/2-2\eta$ and $a_2=1/2-3\eta$. Their respective prefactors in (6.5) are

$$
P_1=q^{-1+3\eta}A^{1/2-\eta}B^{1/2-\eta}M^{a_1},\qquad
P_2=q^{-\eta}A^{1/2-2\eta}B^\eta.
$$

On either side of the crossing, the minimum of $P_1N^{a_1}$ and $P_2N^{-a_2}$ sums geometrically over $N$. The bound is $O(P_1^{a_2/(a_1+a_2)}P_2^{a_1/(a_1+a_2)})$. Its $M$-exponent is $a_1a_2/(a_1+a_2)>0$, and its remaining powers are $q^{-1/2+O(\eta)} A^{1/2+O(\eta)}B^{1/4+O(\eta)}$. Hence the entire small-$M$ tail is

$$
O\big((1+|t|)^C q^{3\kappa/4-1/2+O(\eta)+\varepsilon}\big).\tag{6.8}
$$

The third choice in (6.6) gives the exchanged estimate for small $N$. These bounds prove absolute convergence of the sum over the extended grid and give its two reconstruction error exponents in (6.4) and (6.8).

For completeness, the full geometric sum can be evaluated by Poisson summation in the logarithmic grid, as in [BPRZ, Lemma 4.3]. The $s$-integrals of $\mathcal A H_j\zeta(Z)$ without $M^uN^v$ are holomorphic as $u,v$ move in small strips from the initial lines to the imaginary axes with $\Re s=\eta$. The beta factors stay regular since $0<\Re Z<1$, $\Re U,\Re V<1$. The Gaussian and the two Mellin windows give a Schwartz integrand in the two imaginary coordinates. If $\lambda_0$ is the logarithmic grid step, the partition of unity implies $\widetilde\phi(2\pi i k/\lambda_0)=0$ for $k\ne0$ and $\widetilde\phi(0)=\lambda_0$, by integrating the Fourier coefficients of the periodization of $\phi(e^x)$. Thus Poisson in the two grid variables selects $u=v=0$ and cancels the lattice density factors. The coefficient partitions sum to one on integers, including the cutoff endpoints.

At $u=v=0$, the reflection and duplication formulas give

$$
H_1+H_2=\sqrt\pi\,
\frac{\Gamma(Z/2)}{\Gamma((1-Z)/2)}
\frac{\Gamma((1-U+p)/2)\Gamma((1-V+p)/2)}
{\Gamma((U+p)/2)\Gamma((V+p)/2)}.\tag{6.9}
$$

Indeed, after reflection the trigonometric numerator is $\sin(\pi U)+\sin(\pi V)+\epsilon_p\sin(\pi Z)$. Using $U+V=1+Z$, this is $4\cos(\pi Z/2)f_p(U)f_p(V)$, where $f_0(y)=\sin(\pi y/2)$ and $f_1(y)=\cos(\pi y/2)$. Applying duplication to the resulting gamma factors gives (6.9). Multiplying its first gamma ratio and $\sqrt\pi$ by $\zeta(Z)$ gives $\pi^Z\zeta(1-Z)$ by the zeta functional equation.

For any shift pair $\gamma=(\gamma_1,\gamma_2)$ in the two branches write

$$
\mathcal J_\rho(\gamma)=\frac1{2\pi i}\int_{(\rho)}
\mathcal G_p(s;\gamma)\zeta(1+\gamma_1+\gamma_2+2s)
\sum_{d,(a_0,b_0)=1}
\frac{\omega_1(da_0)\overline{\omega_2(db_0)}}{da_0^{1+\gamma_2}b_0^{1+\gamma_1}}
\left(\frac{q}{\pi a_0b_0}\right)^s\frac{ds}{s}.\tag{6.10}
$$

The true diagonal on the direct branch is $\mathcal J_\eta(\alpha,\beta)$ by $m=b_0k$, $n=a_0k$ and summation over $k$. Restoring the large-product tail to this diagonal is valid by the same approximate-functional-equation bound as in §2.1. In the direct $\mathfrak Z_{\rm reg}$ integral, the denominator gamma factors in (6.9) cancel those in the numerator of $\mathcal G_p$. The conductor factor after multiplying by $\pi^Z$ is $(q/\pi)^{-\alpha-\beta}a_0^\alpha b_0^\beta(\pi a_0b_0/q)^s$. Thus changing $s$ to $-s$ makes the direct $\mathfrak Z_{\rm reg}$ sum equal to $-X_p(\alpha,\beta)\mathcal J_{-\eta}(-\beta,-\alpha)$, where the minus sign comes from the factor $1/s$ on the upward-oriented reflected line. The reflected diagonal and zero-term sum are $X_p(\alpha,\beta)\mathcal J_\eta(-\beta,-\alpha)$ and $-\mathcal J_{-\eta}(\alpha,\beta)$ since $X_p(\alpha,\beta)X_p(-\beta,-\alpha)=1$.

The two differences of lines in (6.10) pick up only the residues at $s=0$. The potential zeta poles at $s=\pm z$ are cancelled by $G_z$, and the gamma arguments stay away from their poles on this real-height strip. The residues give $\mathcal D_p(\omega;\alpha,\beta)$ exactly. All real-height errors are uniform after choosing $\xi$ small relative to the fixed savings, since the preceding estimates involve only finitely many seminorms and fixed powers of $1+|t|$.

### 6.2. The exponent budget and the entire-window theorem

The table gives the ten bounds with frequency and geometric allowances set to zero. The last column is an evaluation of these bounds at $\kappa=6/11$, where $e=1/44$ and $\nu=7/64$. The Type I zero completion is included, since $\kappa-1+4e\le\kappa-1+4/44\le-4/11$ in the spectral range. The Type II row includes both the equal difference and the zero frequency of the second Poisson summation.

| Contribution | Exponent or admissibility bound | Value at $\kappa=6/11$ |
|:---|---:|---:|
| Type I | $(7\kappa-4)/6+2e-1/44$ | $-1/132$ |
| Type II equal difference and second Poisson zero | $(c_*-t_0')/2$ | $\le-1/264$ |
| Complete old spectral density | $(11\kappa-6)/8$ | $0$ |
| Discrete common diagonal | $(7\kappa-4)/8+\nu\kappa/4$ | $-1/128$ |
| Continuous spectrum | $(7\kappa-4)/8$ | $-1/44$ |
| Numerator Weil | $W-W_+-\rho_0$ | $\le-\rho_0$ |
| Numerator Ramanujan | $\kappa-1$ | $-5/11$ |
| Fourth-moment collision condition | $11\kappa/2-3$ | $0$ |
| Main-term recombination, Euler error | $4\kappa-5/2$ | $-7/22$ |
| Main-term recombination, small scales | $3\kappa/4-1/2$ | $-1/11$ |

The collision row controls the ratio in (3.5). The balanced fourth-moment estimate itself is bounded by $q^{-\lambda+\rho_0/4}$ on its branch of the partition, before the remaining analytic losses.

Here is a quantitative accounting in the centered scale model. In (5.25) the additions to $4F$ upon moving $K_V$ to $K_0+\chi$ are bounded above by $2\chi,\chi,2\chi$ for density, common diagonal and continuous spectrum. For the discrete rows the positive part containing $K_V$ decreases in $K_V$. Take $j=c_*+h+\chi$, which is nonnegative on retained dyads. The $\alpha_0$ terms at $t=b'/2$ vanish when $4\lambda+\chi<1/11$. At this endpoint the linear $j$-terms add $3\chi,2\chi,2\chi$ to the three bounds for $4F$. The $(c_*-j)_+$ term is zero, and $(t-j)_+\le b'/2$ still holds. Since $Y^2\ll q^{h+2\chi}$, the external Bessel cost adds at most another $\chi/2$ to each of the common diagonal and continuous exponents. The three spectral bounds in the table consequently increase by at most $5\chi/4,5\chi/4,3\chi/2$, respectively, apart from the arbitrarily small analytic and scale losses. Conditions (3.13) also preserve the absorption of $(1/2-b')_+$. Equations (4.10) and (4.14) give the explicit Type I and Type II allowances.

For each fixed $\kappa<6/11$, the density and collision margins are $(6-11\kappa)/8>0$ and $3-11\kappa/2>0$. First take $\lambda>0$ small compared with the fixed spectral margins and take $0<\rho_0<2\lambda$. Then choose the geometric loss parameter $\delta$ and the frequency padding $\chi$ sufficiently small compared with these margins, $\lambda$ and $\rho_0$. Take the contour loss $\eta$ and the product allowance $\eta_1$ small compared with $\delta$, with $\eta_1$ also large enough relative to the contour and real-height size losses for the product truncation in §2. Fix the finite derivative orders for all frequency truncations and Fourier separations, then take the height exponent $\xi>0$ small enough for every derivative bound and $\xi<\eta_1$. Divisor powers and the $o(1)$ scale changes are absorbed in the same strict margins. The exponent $D$ of the window decay can now be chosen large enough for the outer height tails and the ends of the displaced rectangles. For $\kappa<9/17$ the elementary branch described after (3.10) suffices, and the easy regions and the real-height reconstruction have their independent savings.

The remainder in (2.11)–(2.12), summed over all blocks, is now $O(q^{-\Delta})$ for some fixed $\Delta>0$, uniformly for $|z|=1/\ell$ after height integration. Indeed the dyads and the external $\sum_{d\le X}d^{-1}$ are logarithmic. The strip bound (1.4) gives a $q^{o(1)}$ height $L^1$-norm on every chosen contour because $\tau^{-1}=o(\ell)$ and $B_{\rm win}/\tau=o(\ell)$. Section 6.1 supplies (1.1) with the same power accuracy, reducing $\Delta$ if necessary. The difference of the two entire-window integrals, with shifts $(z+it,z-it)$, is holomorphic for $|z|\le1/\ell$. For the finite character sum this follows by locally uniform integration using the real-height polynomial bounds of §2. For the main term use cancellation at $z=0$ in (1.1) and the same locally uniform integration on a slightly larger circle. The maximum-modulus principle gives the bound at $z=0$. This proves Theorem 1(a), including the stated uniformity in the window family.

### 6.3. Transfer to compactly supported windows

Use the angular-frequency Fourier transform $\widehat w(\xi)=\int w(u)e^{-iu\xi}\,du$ in this subsection. Choose a real even $\vartheta\in C_c^\infty(\mathbb R)$ with $\operatorname{supp}\vartheta\subseteq[-2,2]$ and $\vartheta=1$ on $[-1,1]$. Set

$$
 L_0=\ell^{(1-b_{\rm win})/2},\qquad
 w_{L_0}(u)=\frac1{2\pi}\int_{\mathbb R}
     \widehat w(\xi)\vartheta(\xi/L_0)e^{iu\xi}\,d\xi ,
\tag{6.11}
$$

using $b_{\rm win}=0$ for fixed width. The first $D$ derivatives of the truncated transform have uniformly bounded $L^1$ norms. Integration by parts in $\xi$ gives

$$
 |w_{L_0}(u+iv)|\ll_{w,D}
       (1+|v|)^D e^{2L_0|v|}(1+|u|)^{-D}.
$$

The exponential type satisfies $2L_0/\tau=2\ell^{(1+b_{\rm win})/2}=o(\ell)$. Thus part (a) applies to the entire approximation, uniformly in $q$.

Put $\operatorname{sinc}(u)=\sin(u)/u$, with its continued value at zero. For a positive integer $K$ let

$$
  E_K(u)=\operatorname{sinc}(u-\pi/4)^{2K}
            +\operatorname{sinc}(u+\pi/4)^{2K}.
\tag{6.12}
$$

This function is real, even, entire, and strictly positive on the real axis. Its two terms have disjoint zero sets, with the removable zeros filled in. For large real $|u|$ the identity $\sin^2(u-\pi/4)+\sin^2(u+\pi/4)=1$ gives the lower bound, and the denominators give the upper bound, in $E_K(u)\asymp_K(1+|u|)^{-2K}$. The same equivalence on compact intervals follows from positivity and continuity. The sine bound and the integral representation of the sinc function near the removable points give (1.4) with $D=2K$ and $B_{\rm win}=2K$. Fix $K$ large enough for part (a).

For each fixed $J_0>0$, the derivatives through order $2K$ of $\widehat w(\xi)(1-\vartheta(\xi/L_0))$ have $L^1$ norms $O_{w,J_0,K}(L_0^{-J_0})$ by rapid decay. Fourier inversion and integration by parts give

$$
 |w(u)-w_{L_0}(u)|\ll_{w,J_0,K} L_0^{-J_0}E_K(u)
 \quad (u\in\mathbb R).
\tag{6.13}
$$

For original coefficient indices $n_1,n_2$, formula (1.2) bounds the main-term kernel by

$$
 O_\kappa\!\left((\ell+\log(2+|t|))\frac{(n_1,n_2)}{n_1n_2}\right).
$$

Indeed the digamma function on $\Re s=c_p>0$ is $O(1+\log(2+|\Im s|))$, and the reduced parts of $n_i$ are $\le X$. Summing the gcd weight gives $O((1+\log X)^3)$ by grouping by $(n_1,n_2)$ and using the harmonic sums of the two reduced indices. Hence the integral of the absolute main term against $\tau^{-1}E_K(t/\tau)$ is $O(\ell^4)$, uniformly for $0<\tau\le1$.

At $z=0$ an equal-coefficient moment is nonnegative on the real axis. Applying part (a) to $E_K$ and to each equal pair, the integral of each such moment against the positive envelope is $O(\ell^4)$. The pointwise inequality $|M_1\overline{M_2}|\le (|M_1|^2+|M_2|^2)/2$ gives the same bound for the integrated absolute mixed moment. Consequently (6.13) replaces $w_{L_0,\tau}$ by $w_\tau$ in both integrals with total error $O(L_0^{-J_0}\ell^4)$. Choose $J_0$ with $J_0(1-b_{\rm win})/2>A+4$. Together with part (a) this proves Theorem 1(b).

## 7. The upper end of the range

The regular spectral estimate that uses $Z^{1+\varepsilon}$ for both sieve terms carries an extra $h/4$ in the density row. Adding it back in (5.28) gives

$$
 \frac{11\kappa-6}{8}+\frac{x}{4}-\frac{13y}{8}
      +\frac{r-|r|}{2}-\frac{9\delta_d}{8}.
$$

Under the former condition $L\le e$ in [P20], $x\le6e$. This gives the former density envelope $(11\kappa-6)/8+3e/2=(28\kappa-15)/8$. The separated layer sum in (5.16) removes the extra $h/4$ and gives $(11\kappa-6)/8$ under the enlarged geometry. The common diagonal and continuous spectrum retain their spectral-layer cost. The gain is for the height-averaged moment with the two hard cutoffs in Theorem 1.

The gap $5/9-6/11=1/99$ remains. As a test of the density bound at $\kappa=5/9$, take the balanced formal scales $a=b=\kappa,\ r=0,\ d=1,\ t=b'/2,\ j=c_*$. The density row in (5.25), divided by four and with the moment normalization, gives $1/72$. At $\kappa=6/11$ the same test gives zero. Independently, the global collision condition (3.5) reaches zero at $6/11$, and its exponent is $1/18$ at $5/9$. At $6/11$ the proof therefore loses both of these strict margins simultaneously. The theorem quantifies over fixed $\kappa$ in the open range.

## Appendix A. Lean 4.36.0 finite certificate blueprint

The target module is `FareyGoldbach/TwistedMomentSixElevenths.lean`, with `import Mathlib` and the repository toolchain `leanprover/lean4:v4.36.0`. The companion namespace `FareyGoldbach.TwistedMoment1528` supplies a precedent for the finite arithmetic and the window types. This appendix specifies proposed declarations and analytic interfaces. Lean compilation and proof execution for the proposed module remain to be done.

### A.1. Finite input and declarations

Use $z_+=\max(z,0)$ and exact rational constants, coerced to $\mathbb R$ for real inequalities. `strictLengthChain` gives
$$
 \frac{27}{53}<\frac{15}{29}<\frac9{17}<\frac{15}{28}<\frac6{11}<\frac59,
 \qquad
 \left(\frac{12}{1537},\frac6{493},\frac3{476},\frac3{308},\frac1{99}\right)
$$
with the five adjacent differences shown in order. `constantOneSieveSplit` takes $U,D_1,D_2:\mathbb R$ with $1\le U$ and $D_1,D_2\ge0$ and proves
$$
 \sqrt{U^2+D_1}\sqrt{U^2+D_2}
 \le \sqrt{1+D_1}(U^2+U\sqrt{D_2}).
$$
Use $U^2(1+D_1)-(U^2+D_1)=(U^2-1)D_1$ and $(U+\sqrt{D_2})^2-(U^2+D_2)=2U\sqrt{D_2}$. Nonnegativity licenses monotonicity of squaring and multiplication. The second term on the right contains the contribution with both densities. The first retains the density of the first sieve square.

Let `ResidualBox` have real fields $k,x,y,r,\delta_d,j,t$. Set
$$
\begin{gathered}
 a=k-x,\quad b=k-y,\quad a'=a-\delta_d,\quad b'=b-\delta_d,
 \quad h=x-y+r,\quad c_*=a'+b'-1,\quad e=(17k-9)/12,\quad \nu=7/64,\\
 L=x/6+y+\min(x,y)/4+|r|/2-r/4,\qquad
 \rho_{\rm req}=(-1-a/6+2b+(r-|r|)/2)_+,\quad E=L-\rho_{\rm req}/4,\\
 c=2a/3+\rho_{\rm req}+\rho_0,\qquad
 t_0'=\min(b'/3,(1-2a'+b')/3)-1/44,\qquad m=-h/2-|r|/2.
\end{gathered}
$$
An exact residual block assumes $9/17\le k\le6/11$, $x,y,\delta_d,h\ge0$, $a\ge1-k$, $E\le e$, and $0\le j\le c_*+h$. Add $t_0'\le t\le b'/2$ for a Type II sub-block. `adaptiveThreshold` takes $0<k\le6/11$, $x,y\ge0$, $r\in\mathbb R$, $a\ge1-k$, and $\rho_0\ge0$. It gives
$$
 \rho_{\rm req}\le x/6,\qquad
 c-k/2\ge(4-7k)/6+\rho_0\ge1/33,\qquad
 E\ge x/8+y+\min(x,y)/4+|r|/2-r/4.
$$
For `residualGeometry`, deduce
$$
\begin{gathered}
 x,h\le8e,\quad y\le e,\quad |r|\le4e,\quad b\ge23/44,
 \quad (1/2-b')_+\le\delta_d,\\
 b'\ge5/11,\quad a'-b'/2\ge3/22,\quad t_0'\ge13/132,\quad c_*\le12/132,
 \quad j-b'/2\le-1/11,\quad a'+h\le7/11 .
\end{gathered}
$$
Here $c_*+h=2b-1+r-2\delta_d\ge0$ gives $b'\ge(1-r)/2$. The stronger separation uses $x\le2k-1$ from $a\ge1-k$, so $a'-b'/2=b'/2-x+y\ge3/22$.

`rawSpectralRows` quantifies the nine nonnegative exponent variables $S,G,Q,Q_0^\flat,U_0,V_0,R_M,X_V,K_V$. Assume
$$
\begin{gathered}
 Q=2t-2S-G,\quad S+G\le t,\quad X_V\le X_0=j+t-S-G,\quad
 K_V\le K_0=b'+t-a'-2S-G,\\
 Q_0^\flat+U_0,\ Q_0^\flat+V_0\le Q .
\end{gathered}
$$
Define
$$
\begin{gathered}
 \alpha_0=(j-t)_+,\quad R_{\rm fib}=(j-t+S+G)_+,\quad
 m_2=\min(2j+R_{\rm fib},X_V+2R_{\rm fib}),\\
 D_1=((1-S)/2-Q_0^\flat)_+,\quad B_1'=(2(Q+b'-t)-(1-S)-X_V-K_V)_+,\\
 \mathfrak B=2(t-b'-2S-G),\quad
 \mathfrak P=\mathfrak B+2(Q_0^\flat-Q)+U_0+V_0+D_1+2\nu B_1'.
\end{gathered}
$$
Bound the following raw quantities by their stated affine-piecewise rows:

| Contribution | Raw quantity | Bound |
|---|---|---|
| Old density | $\mathfrak P+2K_V+X_V+m_2-U_0-2V_0-R_M-Q_0^\flat$ | $3j+3t-2a'+(1/2-2t)_++2\nu(c_*-j)_++\alpha_0$ |
| Common diagonal | $\mathfrak P+K_V-V_0+m_2$ | $2j+3t-a'-b'+(1/2-2t)_++2\nu(c_*-j)_++2\nu(t-j)_++\alpha_0$ |
| Continuous | $\mathfrak B+2j+R_{\rm fib}+K_V+(X_V-Q)_++(K_V-Q)_+$ | $2j+3t-a'-b'+(b'-a'-t)_++2\alpha_0$ |

Here $D_1$ is the upper bound in (5.20) for the exponent of $1+D_1^{\rm sz}$, with $-R_M/2$ omitted before taking the positive part. The finite helpers should certify $R_{\rm fib}\le j$, $R_{\rm fib}\le S+G+\alpha_0$, $(X_0-Q)_+\le S+\alpha_0$, and $X_0-(2j-R_{\rm fib})=(t-S-G-j)_+$. The last identity certifies the admissibility of the common-diagonal corner even when $j>t$. `spectralEndpointReduction` proves that the three bounds are nondecreasing in $t$ after the corrections are added and increasing in $j$. At $t=b'/2$, $\alpha_0=0$ for the entire admitted $j$-range. The density exponent adds $m$ to one fourth of its bound, and the other two add $m+h/4$ to one fourth of theirs. The Type I exponent is the larger of $j-a'+m$ and $j+t_0'+a'/2-b'+h/2+m$. The Type II elementary exponent is the larger of $(j-t)/2+m$ and $j-t/2-b'/2+m$.

### A.2. Exact budgets and stability

`heightBudget` takes $k$ and a fixed $\rho_0>0$. Its ten entries are bounds before losses. The Type I and Type II entries include their zero or equal-frequency cases. The two reconstruction bounds come from their separate analytic interfaces.

| Index | Contribution | Bound | At $k=6/11$ |
|---:|---|---|---:|
| 0 | Type I | $(7k-4)/6+2e-1/44$ | $-1/132$ |
| 1 | Type II equal difference and second Poisson zero | $-1/264$ | $\le-1/264$ |
| 2 | Old density | $(11k-6)/8$ | $0$ |
| 3 | Common diagonal | $(7k-4)/8+\nu k/4$ | $-1/128$ |
| 4 | Continuous spectrum | $(7k-4)/8$ | $-1/44$ |
| 5 | Numerator Weil | $-\rho_0$ | $\le-\rho_0$ |
| 6 | Numerator Ramanujan | $k-1$ | $-5/11$ |
| 7 | Fourth-moment collision condition | $11k/2-3$ | $0$ |
| 8 | First reconstruction error | $4k-5/2$ | $-7/22$ |
| 9 | Second reconstruction error | $3k/4-1/2$ | $-1/11$ |

`heightEndpoint` proves these exact rational substitutions, including $e(6/11)=1/44$. The second row uses $(c_*-t_0')/2\le-1/264$. For the third row, `densityCancellation` gives the stronger bound $(11k-6)/8-11y/8+r/4-|r|/2-9\delta_d/8$. The fourth and fifth rows retain $h/4$ and use $h=x-y+r$ to cancel their $x$-terms. For the Weil row use $A-A_+\le0$ with $A=-1-a/6+2b+(r-|r|)/2$. `strictHeightSlack` certifies a positive common slack when $9/17\le k<6/11$ and $\rho_0>0$. For $0<k<9/17$, an elementary declaration uses $e<0$, $E\ge0$, and sufficiently small $\rho_0>0$ so that $e+\rho_0/4<0$, together with the same numerator and auxiliary rows. The branch split uses $E>e+\lambda$ for the fourth moment, whose exponent is $e-E+\rho_0/4\le-\lambda+\rho_0/4$, and $E\le e+\lambda$ for the spectral argument.

`marginStability` takes $\lambda,\chi,\gamma\ge0$ with $E\le e+\lambda$, $a\ge1-k-\gamma$, $0\le j\le c_*+h+\chi$ and $K_V\le K_0+\chi$. Other centered inequalities are unchanged. Then $x,h\le8(e+\lambda)$, $|r|\le4(e+\lambda)$, $y\le e+\lambda$, and
$$
\begin{gathered}
 b'\ge5/11-2\lambda-\chi/2,\quad a'-b'/2\ge3/22-\lambda-\chi/4-\gamma,\\
 t_0'\ge13/132-2\lambda/3-\chi/6,\quad j-b'/2\le-1/11+4\lambda+\chi,\\
 a'+h\le7/11+4\lambda,\qquad c-k/2\ge1/33+\rho_0-2\gamma/3.
\end{gathered}
$$
Assume $\lambda<1/44$, $4\lambda+\chi<1/11$ and $\lambda+\chi/4+\gamma<3/22$. These conditions retain the endpoint geometry and positive-part absorption. The centered Type I nonzero bound increases by at most $2\lambda+3\chi/2$. Its zero bound is $k-1+4(e+\lambda)+\chi$. Type II elementary bounds increase by at most $\lambda/3+13\chi/12$. The old density, common diagonal and continuous bounds increase by at most $5\chi/4,5\chi/4,3\chi/2$, respectively, apart from arbitrary analytic power losses. In raw scale the $K_V$ cutoff adds at most $2\chi,\chi,2\chi$, and the $j$ endpoint adds $3\chi,2\chi,2\chi$. The bound $Y^2\ll q^{h+2\chi}$ adds $\chi/2$ after the Type II square root for the last two rows. The density row has no such factor. One can move from $K_0+\chi$ to the formal affine-piecewise evaluation at $K_0$ even if $K_0<0$, using the slope bounds.

`geometricPadding` permits a nonnegative error $\gamma$ in the preliminary scale inequalities. For example, if $x,y,h\ge-\gamma$, $E\le e+\lambda+\gamma$, $a\ge1-k-\gamma$, and $j\le c_*+h+\chi+\gamma$, set $\bar x=x_+$, $\bar y=y_+$, $\bar r=\max(r,\bar y-\bar x)$, and keep $j$ and $\delta_d$. The three changes are bounded by $\gamma,\gamma,2\gamma$. The change in $E$ is at most $95\gamma/24$, the loss in $c_*+h$ is at most $2\gamma$, and $\bar a\ge1-k-2\gamma$. Thus use $\lambda+5\gamma$ and $\chi+3\gamma$ in the centered model. If $t$ is within $\gamma$ of the pre-adjustment Type II interval, clipping to the centered interval costs at most $2\gamma$. In the raw spectral record, with error at most $\gamma$ in each displayed equality or upper constraint, reduce $S,G$ so that their sum is at most the new $t$ (total change at most $3\gamma$), replace $Q$ with $2t-2S-G$ (change at most $11\gamma$), and clip $Q_0^\flat,U_0,V_0$ to their resulting constraints (at most $12\gamma$ each). Clipping $X_V$ costs at most $6\gamma$. Enlarging the frequency padding to $\chi+12\gamma$ covers both frequency inequalities. The formulas for the rows use only rational affine combinations and the $1$-Lipschitz operations $|\cdot|$, $\max$, $\min$ in the supremum norm, so these changes cost a fixed multiple of $\gamma$ (a bound of $500\gamma$ suffices for the displayed raw and normalized rows). Any contour losses and analytic seminorm powers are charged in addition. Choose $\lambda>0$ small relative to the strict spectral and auxiliary margins, then $0<\rho_0<2\lambda$, then $\chi,\gamma$ and the analytic power losses small relative to the resulting strict margins, including $\rho_0$ and $\lambda-\rho_0/4$. The collision and density rows warrant a fixed gap $k<6/11$ when choosing these parameters.

### A.3. Analytic interfaces

Each named interface below is a proposed proof-only structure in `Prop`. Proposition-valued fields may quantify over data supplied as parameters or bind witnesses under `∃`. In particular, the cutoff is a parameter to `WindowTransferSpec`, the envelope is the explicit definition (6.12), and the low-pass family is an existential witness used inside the proof of a proposition. A bundle from which the caller must project or compute with such witness functions directly belongs in `Type`. For power bounds, for every requested $\epsilon>0$ and fixed support ratios and seminorm bounds, there are $C,q_0$ so that the stated norm bound holds for every odd prime $q\ge q_0$ and every admitted block, coefficient pair, or height. A negligible error of arbitrary order means the same with every requested $A>0$ and bound $Cq^{-A}$, using a finite derivative order fixed before taking $q$ large. Write $q^s=\exp(s\log q)$ for real $s$.

| Proposition | Quantified inputs and required outputs |
|---|---|
| `ProductAFESpec` | For each fixed $\eta>0$, each $p\in\mathrm{Fin}\,2$, every sufficiently large prime $q$ satisfying $1/\ell<\min(\eta,1/2)$, and every $\chi\in\mathcal X_p(q)$, use separate fields. `realIdentity` gives the exact direct and reflected product approximate functional equation on the real height axis for $\vert z\vert =1/\ell$, where $1/\ell<\min(\eta,1/2)$ keeps the gamma quotients pole-free on and between the positive Mellin lines. `stripHolomorphy` requires the direct and combined reflected gamma weights to be holomorphic in $t$ on an open neighborhood of $\vert \Im t\vert \le1/2-\eta$, for $\Re s=\eta$, positive weight arguments and sufficiently large $q$. `profileBounds` gives finite scaled derivative bounds there, polynomial growth in $1+\vert \Re t\vert +\vert \Im s\vert $ and $s$-Gaussian decay. On rightward Mellin lines the tail bound includes $((1+\vert \Re t\vert )q/(MN))^{\Re s}$. Include polynomial real-axis bounds for the Dirichlet $L$-functions and the combined residue kernel. |
| `PoissonRemainderSpec` | For both congruence signs $\sigma\in\{1,-1\}$, both orientations and both AFE branches, quantify each pair of positive coefficient integers $a_{\rm int}=du,\ b_{\rm int}=dv$, where $d=(a_{\rm int},b_{\rm int})$ and $u,v$ are positive coprime integers. Give the exact first Poisson identity and zero term of (2.8). In the parametrization $m=vx,\ n=\sigma(ux-qr_0/v)$ the positive line measure is $dx=\vert dm\vert /v=\vert dn\vert /u$. Carry the corresponding integer slots, weights, shifts and cutoffs under the orientation exchange. Give the exact zero-subtracted contour identity, including vertical sides, before frequency truncation. The common scalar $(N/M)^{i\epsilon_B t}$ gives $q^{-(1/2-\eta)\vert r\vert }$ on the shifted line and uses the real line if $r=0$. For each desired tail saving, give the first Poisson length bounds, divisor-bounded frequency coefficients, weighted Fourier separation with the requisite finite scaled seminorms, and negligible tails uniform on the shifted segment. The conversion to the moment block is $d^{-1}q^{-h/2-\vert r\vert /2}$ with the separately charged $q^{\eta\vert r\vert }$ loss. |
| `EasyBlocksSpec` | For every localized signed block in each easy region, quantify divisor-bounded coefficient sequences and finitely many scaled derivatives of the two smooth profiles. Supply the exact easy-block off-diagonal decomposition, the small-product divisor count and the BPRZ zero and error terms in each unbalanced ordering with the continuum zero integral included. Its off-diagonal errors feed $E_{\rm easy}$ below. Retain the $\mathcal A_1$ principal-character subtraction as the separate term $E_{\rm pr}$ in the recombination. |
| `NumeratorCompletionSpec` | For each block and each adaptive threshold $c$, give exact Möbius grouping and integer product-cutoff separation with a Fourier $L^1$ bound $O(\log(2X))$. For independent divisor-bounded finite sequences supply the fourth-moment norm bound, its collision ratio $JS/U\ll q^{11k/2-3+\text{loss}}d^{-3/2}$, and the balanced exponent $e-E+\rho_0/4$. In the long coefficient-$1$ branch quantify the exact sharp integer interval, finite Fourier completion, and the Ramanujan/Weil estimates with the $d$-sum, giving the normalized sixth and seventh budget entries after the height factor. |
| `OscillatoryCompletionSpec` | For $u\ge1$ and each nonempty masked interval after a divisor substitution, let $L_m\ge c>0$, where $c$ is fixed by the proportional support since it contains a positive integer sampling point. Put $H=L_m/u$, $T=1+\vert \theta\vert $, and $I(\xi)=\int A(x)e(\theta/x-\xi x)\,dx$. Require a smooth compactly supported complex-valued interpolation $A\colon\mathbb R\to\mathbb C$ in a real variable, on a fixed positive proportional support after scaling. It agrees at all integer sampling points and satisfies $\Vert A\Vert _\infty+\Vert A'\Vert _1\ll P$, $\Vert A''\Vert _1\ll P(1+L_m)$, where $P$ is a finite smooth seminorm bound. Supply the bound $O(PT^{-1/2})$ on the inner frequencies and $O(P\min(\vert \xi\vert ^{-1},L_m\vert \xi\vert ^{-2}))$ for $\vert \xi\vert \ge CT$, using $1+L_m\ll L_m$. The completion coefficients are $H\sum_{N\equiv\ell\bmod u}I(NH)$ for nonzero residue $\ell$. Their total absolute mass is $O(P(\sqrt T+\log(2u)))$. Keep the exact weighted count divided by $u$ at residue zero. Combine this with Weil, Ramanujan and divisor-averaged gcd bounds to give the two finite-sum Type I exponents. |
| `TypeIICompletionSpec` | For all finite factorizations with $t_0'\le t\le b'/2$, give exact separation of the retained integer product cutoff with logarithmic Fourier $L^1$ cost, the coprime-mask Cauchy–Schwarz enlargement, the Poisson identity in the first variable, the fiber bound $\Vert A_V\Vert _2^2\ll q^\epsilon\min(J^2R,VR^2)$ with $R=1+J/T$ and $V\ll JT$, and the equal-difference and second Poisson zero exponents. Permit $j>t$. For nonzero frequencies give signed dyadic separation, $K'\ll q^\chi C/A'$, $Y=4\pi\sqrt{PVK'}/C$ and the scaled Fourier seminorm bounds for the Kuznetsov test function. |
| `FullSpectrumSpec` | For each retained dyad, sign, level $Q_c$, primitive level $Q_0\mid Q_c$, oldform dilation pair and Hecke divisor, give the inverse Kuznetsov identity and the lift factor $q^\epsilon(Q_0/Q_c)\sqrt{u_0v_0}$. Quantify the test function on fixed ratios of $Y$, and for all regular $U\ge1$ give the Bessel estimate with decay order $B=0,4$ and seminorm $M_{\phi,B}$, and the sieve square bounds $(U^2+D_1^{\rm sz})$ and $(U^2+D_2^{\rm sz})\Vert d_{\rm seq}\Vert _2^2$ up to small powers, including the grouped-sequence bound. For the exceptional spectrum give both squares at $U=1$ and the factor $(1+\vert \log Y\vert )(1+Y^{-2\nu})$. For the continuous spectrum give the two Hecke-polynomial density factors, their lengths and norms. The regular layer sum retains $1+Y$ in the common and continuous contributions and cancels it in the density contribution, up to $q^\epsilon$. The three outputs before applying the moment normalization are the raw row bounds divided by four, with $h/4$ only in the last two rows and with the stated padding allowances. |
| `RecombinationSpec` | For every fixed $\eta>0$, fixed parity, admitted coefficient pair, and sufficiently large prime $q$ satisfying $1/\ell<\min(\eta,1/2)$, give the exact pointwise identity in the local error decomposition below for $\vert z\vert =1/\ell$ and real $\vert t\vert \le q^\xi$. Recombine the first Poisson zero terms, the easy-block continuum terms, the equality diagonal and the principal subtraction into the continued two-residue kernel. Keep explicit the $\mathcal A_1$ principal-character subtraction error and the extension of the regular term across the easy regions. Bound each by $q^{-\delta+\text{loss}}$, independently of the hard-block Euler error $q^{4k-5/2+\text{loss}}$ and small-scale error $q^{3k/4-1/2+\text{loss}}$. Supply the polynomial real-height bounds used for the real tails, and the holomorphic continuation across $z=0$ on an open neighborhood of the closed shift disk $\vert z\vert \le 1/\ell$ (contained in $\vert z\vert <1/2$ so the reflected gamma factors have no poles). |
| `MainTermKernelSpec` | For both the mixed pair and each equal pair, give the real-height main-term kernel at integer indices $u,v\le X$ bounded in absolute value by $C\gcd(u,v)(\log q+\log(2+\vert t\vert ))/(uv)$. The sum of these gcd weights divided by $uv$ is $O((\log q)^3)$. Integrating the absolute bound against the scaled positive envelope gives $O((\log q)^4)$ for $0<\tau\le1$. |
| `WindowTransferSpec` | For each fixed decay order $D$, take the even cutoff $\vartheta$ as a parameter and require the support and plateau from (6.11). For every real even compactly supported $C^\infty$ profile and fixed $K\ge1$, put the Fourier low-pass family $W_L$ for $L\ge1$ under an existential quantifier. Require the identity (6.11) and `StripBound` of order $D$ and type $2L$ with one constant uniform in $L$. The explicit envelope $E_K$ in (6.12) is entire and positive on the real axis with size comparable to $(1+\vert u\vert )^{-2K}$. Require $\exists C_K>0,\ \mathrm{StripBound}(E_K,2K,C_K,2K)$, of type $2K$ and decay order $2K$. For every integer $J\ge0$, require $\vert w(u)-W_L(u)\vert \le C_{w,K,J}L^{-J}E_K(u)$ for all $L\ge1,u\in\mathbb R$. In the compact-window assembly take $2K\ge D_0$ for the common minimum decay order of the mixed and both equal coefficient pairs. |

Use the compact-window predicate and odd-prime filter below in the proposed module. The theorem `oddPrimeAtTop_neBot : NeBot OddPrimeAtTop` follows from the existence of a prime at least $\max(3,N)$ for every $N$. Independently, `eventually_five_le : ∀ᶠ q in OddPrimeAtTop, 5 ≤ q` follows from `OddPrimeAtTop ≤ Filter.atTop` and the at-top bound, and `eventually_inv_log_lt : ∀ η > 0, ∀ᶠ q in OddPrimeAtTop, (Real.log (q : ℝ))⁻¹ < min η (1 / 2)` follows from `Real.tendsto_log_atTop`. Together with eventual primality this puts the analytic contracts in the pole-free range $1/\ell<\min(\eta,1/2)$ of §§2.1 and A.3. Use `Differentiable ℂ W`, evenness and real restriction for an entire profile. An entire family additionally has $0<\tau_q\le1$, $B_q\ge0$, a uniform fixed-order strip estimate, and filter limits $\tau_q^{-1}/\log q\to0$ and $(B_q/\tau_q)/\log q\to0$ through the odd primes.

```lean
import Mathlib

open scoped ContDiff Topology
open Filter

namespace FareyGoldbach.TwistedMomentSixElevenths

noncomputable section

def CompactWindow (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.Even w

def EntireWindow (W : ℂ → ℂ) : Prop :=
  Differentiable ℂ W ∧ (∀ u : ℝ, (W (u : ℂ)).im = 0) ∧ Function.Even W

def StripBound (W : ℂ → ℂ) (B C : ℝ) (D : ℕ) : Prop :=
  ∀ u v : ℝ, ‖W ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
    C * (1 + |v|)^D * Real.exp (B * |v|) / (1 + |u|)^D

def OddPrimeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {q : ℕ | Nat.Prime q ∧ 2 < q}

def EntireWindowFamily (W : ℕ → ℂ → ℂ) (τ B : ℕ → ℝ) (D : ℕ) : Prop :=
  (∀ q, 0 < τ q ∧ τ q ≤ 1 ∧ 0 ≤ B q ∧ EntireWindow (W q)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ q, StripBound (W q) (B q) C D) ∧
  Filter.Tendsto (fun q : ℕ => (τ q)⁻¹ / Real.log (q : ℝ)) OddPrimeAtTop (𝓝 0) ∧
  Filter.Tendsto (fun q : ℕ => (B q / τ q) / Real.log (q : ℝ)) OddPrimeAtTop (𝓝 0)

def HeightIntegrable (weight : ℕ → ℝ → ℂ)
    (I K : ℕ → ℂ → ℝ → ℂ) (radius : ℕ → ℝ) : Prop :=
  ∀ᶠ q in OddPrimeAtTop, ∀ z : ℂ, ‖z‖ < radius q →
    MeasureTheory.Integrable (fun t : ℝ => weight q t * I q z t) ∧
    MeasureTheory.Integrable (fun t : ℝ => weight q t * K q z t)

end

end FareyGoldbach.TwistedMomentSixElevenths
```

#### Local error decomposition and height assembly

For an admitted pair $\omega=(\omega_1,\omega_2)$ put $I_q(z,t)=I_p(\omega;z+it,z-it)$ and let $K_q(z,t)$ be the continued kernel from (1.1). In `RecombinationSpec`, the exact identity for real $|t|\le T_q=q^\xi$ and $|z|=1/\ell$ is

$$
 I_q(z,t)-K_q(z,t)=\mathscr R_q(z,t)+E_{\rm norm}(q,z,t)
   +E_{\rm easy}(q,z,t)+E_{\rm pr}(q,z,t)+E_{\rm ext}(q,z,t)
   +E_{\rm Euler}(q,z,t)+E_{\rm scale}(q,z,t).
$$

The term $\mathscr R_q$ is the sum of the exact zero-subtracted hard blocks. The preliminary normalization and arithmetic and large-product truncations are collected in $E_{\rm norm}$, with the separate power bounds from §§2 and 6.1. The term $E_{\rm easy}$ contains the easy off-diagonal errors of `EasyBlocksSpec` and the easy-block continuum-to-integer comparison in §6.1. The term $E_{\rm pr}$ is the principal-character subtraction left on $\mathcal A_1$. The term $E_{\rm ext}$ accounts for extending the regular term into the easy regions using (6.7). Each of these last two terms is bounded separately by $q^{-\delta+\mathrm{loss}}$, with the stated polynomial dependence on real height. The terms $E_{\rm Euler}$ and $E_{\rm scale}$ have exponents $4k-5/2$ and $3k/4-1/2$ before height and analytic losses by (6.4) and (6.8). These are disjoint entries in the identity. In particular $E_{\rm pr}$ and $E_{\rm ext}$ are separate from the two reconstruction exponents in the ten-row table.

For `entireHeightMoment`, first fix $0<k<6/11$, the parity, the admitted coefficient pair and its uniform profile bounds. Choose the block losses, $\xi$ and the requisite finite derivative orders as in §6.2. Then there exists a sufficiently large $D_0\ge2$, independent of $q$ and of the window data, such that the assembly applies for every $D\ge D_0$ and every `EntireWindowFamily W τ B D` satisfying the uniform hypotheses. In addition to the first eight analytic interfaces, require `HeightIntegrable` for the scaled weight $w_{\tau,q}(t)=\tau_q^{-1}W_q(t/\tau_q)$ and the two kernels $I_q,K_q$. Thus each of the two weighted integrands is separately `Integrable`, eventually on odd primes, for each $z$ in an open disk of radius strictly greater than $1/\ell$. In particular this holds at $z=0$. Require local uniform $L^1$ domination of each weighted integrand on that disk, together with pointwise holomorphy in $z$, so that the two integrals are holomorphic there. The real-height bounds and the choice of $D_0$ must cover these conditions as well as the height-tail estimates.

Write $\mathcal E_q(z)=\int_{\mathbb R}w_{\tau,q}(t)I_q(z,t)\,dt-\int_{\mathbb R}w_{\tau,q}(t)K_q(z,t)\,dt$. For $|z|=1/\ell$, split at $T_q$, integrate the local recombination identity on the finite real segment, and displace only $\mathscr R_q$ by the exact contour identity in `PoissonRemainderSpec`. This gives an exact sum of the integrated shifted hard blocks, the signed integrals on the vertical sides, the real-height tails of both weighted integrals, and the six integrated real-height errors of the local identity. The last six remain on the original real segment. The local row bounds and the logarithmic block and gcd sums bound the shifted contribution. The real-axis polynomial bounds and the window decay at order $D\ge D_0$ give the required real-height tail savings, while the strip polynomial bounds of `ProductAFESpec` and §§2.2–2.3 together with the window strip decay at order $D\ge D_0$ give the required vertical-side savings. Each of the other summands has a strict power margin after choosing the losses. This gives $\sup_{|z|=1/\ell}|\mathcal E_q(z)|\ll q^{-\Delta}$ for a fixed $\Delta>0$, eventually on odd primes. The maximum-modulus bound gives the same estimate for $\mathcal E_q(0)$, which is the difference of the two real-height integrals in (1.3). This local-error assembly uses the minimum-order and integrability patterns in the [companion Lean development](../lean/FareyGoldbach/TwistedMoment1528.lean).

For the compact transfer the analytic inputs and integrability assumptions must cover all three pairs $(\omega_1,\omega_2)$, $(\omega_1,\omega_1)$ and $(\omega_2,\omega_2)$. Take their maximum minimum order as the common $D_0$, choose $K\ge1$ with $2K\ge D_0$, and use the explicit `StripBound` of order $2K$ and type $2K$ for $E_K$ in the entire-window assembly. In particular require `Integrable` separately for the envelope-weighted absolute moment and absolute main term on each pair. `envelopeMomentBound` uses the entire theorem on both equal pairs, `MainTermKernelSpec` and nonnegativity to bound the integrated absolute mixed moment by $O((\log q)^4)$. `compactHeightMoment` takes $L_0=(\log q)^{(1-b)/2}$ and $\tau=(\log q)^{-b}$ for $1/2<b<1$, with $b=0$ for fixed width. Use the existential low-pass family at order $D\ge D_0$ and the two filter limits to apply the entire theorem to the mixed pair. At $z=0$ require separate `Integrable` hypotheses for its two compact-window integrands, as well as those for the approximating entire window. The positive-envelope estimate then bounds the replacement error by $O(L_0^{-J}(\log q)^4)$ as in §6.3. Rational endpoint evaluation and sign-split inequalities can use `norm_num`, `ring` and `linarith`. The finite declarations use only algebraic and arithmetic hypotheses.

## References

- **[BHM]** V. Blomer, G. Harcos and P. Michel, *Bounds for modular $L$-functions in the level aspect*. Ann. Sci. Éc. Norm. Supér. **40** (2007), 697–740. [DOI](https://doi.org/10.1016/j.ansens.2007.05.003).
- **[BM]** V. Blomer and D. Milićević, *The second moment of twisted modular $L$-functions*. Geom. Funct. Anal. **25** (2015), 453–516. [DOI](https://doi.org/10.1007/s00039-015-0318-7).
- **[BPRZ]** H. M. Bui, K. Pratt, N. Robles and A. Zaharescu, *Breaking the $1/2$-barrier for the twisted second moment of Dirichlet $L$-functions*. Adv. Math. **370** (2020), 107175. [DOI](https://doi.org/10.1016/j.aim.2020.107175).
- **[DI]** J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*. Invent. Math. **70** (1982), 219–288. [DOI](https://doi.org/10.1007/BF01390728).
- **[Est]** T. Estermann, *On Kloosterman's sum*. Mathematika **8** (1961), 83–86. [DOI](https://doi.org/10.1112/S0025579300002187).
- **[KS]** H. H. Kim and P. Sarnak, Appendix 2 to H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of $\mathrm{GL}_2$*. J. Amer. Math. Soc. **16** (2003), 139–183. [DOI](https://doi.org/10.1090/S0894-0347-02-00410-1).
- **[KY]** E. M. Kıral and M. P. Young, *The fifth moment of modular $L$-functions*. J. Eur. Math. Soc. **23** (2021), 237–314. [DOI](https://doi.org/10.4171/JEMS/1011).
- **[P6]** K. Lin, *The spectral $4/9$ threshold for unconditional sharp-cutoff Goldbach correlations*. [Repository source](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex).
- **[P20]** K. Lin, *Hard-cutoff Möbius twists of the Dirichlet second moment at and near the central point*. [Article source](../paper/HardCutoffTwistedMoment_1529_1528_Prime.tex) and [companion notes](PAPER20_TWISTED_SECOND_MOMENT_15_29_15_28_DRAFT.md).
- **[Pas]** A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of $n^2+1$*. Forum Math. Pi **14** (2026), e8. [Version 3, Lemmas G–H](https://arxiv.org/html/2404.04239v3).
