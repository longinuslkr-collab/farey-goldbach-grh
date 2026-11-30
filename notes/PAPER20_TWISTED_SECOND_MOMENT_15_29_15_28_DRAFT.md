# Hard-cutoff Möbius twists of the Dirichlet second moment at and near the central point

**Paper 20 · Draft**

## Abstract

Let $q$ tend to infinity through the odd primes. We evaluate the second moment of primitive Dirichlet $L$-functions twisted by a single Möbius polynomial on both sides, with a hard cutoff at $X=q^\kappa$. At the central point we obtain a power-saving asymptotic for $\kappa<15/29$ in each parity. A height average with an entire window of exponential type gives a power-saving asymptotic for $\kappa<15/28$, even as the window shrinks with reciprocal width $o(\log q)$. At width $(\log q)^{-b}$, $1/2<b<1$, fixed real even compactly supported smooth profiles give an error smaller than every fixed negative power of $\log q$. The central-point argument uses Möbius factorization on one side, an elementary fourth moment, and classical completion. In the height average, a complex displacement of the nonzero first Poisson frequencies leaves a small region estimated by the full inverse Kuznetsov spectrum. The main term is the parity-dependent two-residue formula in both results. The central-point formula yields the limiting single-piece nonvanishing lower bound $15/44$.

## 1. Statements

Let $\ell=\log q$, $c_p=(1/2+p)/2$, and $\mathcal X_p(q)=\{\chi\bmod q:\chi\text{ primitive},\ \chi(-1)=(-1)^p\}$, for $p\in\{0,1\}$. The even and odd families have sizes $(q-3)/2$ and $(q-1)/2$, respectively. We work with $q\ge5$. Write
$$
 \omega_i(n)=\mu(n)\mathbf1_{n\le X_i}P_i\!\left(\frac{\log(X_i/n)}{\log X_i}\right),
 \qquad M_i(\chi)=\sum_{n\ge1}\frac{\omega_i(n)\chi(n)}{\sqrt n}.
$$
The principal case has $X_1=X_2=X=q^\kappa$ and $P_1=P_2=P$. The $P_i$ may be fixed complex polynomials, including $1$, and independently chosen cutoffs $2\le X_i\le X$ are permitted. More generally the proof uses fixed-order uniform bounds for the logarithmic derivatives of the smooth profiles on their dyadic supports, including bounded order zero. At a hard endpoint we assume that the smooth profile extends across the cutoff in the normalized logarithmic coordinate with uniform bounds through each fixed derivative order used. Put $\omega=(\omega_1,\omega_2)$, or simply use one coefficient sequence to denote the equal pair, and define
$$
\begin{aligned}
 I_p(\omega;\alpha,\beta)
 &=\frac1{|\mathcal X_p(q)|}\sum_{\chi\in\mathcal X_p(q)}
 L(1/2+\alpha,\chi)L(1/2+\beta,\bar\chi)
 M_1(\chi)\overline{M_2(\chi)},\\
 D_\omega(u,v)&=\sum_{d\ge1}\sum_{(a,b)=1}
  \frac{\omega_1(da)\overline{\omega_2(db)}}{d\,a^{1+v} b^{1+u}},\\
 X_p(\alpha,\beta)&=(q/\pi)^{-\alpha-\beta}
 \frac{\Gamma(c_p-\alpha/2)\Gamma(c_p-\beta/2)}
 {\Gamma(c_p+\alpha/2)\Gamma(c_p+\beta/2)},\\
 \mathcal D_p(\omega;\alpha,\beta)
 &=\zeta(1+\alpha+\beta)D_\omega(\alpha,\beta)
  +X_p(\alpha,\beta)\zeta(1-\alpha-\beta)D_\omega(-\beta,-\alpha).
 \tag{1.1}
\end{aligned}
$$
At $\alpha+\beta=0$ the two residues cancel, since $X_p=1$ and the two finite sums agree there. We use the continued value. For real $t$ it is
$$
 \mathcal D_p(\omega;it,-it)=
 \sum_{d,(a,b)=1}\frac{\omega_1(da)\overline{\omega_2(db)}}{dab}
 (a/b)^{it}
 \left(\log(q/\pi)+\Re\psi(c_p+it/2)+2\gamma-\log(ab)\right).
 \tag{1.2}
$$
Here $\psi=\Gamma'/\Gamma$ and $\gamma$ is Euler's constant. The $a,b$ in (1.1)–(1.2) are reduced positive integers. The $a,b$ in the exponent calculations of §§4–5 are real logarithmic scales.

**Theorem 1 (fixed central point).** Fix $0<\kappa<15/29$ and $X=q^\kappa$. There is a $\Delta>0$, depending on the fixed length exponent, such that for each parity
$$
 I_p(\omega;0,0)=\mathcal D_p(\omega;0,0)+O_{\kappa,P_1,P_2}(q^{-\Delta}).
 \tag{1.3}
$$

**Corollary 1.1.** For the equal pair with $P(x)=x$, the proportion of nonvanishing central values in either parity, and hence among all primitive characters, is at least $\kappa/(1+\kappa)+o(1)$ for every $0<\kappa<15/29$. The limit inferior through odd primes is at least $15/44$. This is a single-piece bound. The $5/13$ result of Khan–Milićević–Ngo uses a Gauss-weighted dual piece, and the inequality $\kappa/(1+\kappa)>5/13$ requires $\kappa>5/8$.

For an entire profile $w$ let $w_\tau(t)=\tau^{-1}w(t/\tau)$. For part (a) we use a real, even entire $w$ of exponential type with polynomial strip decay of sufficiently high fixed order. One sufficient condition is
$$
 |w(u+iv)|\le C_D(1+|v|)^D e^{B|v|}(1+|u|)^{-D}
 \qquad(u,v\in\mathbb R),
 \tag{1.4}
$$
with $D$ sufficiently large in terms of the proof parameters and $B,C_D$ fixed. For a varying family the same fixed $D$ is used, $C_D$ is uniformly bounded, and $0<\tau\le1$, $\tau^{-1}=o(\ell)$ and $B/\tau=o(\ell)$ are required.

**Theorem 2 (height averages).** Fix $0<\kappa<15/28$ and $X=q^\kappa$. In each parity we have
$$
 \int_{\mathbb R} w_\tau(t) I_p(\omega;it,-it)\,dt
 =\int_{\mathbb R} w_\tau(t)\mathcal D_p(\omega;it,-it)\,dt+\mathcal E .
 \tag{1.5}
$$
(a) For $w$ as in (1.4), $0<\tau\le1$ and $\tau^{-1}=o(\ell)$, one has $\mathcal E=O(q^{-\Delta})$ for some fixed $\Delta>0$. (b) For any fixed real even $w\in C_c^\infty(\mathbb R)$, $\tau=\ell^{-b}$, $1/2<b<1$, or the fixed width $\tau=1$, one has $\mathcal E=O_{w,b,\kappa,P_1,P_2,A}(\ell^{-A})$ for every fixed $A>0$. The polynomials in the error subscripts may be replaced by the corresponding uniform bounds for more general profiles.

The results are unconditional. Paper 11 gives the same finite main term for smooth single-piece coefficients at $\kappa<27/53$, and treats its hard cutoff under Dirichlet GRH. The two changes here are the orientation of the first Poisson summation and the use of the height contour on the off-diagonal remainder. Paper 18 studies a one-sided twist with a different normalization and a different estimate for its height-smoothed off-diagonal.

## 2. The approximate functional equation and block setup

Write $e(x)=e^{2\pi i x}$ and $\epsilon_p=(-1)^p$. Run the proof first on $|z|=1/\ell$ with $\alpha=z+it,\ \beta=z-it$. In the product approximate functional equation put
$$
 G_z(s)=e^{s^2}(1-s^2/z^2),\qquad
 V_{u,v}(y)=\frac1{2\pi i}\int_{(\eta)}
 G_z(s)\frac{\Gamma(c_p+(u+s)/2)\Gamma(c_p+(v+s)/2)}
 {\Gamma(c_p+u/2)\Gamma(c_p+v/2)}y^{-s}\frac{ds}{s}.
 \tag{2.1}
$$
The direct summand has the factor $m^{-1/2-\alpha}n^{-1/2-\beta}V_{\alpha,\beta}(\pi mn/q)$, and the reflected summand has shifts $(-\beta,-\alpha)$ and the external factor $X_p(\alpha,\beta)$. In both sums the character product is $\chi(m)\overline{\chi(n)}$. The completed product and its functional equation give these formulas by moving the $s$-line past zero and using $G_z(-s)=G_z(s)$. The zeros of $G_z$ at $s=\pm z$ cancel the candidate zeta poles in recombination. Orthogonality gives, for $q\nmid uv$,
$$
 \sum_{\chi\in\mathcal X_p(q)}\chi(u)\bar\chi(v)
 =\frac{q-1}{2}\bigl(\mathbf1_{u\equiv v\bmod q}+
       \epsilon_p\mathbf1_{u\equiv-v\bmod q}\bigr)-\mathbf1_{p=0}.
 \tag{2.2}
$$
The two signs of the congruence occur with weights $1,\epsilon_p$, along with the even principal subtraction. The diagonal is the equality for the positive sign.

## 3. The fixed central point

### 3.1. Dyadic geometry and the first Poisson summation

Write $D=ABMN$, where $A,B$ are the coefficient scales and $M,N$ are the scales of the two $L$-function variables. All localizations below are smooth in the normalized logarithmic coordinate except for the two indicated integer cutoffs. After absorbing the four normalized square roots into the weights, the signed block on an approximate-functional-equation line has the form
$$
 \mathcal S_\sigma=\frac1{\sqrt D}
 \sum_{\substack{a,b,m,n\ge1\\ am-\sigma bn=qv,\ v\in\mathbb Z\setminus\{0\}}}
       u_a v_b W_1(m/M)W_2(n/N),\qquad \sigma\in\{+1,-1\}.
 \tag{3.1}
$$
Here $u_a,v_b$ include the original profiles and outer coefficient windows. The coincidence $am=bn$ is the separate true diagonal. The two parity weights for $\sigma=+1,-1$ are $1,(-1)^p$. The notation in (3.1) also applies to the reflected approximate-functional-equation branch. On the circle $\alpha=\beta=z,\ |z|=(\log q)^{-1}$, the scalar Mellin factors cost $q^\varepsilon$ once the line is sufficiently close to zero. The $s$-integral can be restricted to $|\Im s|\ll\log q$ with arbitrary power accuracy, and $MN\ll q^{1+\eta}$ for arbitrarily small fixed $\eta>0$. Section 3.4 gives the reconstruction with these two branches and also records its real-height uniformity.

Choose $0<\eta\ll\delta$. Assign a block to the first applicable row of
$$
\begin{array}{ll}
 \mathcal A_1 &:D\le q^{2-2\delta},\\
 \mathcal A_{2,<}&:BM\le q^{1-6\delta+\eta},\quad A\le q^{-2\delta}N,\quad M\le q^{-2\delta}B,\\
 \mathcal A_{2,>}&:AN\le q^{1-6\delta+\eta},\quad B\le q^{-2\delta}M,\quad N\le q^{-2\delta}A,\\
 \mathcal A_3&:\text{all remaining retained blocks}.
\end{array} \tag{3.2}
$$
On $\mathcal A_1$ the signed off-diagonal count is $O_\varepsilon(q^{-1+\varepsilon}\sqrt D)$. To see this, fix $v\ne0$ with $|v|\ll\max(AM,BN)/q$, enumerate the product on the smaller side, and use the divisor bound for both products. The resulting error is $O(q^{-\delta+\varepsilon})$. On $\mathcal A_{2,<}$, there is no true diagonal because $AM/BN\le q^{-4\delta}$. Proposition 3.2 of Bui–Pratt–Robles–Zaharescu [BPRZ], applied to each sign, supplies the zero term from Poisson summation in $n\bmod q$ with error
$$
 O_\varepsilon\!\left((q/(BM))^{-1/6+\varepsilon}
       +q^\varepsilon\big(\sqrt{A/N}+\sqrt{M/B}\big)\right)
 =O(q^{-\delta+O(\eta)+O(\varepsilon)}).
 \tag{3.3}
$$
The exchanged region $\mathcal A_{2,>}$ uses Poisson in $m\bmod q$. These two easy regions use the continuum form of the unrestricted term in §3.4.

On $\mathcal A_3$,
$$
 \begin{gathered}
 D>q^{2-2\delta},\qquad
 A,B\gg q^{1-\kappa-2\delta-O(\eta)},\\
 q^{2-3\kappa-8\delta-O(\eta)}\ll M,N
 \ll q^{\kappa+6\delta+O(\eta)},\qquad
 \max(N/M,M/N)\ll q^{4\kappa-2+14\delta+O(\eta)} .
 \tag{3.4}
 \end{gathered}
$$
Indeed $AB\gg q^{1-2\delta-O(\eta)}$, giving the first bounds on $A,B$. If $N$ exceeds a sufficiently large constant times $q^{\kappa+6\delta}$, then $BM\ll q^{\kappa+1+\eta}/N\le q^{1-6\delta+\eta}$ and both $A/N$ and $M/B$ are at most $q^{-2\delta}$. The same reasoning exchanges $M,N$. The lower bounds now follow from $D$, and $N/M=N^2AB/D$ gives the ratio bound. Fixed changes of scale incurred by a further partition preserve (3.4) with fixed constants.

For a hard block exchange $(a,m)$ and $(b,n)$ if necessary to arrange $AM\le BN$, carrying along the coefficient on each variable, its hard cutoff, its weight and its shift. Set $\epsilon_B=+1$ without the exchange and $\epsilon_B=-1$ with it. All block scales below refer to the oriented variables. This orientation places no restriction on $A/B$. Set
$$
 d=(a,b),\qquad a'=a/d,\qquad b'=b/d,\qquad v=dv'.
$$
Since $q\nmid ab$, divisibility by $d$ of $v$ follows from (3.1). Poisson summation in $m\bmod b'$, with $m=b'x$, gives the factor
$$
 e(qv'g\overline{a'}/b')
 \int_{\mathbb R} W_1(b'x/M)
       W_2\big(\sigma(a'x-qv'/b')/N\big)e(-gx)\,dx.
 \tag{3.5}
$$
As usual $e(y)=e^{2\pi i y}$. The first weight restricts $x\asymp X_d=dM/B$. On the support, $a'X_d/N\ll AM/(BN)\le1$ and $q|v'|/(b'N)\ll1$. Fixed $x$-derivatives of the product therefore cost powers of $X_d^{-1}$ times fixed powers of $\log q$. Integration by parts allows the following lengths for the retained $v',g\ne0$ and their product:
$$
 R\ll \frac{BN}{dq},\qquad G\ll q^\varepsilon\frac B{dM},\qquad
 J\ll q^\varepsilon\frac{B^2N}{d^2qM}.
 \tag{3.6}
$$
The losses $q^\varepsilon$ can be arbitrarily small by increasing the number of integrations by parts. The omitted portion can be made $O(q^{-C})$ for each fixed $C$. A range below one contributes no nonzero integer. The $g=0$ term of (3.5) is taken on the original coefficients. In particular the unsigned line measure satisfies $|dm|/b'=|dn|/a'$, preserving this term under the exchange, for either sign.

### 3.2. One-sided coefficient decomposition and the fourth moment

Put $Y=X^{1/2}$ and $\mu_Y(n)=\mu(n)\mathbf 1_{n\le Y}$. For $n\le Y^2$,
$$
 \mu(n)=2\mu_Y(n)-(\mu_Y*\mu_Y*\mathbf 1)(n). \tag{3.7}
$$
In fact $F=\mathbf 1*\mu_Y-\delta_1$ vanishes for $n\le Y$, and $F*F*\mu(n)=0$ for $n\le Y^2$. Its expansion gives (3.7). On (3.4), $A\gg q^{1-\kappa-2\delta-O(\eta)}>Y$ for large $q$, so $2\mu_Y$ vanishes. Apply (3.7) only to the current numerator, of scale $A$. Let $X_{\rm num}\le X$ be the current numerator's cutoff. The opposite coefficient on $B$ retains its original hard cutoff. Partition the three factors of (3.7) geometrically, choosing boxes narrow enough that their product has fixed multiplicative width. In a box the greatest factor scale forms one slot, and the product of the other two scales is at most $O(A^{2/3})$. Choose
$$
 c=2\kappa/3+\rho,\qquad \rho>0.
$$
Either both grouped scales $A_1,A_2$ are $O(q^c)$, or the greatest factor is a smooth $\mathbf 1$-factor with scale $A_1>q^c$ and $A_2\ll A q^{-c}$. Fixed constants at the threshold may be included in either estimate. The two $\mu_Y$ factors are shorter than $q^c$.

The balanced branch requires exact separation of the hard product restriction. For a factor box of product scale $P_0\asymp A$, write $u=\log(a/P_0)$ and $K=\lfloor X_{\rm num}\rfloor$. Interpolate the cutoff smoothly from one to zero between $\log(K/P_0)$ and $\log((K+1)/P_0)$, taking the prescribed endpoint values. Its transition width is $\asymp(K+1)^{-1}$. Multiply by a fixed compact envelope that is one on the product box, and include the original smooth profile, the outer window and the normalized square root in this product weight, denoted here by $F_0$. On fixed logarithmic support its smooth factors have uniformly bounded derivatives, using the extension across the cutoff throughout the transition between $K$ and $K+1$. The $L^1$ bounds for $F_0,F'_0,F''_0$ are $O(1),O(1),O(K+1)$ respectively. Two integrations by parts, or the trivial bound, therefore give
$$
 |\widehat F_0(\xi)|\ll\min\{1,|\xi|^{-1},(K+1)|\xi|^{-2}\},\qquad
 \|\widehat F_0\|_1\ll\log(2X).
 \tag{3.8}
$$
At every integer product the interpolation equals $\mathbf1_{a_1a_2\le X_{\rm num}}$. Its Fourier modes separate as scalar multiples of $a_1^{2\pi i\xi}a_2^{2\pi i\xi}$. We integrate all such modes using absolute convergence. The first Poisson cutoff was obtained before inserting these modes, and later estimates in this branch use their absolute values.

For fixed $x$ the original smooth product in (3.5) can be separated by smooth Fourier inversion in fixed logarithmic boxes in $a,b,|v'|$. The arguments $b'x/M$, $a'x/N$ and $qv'/(b'N)$ are bounded on these boxes. Their mixed derivatives have fixed-logarithmic-power cost from $W_1,W_2$, so the separating transforms have $L^1$ cost $q^\varepsilon$. Handle signs of $v',g$ separately and group their product $l=v'g$, with $0<|l|\ll J$. The factor $e(-gx)$ and the separated phases yield divisor-bounded $l$-coefficients. The integration in $x$ is performed after the bound for fixed $x$.

Allocate $d$ to the numerator factors by $d_1=(a_1,d)$, $d_2=d/d_1$, $a_i=d_i a'_i$. The condition is equivalent to $d_2\mid a_2$ and $(a'_1,d_2)=1$ with $d_1\mid a_1$. In prime valuations, $v_p(d_1)=\min(v_p(a_1),v_p(d))$. If $v_p(d_2)>0$, then $v_p(a'_1)=0$ and the excess valuation belongs to $a_2$. Thus the extra coprimality restriction is absorbed in one factor coefficient. Write $U=B/d$ and order $S,T'$ so that
$$
 \{S,T'\}=\{A_1/d_1,A_2/d_2\},\quad
 S\le T',\quad ST'\asymp A/d .
$$
Up to harmless fixed constants, nonempty blocks have all these scales at least one. For a fixed separated mode let $\Omega$ be the sum over $u\asymp U,\ 0<|l|\ll J,\ s_1\asymp S,\ t_1\asymp T'$, with $(q,u)=(s_1t_1,u)=1$ and additive phase $e(ql\overline{s_1t_1}/u)$. All four sequences are divisor-bounded. We have
$$
 |\Omega|^4\ll_\varepsilon
  q^\varepsilon (UJS)^2(UJS+J^2S^2)\big(U(T')^4+U^2(T')^2\big).
 \tag{3.9}
$$
For the proof let $N_u(v)$ count pairs $(l,s_1)$ with $ql\overline{s_1}\equiv v\bmod u$, and $F_u(v)$ be the weighted sum over $t_1$ with phase $e(v\overline{t_1}/u)$. Hölder with exponents $2,4,4$ bounds the fourth power by $q^\varepsilon(\sum N_u)^2(\sum N_u^2)(\sum |F_u|^4)$. The first sum is $O(UJS)$. For the second sum, if $l_1s_2-l_2s_1\ne0$, each determinant has $q^\varepsilon$ eligible divisors $u$. If it is zero, group by the common nonzero product, giving $O(q^\varepsilon JS)$ quadruples before the modulus count. This proves the middle factor. For the last sum, additive orthogonality gives a factor $u$ and requires
$$
 u\mid (t_1+t_2)t_3t_4-(t_3+t_4)t_1t_2.
$$
A nonzero integer again has $q^\varepsilon$ eligible divisors. In the equality case fix $t_1,t_2$, write $t_1^{-1}+t_2^{-1}=a_0/b_0$ in lowest terms and count factorizations of
$(a_0t_3-b_0)(a_0t_4-b_0)=b_0^2$. There are $O(q^\varepsilon)$ choices per $(t_1,t_2)$. Summing $u$ over the modulus interval proves (3.9).

From (3.4) and (3.6),
$$
 \frac{JS}{U}\ll
 q^\varepsilon\frac{B\sqrt A(N/M)}{qd^{3/2}}
 \ll d^{-3/2}q^{11\kappa/2-3+14\delta+O(\eta)+\varepsilon}.
 \tag{3.10}
$$
The exponent is negative in the required range, so (3.9) implies
$$
 |\Omega|\ll_\varepsilon q^\varepsilon U(JST')^{3/4}
       \big((T')^{1/4}+(U/T')^{1/4}\big).
$$
The length multiplier is
$$
 \frac{X_d}{\sqrt D}\,U(JST')^{3/4}
 \ll q^{-3/4+\varepsilon}d^{-9/4}A^{1/4}B(N/M)^{1/4}.
$$
Since $T'\ll q^c$ and $U/T'\asymp (B/A)S\ll (B/A)q^c$, summing $d^{-9/4}\tau(d)$ gives
$$
 E_4\ll_\varepsilon q^{-3/4+\varepsilon}
   \big(A^{1/4}B+B^{5/4}\big)(N/M)^{1/4}q^{c/4}.
 \tag{3.11}
$$
The two terms of the fourth-moment bracket were kept separately, so (3.11) holds for either ordering of $A$ and $B$.

### 3.3. Exact completion on a long factor

Allocate the gcd first to the rough slot by $d_2=(a_2,d)$ and $d_1=d/d_2$. The same valuation check shows that the extra gcd condition is $(a'_2,d_1)=1$, carried by the rough coefficient. In the smooth slot $n=a'_1$ we retain exactly
$$
 n\le\left\lfloor\frac{X_{\rm num}}{d a'_2}\right\rfloor .
$$
For fixed $d_1,d_2,a'_2,b',v',g,x$, let $F(n)$ be its smooth factor, the original product's smooth profile and window and the weight from (3.5), with this integer endpoint applied. The smooth factors have bounded normalized first derivatives, up to $q^\varepsilon$, because $a'x/N\ll1$. Extending $F$ by zero on the other integers, its total discrete variation satisfies
$$
 \operatorname{TV}(F)=\sum_{n\in\mathbb Z}|F(n+1)-F(n)|\ll q^\varepsilon .
$$
The possible jump at the sharp endpoint costs at most the supremum. For $b'>1$ take the finite Fourier coefficients
$$
 \widehat F(\ell)=\frac1{b'}\sum_{n\in\mathbb Z}F(n)e(-\ell n/b'),\qquad 0\le\ell<b'.
$$
These are the coefficients of the periodization of $F$. The zero coefficient is the exact weighted integer count and satisfies
$$
 |\widehat F(0)|\ll q^\varepsilon\frac{A_1}{d_1b'}.
$$
For $\ell\ne0$, discrete summation by parts gives $|\widehat F(\ell)|\ll \operatorname{TV}(F)/\min(\ell,b'-\ell)$, and hence $\sum_{\ell\ne0}|\widehat F(\ell)|\ll q^\varepsilon\log(2b')$. If $b'=1$ the single coefficient has the same zero bound. The count bound uses the fact that a nonempty interval $n\asymp A_1/d_1$ contains $O(A_1/d_1)$ positive integers.

Inversion pairs $\widehat F(\ell)$ with the complete Kloosterman sum
$$
 S(qv'g\overline{a'_2},\ell;b')=
 \sum_{u\bmod b'}^* e((qv'g\overline{a'_2}\bar u+\ell u)/b').
$$
By Weil's bound its magnitude for $\ell\ne0$ is bounded by
$\tau(b')(b')^{1/2}(v'g,b')^{1/2}$. For $\ell=0$ it is a Ramanujan sum, bounded by $\tau(b')(v'g,b')$ from the divisor formula. For $j=1/2,1$ and $l\ne0$, the modulus average obeys
$$
 \sum_{b'\asymp B/d}(l,b')^j
 \ll \frac Bd\sum_{v\mid |l|}v^{j-1}
 \ll_\varepsilon q^\varepsilon B/d .
$$
Here the number of multiples of $v$ in the interval is $O(B/(dv))$, including the case where there are none. Thus the modulus sums after completing are $O(q^\varepsilon(B/d)^{3/2})$ for $\ell\ne0$, and $O(q^\varepsilon(A_1/d_1))$ for $\ell=0$ after multiplying by the zero coefficient. The first integral length times the number of retained $(v',g)$ is $X_d RG\ll q^\varepsilon BN/(dq)$. Multiply by $A_2/d_2$ and $D^{-1/2}$, then sum over $d$ and its factorizations. The Weil contribution has the summable weight $d^{-5/2}/d_2$, and the Ramanujan contribution has the weight $d^{-2}$. This gives
$$
 \begin{aligned}
 E_{\rm Weil}&\ll_\varepsilon q^{-1+\varepsilon}D^{-1/2}A_2 B^{5/2}N
       \ll q^{-1+\varepsilon} A^{1/2} B^2 q^{-c}(N/M)^{1/2},\\
 E_{\rm Ram}&\ll_\varepsilon q^{-1+\varepsilon}D^{-1/2}ABN
       =q^{-1+\varepsilon}\sqrt{AB}(N/M)^{1/2}.
 \end{aligned} \tag{3.12}
$$
Both estimates concern $g\ne0$. The finite Fourier zero term in this step belongs to the error term.

### 3.4. The signed zero terms and the true diagonal

The following reconstruction applies to both the fixed point and the real heights in §4. Use $\alpha=z+it,\ \beta=z-it$ with $|z|=(\log q)^{-1}$, and for this subsection take $t\in\mathbb R$. Write $\epsilon_p=(-1)^p$, let $\phi$ be the moment-variable partition function, and put
$$
 {\cal G}_p(s;\alpha,\beta)=e^{s^2}\left(1-\frac{4s^2}{(\alpha+\beta)^2}\right)
   \frac{\Gamma((1/2+p+\alpha+s)/2)\Gamma((1/2+p+\beta+s)/2)}
   {\Gamma((1/2+p+\alpha)/2)\Gamma((1/2+p+\beta)/2)} .
$$
The two approximate-functional-equation branches are the direct branch with weight given by the Mellin transform ${\cal G}_p(s;\alpha,\beta)/s$, at argument $\pi mn/q$, and the reflected branch with $(-\beta,-\alpha)$, multiplied by $X_p(\alpha,\beta)$. The even polynomial in $s$ cancels the possible zeta poles in the upcoming contour moves. On the fixed vertical lines used in the proof, gamma exponentials are bounded by $\exp(O(|\Im s|))$ times fixed powers of $1+|t|+|\Im s|$ and $\log q$. This follows by applying the triangle inequality to the imaginary parts in the gamma quotients. The Gaussian controls the $s$-integral. On a fixed far-right line $\Re s=L>0$ the conductor growth is at most a constant times $(1+|t|)^L$ times a fixed additional power, by Stirling's formula in each ratio. Thus for $|t|\le q^\xi$ with $\xi\ll\eta$ the truncation $MN\ll q^{1+\eta}$ has arbitrary power error. The same argument allows a fixed constant multiple in the truncation.

For $q\nmid am\,bn$, the primitive parity sum is
$$
 \frac{q-1}{2}\big(\mathbf1_{am\equiv bn}+\epsilon_p\mathbf1_{am\equiv-bn}\big)
       -\mathbf1_{p=0}.
$$
On dividing by the family size the congruence prefactor is $1+O(q^{-1})$, and the coefficient of the principal subtraction is $(1+\epsilon_p)/q+O(q^{-2})$. The absolute diagonal after localization is $O(q^\varepsilon)$ up to fixed powers of $1+|t|$. Indeed $m=b'k,\ n=a'k$, and the weights give an absolute bound from $\sum_{d,a',b',k}(da'b'k)^{-1}$ over polynomial lengths. The corresponding off-diagonal is $O(q^{\kappa-1/2+O(\eta)+\varepsilon})$ by the count in §3.1, and the unrestricted absolute sum is $O(q^{\kappa+1/2+O(\eta)+\varepsilon})$. These estimates bound the prefactor errors. Dropping $q\nmid mn$ in the congruences requires both $m,n$ to be multiples of $q$, which the retained product range excludes. In the unrestricted term, a variable divisible by $q$ gives a bound $O(q^{-1/2+O(\eta)+\varepsilon})$ in the moment variables, by writing it as $qj$ with the remaining product $\ll q^\eta$. These changes fit the errors below.

Let $\mathfrak C(M,N)$ denote the unrestricted weighted sum in a branch and block, including its coefficient windows. The exact $g=0$ integral on $\mathcal A_3$ is taken prior to any Möbius decomposition. It equals the signed integral in [BPRZ, (3.3)] because $|dm|/b'=|dn|/a'$. To evaluate it, put $U_0=1/2+\alpha+s+u,\ V_0=1/2+\beta+s+v,\ Z=U_0+V_0-1$ after Mellin inversion of the two moment windows. Rescale $x$ on the line $m=b'x,\ n=\sigma(a'x-qv'/b')$ by $q|v'|/(a'b')$. The three beta factors for $(\sigma,v')=(+,+),(+,-),(-,+)$ are, respectively,
$$
 B_+=\frac{\Gamma(Z)\Gamma(1-V_0)}{\Gamma(U_0)},\quad
 B_-=\frac{\Gamma(Z)\Gamma(1-U_0)}{\Gamma(V_0)},\quad
 B_0=\frac{\Gamma(1-U_0)\Gamma(1-V_0)}{\Gamma(1-Z)}.
$$
They follow by integrating $y^{-U_0}(y-1)^{-V_0}$ on $(1,\infty)$, $y^{-U_0}(1+y)^{-V_0}$ on $(0,\infty)$, and $y^{-U_0}(1-y)^{-V_0}$ on $(0,1)$. Define $H_1=B_++\epsilon_p B_0/2$, $H_2=B_-+\epsilon_p B_0/2$, so the signed zero contribution is the sum of the two Mellin integrals with $H_j \sum_{v'\ge1}(v')^{-Z}$. Their common integrand apart from this beta factor, sum and measures is
$$
 \frac{\omega_1(da')\overline{\omega_2(db')}}{d a'b'}\,
  \widetilde\phi(u)\widetilde\phi(v)M^uN^v
  \frac{{\cal G}_p(s;\alpha,\beta)}{s}
   (q/\pi)^s(q/a')^{-(U_0-1/2)}(q/b')^{-(V_0-1/2)} .
 \tag{3.13}
$$
Here the coefficient windows are implicit, and sums over $d$ and coprime $a',b'$ are understood. One can begin with the finite displacement sum, since the original compactly supported integrals vanish outside a finite range, and then insert zeta after moving to absolute convergence.

For $H_1$ start with $(\Re s,\Re u,\Re v)=(\eta,0,\eta)$, and exchange $u,v$ for $H_2$. Move $s$ to $1/2-\eta/3$ for $H_1$. The line has $\Re Z>1$ and crosses $V_0=1$, with $s$-residue $-(1+\epsilon_p/2)$ from $H_1$. The original gamma residue is integrated with $\Re u=0$. On this residue move $u$ to $2\eta$ before inserting $\zeta(Z)$, so that $\Re Z>1$ there as well. Move the initial $s$-line back with the zeta factor inserted. Its gamma residue uses $\Re u=0$, and there is now also the pole $Z=1$. The difference of the first two gamma residues is computed by crossing the $u$-pole $u=v-\alpha+\beta$. At the intersection $U_0=V_0=1$ and $s=1/2-\beta-v$, so (3.13) gives the continuum unrestricted term divided by $q$. Its multiplier in the zero contribution is $1+\epsilon_p/2$ for each $H_j$.

For the zeta residues $Z=1$, the two $H_j$ restrict to $2/(\alpha-\beta+u-v)$ and its negative. The $s$-residue of $\zeta(Z)$ is $1/2$. Set $w=u+v$, with $\Re w=\eta$. The inner $u$-lines at $0$ and $\eta$ straddle $u=(w-\alpha+\beta)/2$. The left integral minus the right integral is the negative residue, again at $U_0=V_0=1$. The $u$-residue $1/2$ from $(\alpha-\beta+2u-w)^{-1}$ cancels the Jacobian $dw=2\,dv$ there. This gives an additional coefficient $-1$ of the continuum unrestricted term divided by $q$. The sum of the three multipliers is $1+\epsilon_p$, as required by parity. In particular the terms cancel internally for odd parity. Stirling's formula bounds the beta ratios by fixed powers of their arguments because their exponential factors are bounded. The rapid Mellin decay of the windows and the Gaussian justify these moves. The imaginary parts of the shifted residues only introduce fixed powers of $1+|t|$.

Replace the two continuum integrations by the two original integer sums on the residue line. For instance Euler summation on fixed scaled support gives
$$
 \sum_m m^{u-1}\phi(m/M)
  =\widetilde\phi(u)M^u+O((1+|u|)M^{\Re u-1}).
$$
Here $\Re s=1/2+O(\eta)$, $\Re u,\Re v=O(\eta)$. Taking the two factors in turn and using the absolute coefficient bound gives the replacement error
$$
 O\!\left((1+|t|)^C q^{\kappa-1/2+O(\eta)+\varepsilon}
                    (M^{-1}+N^{-1})\right)
 \ll (1+|t|)^C q^{4\kappa-5/2+8\delta+O(\eta)+\varepsilon},
 \tag{3.14}
$$
with a fixed constant $C$. On $\mathcal A_{2,<}$, the zero term in (3.3) already has the $m$-sum and the $n$-integral. Euler summation on the original $s$-line gives $O((1+|t|)^C q^{-1+O(\eta)+\varepsilon}\sqrt{ABM/N})$. This is $O((1+|t|)^C q^{-1/2-4\delta+O(\eta)+\varepsilon})$ by (3.2). The exchanged region has the corresponding estimate. On $\mathcal A_1$, $q^{-1}|\mathfrak C(M,N)|\ll (1+|t|)^C q^{-1+\varepsilon}\sqrt D$. Summing the signed unrestricted terms now cancels the principal subtraction.

After these residues the two integrals from (3.13) on the small $s$-line have $\zeta(Z)$ inserted. For scales of polynomial size their bound is
$$
 (1+|t|)^C q^{O(\eta)+\varepsilon}
  \min\{\sqrt{ABMN}/q,\sqrt{A/N},\sqrt{B/M}\}.
 \tag{3.15}
$$
In fact the scale bound before selecting the lines is
$q^{-\Re(s+u+v)+\varepsilon}M^{\Re u}N^{\Re v}A^{\Re(s+u)}B^{\Re(s+v)}$.
Use the triples of real parts $(\eta,1/2-2\eta,1/2-2\eta)$, $(1/2-2\eta,0,-1/2+3\eta)$ and the second triple with $u,v$ exchanged. They keep $0<\Re Z<1$ and $\Re U_0,\Re V_0<1$. These bounds allow extension across the easy regions at $O((1+|t|)^C q^{-\delta+O(\eta)+\varepsilon})$. Translating the lines by $(L,-L,-L)$ for $L>0$ preserves $U_0,V_0,Z$ and gains $(q/(\pi MN))^L$ in the large-product tail. For $M$ below a fixed positive constant use the first and second bounds of (3.15) before flattening their $O(\eta)$ exponents. Their $N$-powers have opposite signs bounded away from zero. Ignoring $O(\eta)$, the crossing is $N=q/\sqrt{BM}$ and the common value is $q^{-1/2}A^{1/2}(BM)^{1/4}$. The exact powers perturb this by $q^{O(\eta)}M^{-O(\eta)}$. Summing geometrically on each side gives the small-scale row
$$
 O\big((1+|t|)^C q^{3\kappa/4-1/2+O(\eta)+\varepsilon}\big).
 \tag{3.16}
$$
Exchange $M,N$ for the other small-scale tail.

The full geometric partition can therefore be removed as in [BPRZ, Lemma 4.3]. More explicitly, the inner $s$-integrals are regular for $u,v$ in a small strip about the imaginary axes, and one may move $u,v$ to those axes. The translates of the log-window by the logarithmic step of the scale grid sum to one, so its Fourier coefficients at the nonzero dual lattice points vanish. Poisson on both grids then evaluates the remaining Mellin factors at $u=v=0$, with the zero Fourier coefficients cancelling the grid densities. The bounds (3.15)–(3.16) and rapid Mellin decay justify the summation. The coefficient partitions sum to one directly, even for the hard cutoff.

At $u=v=0$, Euler reflection and duplication give
$$
 H_1+H_2=\sqrt\pi\,
  \frac{\Gamma(Z/2)}{\Gamma((1-Z)/2)}
  \frac{\Gamma((1-U_0+p)/2)\Gamma((1-V_0+p)/2)}
       {\Gamma((U_0+p)/2)\Gamma((V_0+p)/2)} .
 \tag{3.17}
$$
Indeed reflection first gives the trigonometric sum
$\sin(\pi U_0)+\sin(\pi V_0)+\epsilon_p\sin(\pi Z)$, equal to
$4\cos(\pi Z/2)f_p(U_0)f_p(V_0)$, where $f_0(y)=\sin(\pi y/2)$ and $f_1(y)=\cos(\pi y/2)$. This yields (3.17). Multiplying by $\zeta(Z)$ changes the first gamma ratio and $\sqrt\pi$ to $\pi^Z\zeta(1-Z)$ by the zeta functional equation.

For shifts $(\gamma_1,\gamma_2)$, define
$$
 {\cal J}_\rho(\gamma_1,\gamma_2)=\frac1{2\pi i}\int_{(\rho)}
 {\cal G}_p(s;\gamma_1,\gamma_2)\zeta(1+\gamma_1+\gamma_2+2s)
 \sum_{\substack{d,a',b'\ge1\\(a',b')=1}}
 \frac{\omega_1(da')\overline{\omega_2(db')}}{d(a')^{1+\gamma_2}(b')^{1+\gamma_1}}
 \left(\frac{q}{\pi a'b'}\right)^s\frac{ds}{s}.
$$
The direct true diagonal is ${\cal J}_{\eta}(\alpha,\beta)$. Formula (3.17) and $s\mapsto-s$ turn the direct off-diagonal integral remaining after reconstruction into $-X_p(\alpha,\beta){\cal J}_{-\eta}(-\beta,-\alpha)$. For example the prefactor in (3.13) becomes
$(q/\pi)^{-\alpha-\beta}(a')^\alpha(b')^\beta(\pi a'b'/q)^s$ after the zeta functional equation. The reflected true diagonal and corresponding off-diagonal integral are $X_p(\alpha,\beta){\cal J}_{\eta}(-\beta,-\alpha)$ and $-{\cal J}_{-\eta}(\alpha,\beta)$, using $X_p(\alpha,\beta)X_p(-\beta,-\alpha)=1$. The differences of lines yield exactly the $s=0$ residues defining $\mathcal D_p(\omega;\alpha,\beta)$. The possible poles at $s=-(\gamma_1+\gamma_2)/2$ are cancelled by the polynomial in ${\cal G}_p$, and the gamma factors are regular in these small strips.

All the estimates here and in (3.3) use finitely many normalized derivatives. At $|t|\le q^\xi$, their losses are fixed powers of $1+|t|$ after the parameters of the estimates are fixed. To see this explicitly in (3.3), the proof of [BPRZ, Proposition 3.2] uses $\|W_1\|_\infty,\|\widehat W_2\|_\infty$ and a finite number of integrations by parts for $0<|h|\ll q^\varepsilon q/N$; enlarge the latter frequency cutoff by $q^{O(\xi)}$ and take $\xi$ smaller than the previously fixed margins. The elementary counts and the two large-sieve inequalities then cost at most $q^{O(\xi)}$. Consequently the reconstruction is uniform with small power losses on the specified real-height interval. Its gamma and beta contour operations are only used at real $t$.

### 3.5. Exponent budget for Theorem 1

Insert (3.4) in (3.11)–(3.12). The following exponents omit $O(\delta+\eta)+O(\varepsilon)$. The last two rows come from the reconstruction in §3.4. The collision row is the exponent in (3.10), before its harmless factor $d^{-3/2}$.
$$
\begin{array}{l|c|c}
 & c=2\kappa/3+\rho & (\kappa,\rho)=(15/29,0)\\ \hline
 \text{Fourth moment}             &(29\kappa-15)/12+\rho/4&0\\
 \text{Weil completion}            &(23\kappa-12)/6-\rho&-1/58\\
 \text{Ramanujan completion}       &3\kappa-2&-13/29\\
 \text{Collision}                 &11\kappa/2-3&-9/58\\
 \text{Euler summation}           &4\kappa-5/2&-25/58\\
 \text{Extension at low scales}   &3\kappa/4-1/2&-13/116
\end{array} \tag{3.18}
$$
For the first row both length terms in (3.11) are at most $q^{5\kappa/4}$, so the exponent before setting $c$ is $-5/4+(9\kappa+c)/4$. The second is $-2+9\kappa/2-c$ before setting $c$. Everything is strict for fixed $\kappa<15/29$ upon choosing $\rho>0$ sufficiently small, then $\delta,\eta,\varepsilon>0$ in that order. The easy-region errors and the logarithmically many blocks fit a common $O(q^{-\Delta})$. Reconstruction gives this bound for $I_p(\omega;z,z)-\mathcal D_p(\omega;z,z)$ on the circle. Both sides are holomorphic on the disk, with cancellation of the opposite zeta residues on $2z=0$. The maximum-modulus principle gives the same bound at $z=0$, completing the proof.

### 3.6. Central nonvanishing

Take $\omega_n=\mu(n)(\log(X/n)/\log X)\mathbf 1_{n\le X}$, so the coefficient at $n=1$ is one. The first mollified moment in each parity is $1+o(1)$. For a proof choose a fixed $\kappa<\lambda<1$ in the asymmetric one-variable approximate functional equation. The direct length is $q^\lambda$ and the reflected length is $q/(\pi q^\lambda)$, each with a smooth gamma weight that decays arbitrarily fast and tends to one at zero. The direct average has the term $am=1$. The remaining solutions to $am\equiv\pm1\bmod q$, after truncation at a $q^\varepsilon$ enlargement of the direct length, cost $O(q^{(\kappa+\lambda-2)/2+O(\varepsilon)})$: group by the product $am$, use the divisor bound, then sum $(kq\pm1)^{-1/2}$. The principal-character subtraction obeys the same bound by absolute summation. In the reflected term the average of the root number times $\chi(a)\overline{\chi(m)}$ is $O(q^{-1/2})$, by opening the Gauss sum and using parity orthogonality. Thus the reflected sum is $O(q^{(\kappa-\lambda)/2+O(\varepsilon)})$. Both exponents are strictly negative.

We give the finite main-term calculation to specify which arithmetic normalization enters the ratio. Set $L_X=\log X$, $\nu_p=(1/2+p)/2$, and $H_p^*=\log(q/\pi)+\psi(\nu_p)$, where $\psi=\Gamma'/\Gamma$. At $t=0$ the Laurent expansions of the two zeta factors show that
$$
 \mathcal D_p(\omega;0,0)=(H_p^*+2\gamma_{\rm E})S_0+S_1,\qquad
 S_0=\sum_{a,b\le X}\frac{\omega_a\omega_b(a,b)}{ab},\qquad
 S_1=-\sum_{a,b\le X}\frac{\omega_a\omega_b(a,b)}{ab}
                \log\left(\frac{ab}{(a,b)^2}\right).
 \tag{3.19}
$$
In particular the logarithm uses the reduced pair, since the finite factors in $\mathcal D_p$ use coprime $a',b'$.

For clarity, let $s_1,s_2$ be independent Perron variables and use a local displacement $z$. The squarefree Euler product relevant to (3.19) is
$$
 K_z(s_1,s_2)=
 \prod_{\mathfrak p}\left(1-\mathfrak p^{-1-s_1-z}
                          -\mathfrak p^{-1-s_2-z}
                          +\mathfrak p^{-1-s_1-s_2}\right)
 = \frac{\zeta(1+s_1+s_2)\,A_z(s_1,s_2)}
        {\zeta(1+s_1+z)\zeta(1+s_2+z)} .
$$
The residual Euler product $A_z$ and its first $z$-derivative are bounded on the two small right lines at $z=0$, uniformly in their imaginary parts. This follows from factors $1+O(\mathfrak p^{-2+O(\varepsilon)})$ in a fixed small strip. Also $A_0(0,0)=1$. Perron's formula for the linear profile gives $S_0,S_1$ by inserting $K_0,\partial_zK_z|_0$, respectively, in
$$
 \frac{1}{(2\pi i)^2L_X^2}
 \int_{(1/L_X)}\int_{(1/L_X)}
   X^{s_1+s_2}\,\frac{ds_1\,ds_2}{s_1^2s_2^2}.
 \tag{3.20}
$$
The initial sums are absolutely convergent at these lines. The derivative at $z=0$ may be taken first in a small disk for each fixed $X$, by absolute convergence.

Here are bounds to justify the scaled limit in (3.20). For small fixed $\epsilon>0$ and both $|s_1|,|s_2|\le\epsilon$,
$$
 |K_0|\ll |s_1s_2|/|s_1+s_2|,\qquad
 |\partial_zK_z|_0|\ll (|s_1|+|s_2|)/|s_1+s_2|.
$$
In the complement use the classical bounds by powers of $\log(2+|y|)$ for $\zeta(1+\sigma+iy)^{\pm1}$ and $(1/\zeta)'(1+\sigma+iy)$, $\sigma\ge0$, away from the pole at $y=0$. At the pole use $1/\zeta(1+s)=s+O(s^2)$ and $\zeta(1+s)=1/s+O(1)$. The bounds away from the pole for the reciprocal and its derivative also follow from the reciprocal and logarithmic-derivative estimates of Lee–Leong. [Lee–Leong, Theorem 2.1 and Lemma 4.1](https://arxiv.org/html/2208.06141v5)

If one variable is below $\epsilon/2$ in modulus and the other exceeds $\epsilon$, the small variable contributes $\int_{|y|\le\epsilon} |1/L_X+iy|^{-1}dy=O(\log(2L_X))$ for $K_0$ after including its squared Perron denominator. In the derivative the bound is $O(L_X)$ instead. The large variable is integrable against the squared Perron denominator. In the other portion of the complement both variables exceed $\epsilon/2$ in modulus. Their two squared denominators absorb any fixed powers of logarithms. Once near the pole of $\zeta(1+s_1+s_2)$, the integration in the sum of the imaginary parts contributes $O(\log(2L_X))$, and outside this neighborhood the integral is bounded. Indeed the weights in each separate imaginary variable can be majorized by an integrable bounded function $(1+|y|)^{-2}\log(2+|y|)^C$, so their convolution is bounded. Including $L_X^{-2}$, these bounds make all complementary contributions $o(L_X^{-1})$ to $S_0$ and $o(1)$ to $S_1$.

In the remaining small box put $s_1=u/L_X,\ s_2=v/L_X$. The line bounds just given supply integrable majorants $1/|uv(u+v)|$ and $(|u|+|v|)/|u^2v^2(u+v)|$ on $\Re u=\Re v=1$. For the first, when one imaginary part is more than twice the other in modulus, $|u+v|$ is at least a constant times the larger modulus. When they are comparable, integrating in their sum contributes only a logarithm. The second majorant is at most twice the first. Pointwise $L_X K_0(u/L_X,v/L_X)\to uv/(u+v)$ and $\partial_zK_z(u/L_X,v/L_X)|_0\to1$. The first limiting integral is
$$
 \frac1{(2\pi i)^2}\int_{(1)}\int_{(1)}
       \frac{e^{u+v}}{uv(u+v)}\,du\,dv
 =\frac1{2\pi i}\int_{(1)}\frac{e^v-1}{v^2}\,dv=1.
$$
In the inner $u$-integral the two poles are $0$ and $-v$. The second limiting integral in (3.20) is the product of two copies of $(2\pi i)^{-1}\int_{(1)} e^u\,du/u^2=1$. This proves $S_0=L_X^{-1}+o(L_X^{-1})$ and $S_1=1+o(1)$, and hence $\mathcal D_p(\omega;0,0)=1+\kappa^{-1}+o(1)$.

Cauchy–Schwarz applied to the first moment, with Theorem 1 and (3.19) for the second, gives the lower proportion $\kappa/(1+\kappa)+o(1)$ in each parity. The same lower bound holds after weighting by the family sizes. Passing through fixed $\kappa<15/29$ gives
$$
 \liminf_{\substack{q\to\infty\\q\ \mathrm{prime}}}
 \frac{\#\{\chi\bmod q\ \mathrm{primitive}:L(1/2,\chi)\ne0\}}
      {\#\{\chi\bmod q\ \mathrm{primitive}\}}
 \ \ge\ \frac{15}{44}=0.340909\ldots .
$$
The normalized linear profile is $P(x)=x$, the unique linear choice with $P(0)=0$ and $P(1)=1$. Substituting Paper 11's length endpoint $\kappa=27/53$ into the linear-profile proportion $\kappa/(1+\kappa)$ gives the numerical benchmark $27/80$, and $15/44-27/80=3/880$. The two-piece construction of Khan, Milićević and Ngo includes a dual, Gauss-weighted sum and gives $5/13$. Solving $\kappa/(1+\kappa)>5/13$ in the present single-piece formula requires $\kappa>5/8$.

## 4. Entire height windows and the elementary range

### 4.1. Holomorphy of the exact remainder

Apply the block partition of §3.1 with $\eta_1=O(\eta+\xi)$ in its product and easy-block thresholds. Fix an oriented remaining block, with support independent of $t$ and orientation sign $\epsilon_B$ as in §3.1. For each congruence sign and each AFE branch, let $\mathscr S(z,t)$ be its off-diagonal expression with $r_0\ne0$, written in the oriented variables with its original coefficients and cutoffs. Let $\mathscr Z(z,t)$ be the exact zero-frequency expression obtained from the first Poisson summation in $m\bmod b'$, with the same weights, coefficients and nonzero displacements. Define the linear functional in the block weight
$$
 \mathscr R(z,t)=\mathscr S(z,t)-\mathscr Z(z,t)
 \tag{4.1}
$$
before decomposing any Möbius coefficient or truncating any Poisson frequency. All the $a,b,r_0$ sums in $\mathscr Z$ are finite by support. With $a=da', b=db', r_0=dr'$ in integer notation, the zero integral is over $m=b'v,\ n=\sigma(a'v-qr'/b')$, with measure $dv$. The compact positive supports ensure that the zero integral is holomorphic whenever the AFE weight is holomorphic in $t$.

Take $t=u+iv_t$ and $H_\eta=1/2-\eta$, with $0<\eta<1/8$. On $\Re s=\eta$, the real parts of the two gamma arguments in the direct numerator and in the combined reflected numerator are at least
$$
 \frac{1/2+p-|\Re z|-|v_t|+\eta}{2}
 \ \ge\ \eta-\frac1{2\ell}\qquad (|v_t|\le H_\eta).
$$
For the reflected branch first multiply the gamma ratios in (2.1) by $X_p$. Its numerators then have arguments $c_p+(-z\pm it+s)/2$, with the same common denominator as the direct branch. The real parts of the latter arguments are at least $\eta/2-1/(2\ell)$. For $\ell\ge2/\eta$ all three lower bounds can be weakened to $\eta/4$. Thus the arguments stay in the right half-plane a distance $\gg\eta$ from the first gamma pole. The direct and combined reflected kernels are holomorphic on a neighborhood of the closed strip. Stirling's formula on the $s$-line gives polynomial bounds in $1+|u|+|\Im s|$ for the ratios, uniformly in the strip. In particular, before the common factor $1/2$ in the gamma arguments, the pairs of imaginary parts are $u+v,-u+v$, with $v$ independent of the sign. Their absolute values sum to at least $2|u|$, and the denominator sum is at most $2|u|+2|\Im z|$. The Gaussian $e^{s^2}$ handles the remaining $\Im s$-dependence. These bounds justify differentiating the smooth weights and integrating the $s$-line locally uniformly.

In oriented variables the direct shifts are $(z+i\epsilon_B t,z-i\epsilon_B t)$, and the reflected shifts are $(-z+i\epsilon_B t,-z-i\epsilon_B t)$. Both branches therefore have the factor
$$
 m^{-i\epsilon_B t}n^{i\epsilon_B t}
   =(N/M)^{i\epsilon_B t}
     \left(\frac{n/N}{m/M}\right)^{i\epsilon_B t}.
$$
The normalized power stays in the smooth profile. Its modulus and fixed-order scaled derivatives are bounded by a fixed polynomial in $1+|u|$ on the strip. The scalar $(N/M)^{i\epsilon_B t}$ factors out of both terms of (4.1), including the integral that defines $\mathscr Z$. This uses only the labeling of the shifts and holds for different coefficient sequences and hard cutoffs. Set $r=\log_q(N/M)$. Apply Cauchy's theorem to $\int w_\tau(t)\mathscr R(z,t)\,dt$ on the rectangle over $|u|\le q^\xi$, with its displaced edge in the direction given by (4.2).
$$
 \Im t=H_\eta\epsilon_B\operatorname{sgn}(r),\qquad
 \big|(N/M)^{i\epsilon_B t}\big|
   =e^{-\epsilon_B r\ell\,\Im t}
   =q^{-H_\eta|r|}.
 \tag{4.2}
$$
For $r=0$ use the real segment. For an exchanged block the even window also permits first changing variables $t\mapsto-t$ in its real-height integral. The factor in (4.2) multiplies the estimate for the displaced exact difference $\mathscr R=\mathscr S-\mathscr Z$. The separate first Poisson zero term stays on the real axis with the equality diagonal and principal subtraction.

For the ends of this rectangle the block expressions have at most a fixed polynomial bound in $q$ and $1+|u|$, even by counting terms and using the compact support of the zero integrals. With $C_D$ uniformly bounded in (1.4), $\tau^{-1}=o(\ell)$ and $B/\tau=o(\ell)$, the scaled window is bounded on $|v_t|\le H_\eta$ by $q^{o(1)}(1+|u|)^{-D}$. Indeed $\tau^{-1}(1+H_\eta/\tau)^D e^{BH_\eta/\tau}=q^{o(1)}$. Choose $D$ large after fixing $\xi>0$, so the vertical edges, summed over all blocks, are $O(q^{-C})$ for any fixed target $C$ required here. In the finite rectangle the weights on the $s$-integral have fixed-order seminorms bounded by $q^{O(\eta)+O(\xi)+\varepsilon}$, apart from (4.2). Product truncation for $MN\gg q^{1+\eta_1}$ follows by moving $s$ right. Stirling there gains at most the conductor factor $(1+|u|)^{\Re s}$ times a fixed polynomial and a Gaussian-integrable power of $1+|\Im s|$, so $\eta_1$ can be chosen with $\eta_1>\xi$ and $\eta_1=O(\eta+\xi)$. The same reasoning controls tails after the $s$-line shifts in recombination.

On the real axis $|M_i|\ll\sqrt X$ by direct summation. For $1/4\le\sigma\le3/4$, a primitive nonprincipal character satisfies $|L(\sigma+it,\chi)|\ll q(1+|t|)$, by partial summation using $|\sum_{n\le y}\chi(n)|\le q$. Thus the tails of the full moment for $|t|>q^\xi$, uniformly in $|z|\le1/\ell$, are $O(q^{-C})$ with a sufficiently high $D$. The two-residue main term has a similar polynomial bound, uniformly across the removable singularity in $z$, using Stirling on the circle and the maximum-modulus principle. In §3 the main-term recombination for real $t$ with $|t|\le q^\xi$ uses only fixed powers of $1+|t|$. Choose $\xi$ small enough to absorb those powers in the available margins. The $t$-integrals on the real and shifted segments have window $L^1$ norms $q^{o(1)}$. These choices justify both the contour move and the real-axis recombination with fixed power savings.

### 4.2. A local Möbius threshold

Apply first Poisson truncation and the subsequent separated estimates of §3 only after (4.1)–(4.2). Use real logarithmic scales
$$
 a=\log_q A,\quad b=\log_q B,\quad r=\log_q(N/M),
 \quad x=\kappa-a,\quad y=\kappa-b,\quad h=b-a+r\ge0 .
$$
The bounds $x,y\ge0$ hold up to $O(1/\ell)$, which can be assigned to the small losses. By (3.4), $a\ge1-\kappa-O(\delta+\eta_1)$. For $\kappa<4/7$ the strict inequality $\kappa/2<2(1-\kappa)/3$ implies $q^{\kappa/2}<q^{2a/3}$ with a fixed margin when the block losses are small. Consequently only the coefficient-$1$ variable can be long when the numerator's threshold is
$$
 c=\frac{2a}{3}+\rho,\qquad \rho>0.
$$
The two-factor grouping has product scale $A$, and the long branch uses $A_2\ll A q^{-c}$. This threshold is chosen block by block.

Write $e=(17\kappa-9)/12$ and
$$
 L=\frac{x}{6}+y+\frac{\min(x,y)}4+\frac{|r|}2-\frac r4 .
 \tag{4.3}
$$
After omitting the arbitrarily small analytic and partition losses, the balanced fourth-moment exponent in §3, with the height shift, is
$$
 -\frac34+\frac a6+b+\frac{\max(a,b)}4+\frac r4-\frac{|r|}2
       +\frac{\rho}{4}
 =e-L+\frac{\rho}{4}.
 \tag{4.4}
$$
The first term in the fourth-moment bracket is needed when $a>b$. Both terms give exactly the maximum in (4.4). The Weil and Ramanujan exponents satisfy
$$
 -1+\frac a2+2b-c+\frac{r-|r|}{2}\ \le\ \frac{13\kappa-7}{6},
 \qquad
 -1+\frac{a+b}{2}+\frac{r-|r|}{2}\ \le\ \kappa-1,
 \tag{4.5}
$$
up to the same small losses, using $a\ge1-\kappa-O(\delta+\eta_1)$ in the first bound. The extra factor $q^{\eta|r|}$ from (4.2) is a small power since the geometry bounds $|r|$. The collision condition of §3 still has exponent $11\kappa/2-3$, which is already negative at $15/28$. The main-term recombination exponents $4\kappa-5/2$ and $3\kappa/4-1/2$ are also negative at $15/28$.

For $0<\kappa<9/17$, $e<0$ and $L\ge0$, so the elementary estimates suffice. In the rest of the range choose a small fixed margin $\lambda>0$. On $L>e+\lambda$ use (4.4), with $\rho/4$ and the other losses less than $\lambda/2$. On $L\le e+\lambda$ apply the estimates of §5 to the original nonzero first-Poisson block. Those estimates use the Möbius coefficient in the denominator. This choice is made before any coefficient decomposition on that block.

## 5. Spectral estimate and completion of Theorem 2

### 5.1. The remaining blocks

Write $A=q^a$, $B=q^b$, $N/M=q^r$, and orient the block by $AM\le BN$. Thus $h=b-a+r\ge0$. Set
$$
 x=\kappa-a,\qquad y=\kappa-b,\qquad
 e=\frac{17\kappa-9}{12},\qquad
 L=\frac{x}{6}+y+\frac{\min(x,y)}4+\frac{|r|}2-\frac r4.
$$
An $O(1/\log q)$ change in any scale exponent accounts for fixed support ratios. The proof below is given first with exact scale inequalities and $L\le e$. Each upper bound is a Lipschitz function of these exponents and the allowance in $L\le e$. The preliminary dyadic losses and the fixed frequency padding $\chi$ therefore enter the exponent bounds as separately controlled small errors. If $e<0$ is bounded away from zero, there are no remaining blocks once the allowances are sufficiently small. It suffices in the spectral argument to work with $9/17\le\kappa\le15/28$.

For $d=(a_{\mathrm{int}},b_{\mathrm{int}})=q^{\delta_d}$, use $u=a_{\mathrm{int}}/d$, $v=b_{\mathrm{int}}/d$, and put
$$
 A'=A/d=q^{a'},\qquad B'=B/d=q^{b'},\qquad
 a'=a-\delta_d,\qquad b'=b-\delta_d,\qquad c_*=a'+b'-1.
$$
A nonsquarefree $d$ contributes zero. At squarefree $d$,
$$
 \mu(du)\mu(dv)=\mu(u)\mu(v)\mathbf 1_{(uv,d)=1},
$$
and the mask on the right is a product of masks in $u$ and $v$. With $X_{\rm num},X_{\rm den}\le X$ the cutoffs after orientation, the supports are the integer intervals $u\le\lfloor X_{\rm num}/d\rfloor$, $v\le\lfloor X_{\rm den}/d\rfloor$, with their original weights. General smooth profiles use the same uniform extension across their respective cutoff endpoints specified in §1. With the two signs kept separate, the first Poisson frequency $g\ne0$ and the displacement $r'\ne0$ give $k_1=\pm r'g$. Choose a fixed small frequency padding exponent $\chi>0$ and take $\xi$ sufficiently small in terms of $\chi$ so that the first Poisson truncation in (3.6) uses $g$-length $\ll q^\chi B/(dM)$. The cutoffs on $r'$ and $g$ give
$$
 J=q^j\ll q^\chi\frac{B^2N}{d^2qM},\qquad
 j\le c_*+h+\chi+O(1/\ell),\qquad |k_1|\asymp J.              \tag{S.1}
$$
Fixed frequency padding contributes $O(\chi)$ to exponent bounds. Here $o(1)$ denotes terms tending to zero with $q$, including $O(1/\ell)$ from fixed support ratios. A nonempty block has $J\gg1$. To see the weight separation, restrict $r'$ and $g$ to signed dyads and fix the first Poisson integration variable $\widetilde x\asymp X_d$. The normalized arguments $v\widetilde x/M$, $u\widetilde x/N$, and $qr'/(vN)$ have bounded size on the support because $AM\le BN$ and $|r'|\ll BN/(dq)$. Fourier inversion of their fixed logarithmic profiles has $L^1$ cost $q^{O(\eta+\xi)+\varepsilon}$ by the normalized seminorm bounds in §4.1. The original weight in the integration variable contributes length $X_d=dM/B$. The product frequency $k_1$ then carries a divisor-bounded coefficient by summing the separated phases over $r'g=\pm k_1$, and one may further restrict it to signed dyads. The hard steps in $u,v$ can be kept in the coefficient slots until the $v$-factorization. Use the integer interpolation described for the fixed-height calculation whenever the $v$-step is Fourier separated over two factors, with $L^1$ cost $O(\log(2X))$. All resulting smooth profiles and divisor-bounded coefficients have the uniform losses used below.

Define $e_v(x)=e(x/v)$ for a positive integer $v$. The required finite exponential sum is a linear superposition of
$$
 \mathcal S=\sum_{\substack{u\asymp A',\ v\asymp B'\\(u,v)=1,\ (uv,d)=1}}
      \beta_u\mu(v)\sum_{|k_1|\asymp J}\omega_{k_1}e_v(qk_1\bar u),       \tag{S.2}
$$
with bounded or divisor-bounded coefficients. In Type I the $v$-profile is kept as a smooth weight times a sharp interval, so the estimate by total variation below applies before any Fourier expansion of that interval. In Type II all separated $v$-phases are put in the factor coefficients. In (S.2) the prime multiplier $q$ is coprime to $uv$. Relative to a bound for $\mathcal S/(A'B')$, the normalization of the moment, including the height shift in the limit of its small margin, is
$$
 \frac{X_dA'B'}{\sqrt{ABMN}}q^{-|r|/2}
   =d^{-1}q^{-h/2-|r|/2}.                                       \tag{S.3}
$$
We keep $d^{-1}$ external in every estimate. Its sum is logarithmic.

The remaining-block condition gives $x,y\ge0$, $y\le e$, $x\le6e$, $|r|\le4L$, and $h\le6L$. The last inequality follows from $h=x-y+r\le x+\max(r,0)\le6L$. It follows that
$$
 a'-\frac{b'}2\ge1-h-\frac{3b'}2\ge1-6e-\frac{3\kappa}2\ge\frac17,
$$
using $c_*+h\ge j\ge0$. Also $b=\kappa-y\ge1/2$ in the stated range, so $(1/2-b')_+\le\delta_d$, where $z_+=\max(z,0)$. The threshold
$$
 t_0=\min\left\{\frac{b'}3,\frac{1-2a'+b'}3\right\}
$$
satisfies
$$
 t_0-j\ge\min\left\{1-\frac{5\kappa}3+\frac53(y+\delta_d)-r,
 \frac{4-7\kappa}3+\frac23 x+\frac53y+\frac73\delta_d-r\right\}
 \ge\min\{1/14,1/21\}>5/112.                                   \tag{S.4}
$$
In the final step substitute $\kappa=15/28$ and $r\le4e$, since the resulting functions decrease with $\kappa$. In particular all factor scales below are in positive polynomial ranges, $t_0\le b'/3$, and $j<t_0$ with a uniform margin.

#### Factorization and the two elementary rows inside the spectral calculation

Use the Möbius splitting on the modulus side $v\asymp B'$. Put $R_0=q^{t_0}$, $\mu_s=\mu\mathbf 1_{[1,R_0]}$, $\mu_l=\mu-\mu_s$, and write $\mathbf 1(n)=1$. The identity
$$
 \mu=\mu_l*\mu_l*\mathbf 1+2\mu_s-\mu_s*\mu_s*\mathbf 1
$$
follows from $\mu*\mathbf 1=\delta_1$. The middle term vanishes on the support. Combine the two short factors in the last convolution. Their product at most $R_0$ gives Type I, with coefficient $\mathbf 1$ on the other factor. The remaining pieces have two scales at least $R_0$, because $R_0^3\le B'$. They give Type II, with the shorter factor of scale $D_0=q^t$, $t_0\le t\le b'/2$, and the other of scale $B'/q^t$. These ranges allow fixed constants. The masks modulo $d$ factor into masks for the two factors.

In Type I fix $u,k_1$ and the short divisor $f\ll R_0$. Write $v=fm_0$ and apply additive reciprocity. The reciprocal phase is $e_u(-qk_1\bar f\bar m_0)$ times $e(qk_1/(ufm_0))$. The latter phase has normalized derivative $O(q^{h+\chi})$ on the block by (S.1), and hence contributes this factor to the total variation in $m_0$. The mask in $m_0$ is expanded over divisors of $d$, each coprime to $u$. Completion modulo $u$ has zero coefficient $u^{-1}$ times the exact weighted integer sum, bounded by $q^{O(\eta+\xi)+\varepsilon}B'/(fu)$ with the additional divisor in the denominator if one was introduced. The Ramanujan sum is at most $(u,qk_1)$, whose average over $u\asymp A'$ is $O(q^\varepsilon A')$ by divisor expansion. For a nonzero residue $\ell$, the Fourier coefficient is $\ll q^{h+O(\chi+\eta+\xi)+\varepsilon}/\min(\ell,u-\ell)$ by discrete partial summation. The Weil bound and the estimate
$$
 \sum_{1\le\ell\le u/2}\frac{(u,qk_1,\ell)^{1/2}}\ell
 \ll\tau(u)\log(2u)
$$
followed by the $u,f,k_1$ counts give $q^{h+\varepsilon}(A')^{3/2}R_0J$. After division by $A'B'$ the two exponents are $j-a'$ and $j+t_0+a'/2-b'+h$. Including (S.3), with its $d^{-1}$ external, the nonzero row is bounded by
$$
 \begin{aligned}
 &\frac{7\kappa-4}{6}+\frac{2x}3-\frac{11y}6
        +\frac{3r-|r|}2-\frac{7\delta_d}6\\
 &\hspace{2cm}\le\frac{7\kappa-4}{6}+4e.
 \end{aligned}                                                    \tag{S.5}
$$
For the first bound insert $j\le c_*+h$ and $t_0\le(1-2a'+b')/3$. For the second, use $2x/3+(3r-|r|)/2\le4L$. The zero row is at most $\kappa-1+3e$, which is smaller throughout this range.

In Type II put $D_0=q^t$ and $M_0=B'/D_0$. In each short-factor stratum $s=(f,q)$, write $f=sf'$, $D_s=D_0/s$, and $P=q/s$. This gives $(f',P)=1$. Cauchy–Schwarz in $u$ and the long factor $m_0$ costs $q^\varepsilon A'M_0$ before the square. Smooth positive majorants in the $u,m_0$ variables may now be inserted. For two reduced short factors $f_1'=g_0\alpha, f_2'=g_0\beta$, $(\alpha,\beta)=1$, put $Q_c=g_0\alpha\beta$. The combined phase is
$$
 e_{Q_cm_0}(P\Delta\bar u),\qquad
 \Delta=\beta k_{1,1}-\alpha k_{1,2},\qquad (P,Q_c)=1.
$$
Write $T=D_s/g_0$. For any dyadic $V\le|\Delta|<2V$, the coefficient sequence $A_\Delta$ obtained by grouping these pairs satisfies
$$
 \|A_{\pm V}\|_2^2\ll q^\varepsilon\min(J^2R_f^{\,\mathrm{sz}},V(R_f^{\,\mathrm{sz}})^2),
 \qquad V\ll JT,qquad R_f^{\,\mathrm{sz}}=1+J/T.            \tag{S.6}
$$
Indeed each fibre is a segment of a translate of $\mathbb Z(\alpha,\beta)$ with $O(1+J/T)$ points, and there are $O(J^2)$ pairs in total. The case $\Delta=0$ has pairs $k_{1,1}=l\alpha, k_{1,2}=l\beta$ with $0<|l|\ll J/T$. Summing the $O(T^2)$ factor pairs on each $g_0$-dyad gives $O_\varepsilon(q^\varepsilon JD_s)$ such pairs over the whole stratum. Their normalized square gives exponent $(j-t)/2$ after the square root.

For $\Delta\ne0$, Poisson in $u\bmod Q_cm_0$ gives the prefactor $A'/(Q_cm_0)$ and the sum $S(P\Delta,k;Q_cm_0)$ weighted by $\widehat W_A(kA'/(Q_cm_0))$. At $k=0$ the unnormalized sum satisfies
$$
 \sum_{m_0\asymp M_0}\frac{|S(P\Delta,0;Q_cm_0)|}{Q_cm_0}
 \ll q^\varepsilon\frac{(Q_c,\Delta)}{Q_c}.
$$
Indeed $(Q_c,P)=1$ gives $(Q_cm_0,P\Delta)\le (Q_c,\Delta)(m_0,P\Delta)$, and divisor expansion gives $\sum_{m_0\asymp M_0}(m_0,P\Delta)/m_0\ll q^\varepsilon$ since $P\Delta\ne0$ has polynomial size in $q$. To sum over the short pairs, use
$$
 \frac{(Q_c,\Delta)}{Q_c}
 \le\frac{(g_0,\Delta)(\alpha,k_{1,1})(\beta,k_{1,2})}{g_0\alpha\beta}.
$$
In a $g_0$-dyad, sum in $g_0$ first with fixed $\alpha,\beta,k_{1,1},k_{1,2}$, then in $\alpha,\beta$. In each sum the estimate $\sum_{n\asymp U}(n,L')/n\ll\tau(|L'|)$ follows from the divisor expansion of the gcd, and $L'\ne0$ in each application. The bound is $q^\varepsilon J^2$ before the Poisson prefactor and the cost of Cauchy–Schwarz. The normalized exponent after the square root is $j-t/2-b'/2$. Combining the two Type II elementary terms with (S.3), the first is at most $(c_*-t_0)/2$. The second is at most $(c_*-t_0)/2+(a'-1+h)/2$, which is smaller since $a'+h<1$. Thus both are bounded by
$$
 \max\{(5\kappa/3-1)/2,(7\kappa-4)/6\}.                       \tag{S.7}
$$

#### Separation and summation over the inverse spectrum

For $\Delta k\ne0$, use a smooth dyadic partition $\psi_2(|k|/K')$ and split both signs. Put $C=Q_c M_0$ and $K=C/A'$. Repeated integration by parts in $W_A$ removes dyads beyond the cutoff $Kq^{\chi}$ at an arbitrary fixed power saving, by taking the derivative order sufficiently large. A fixed dyadic overlap factor may be absorbed by first applying the decay with $\chi/2$. On a retained dyad $(n,k)=(|\Delta|,|k|)$, the sum to be estimated after extracting $A'/C$ has weight
$$
 W(n/V,k/K',c/C)=\frac{W_M(c/C)}{c/C}
   \widehat W_A\left(\epsilon_k\frac{K'}K\frac{k/K'}{c/C}\right),
 \qquad c=Q_cm_0,
$$
with fixed smooth cutoffs in the normalized variables. Here $\epsilon_k$ is the original sign of $k$, and the smooth dyadic cutoff remains in the $k$-sequence. Normalize the Bessel scale by $Y=4\pi\sqrt{PVK'}/C$. With
$$
 F(z_1,z_2,z_3)=\frac{\sqrt{z_1z_2}}{z_3}
             W\left(z_1,z_2,\frac{\sqrt{z_1z_2}}{z_3}\right),
 \quad
 \phi_{\xi,\xi'}(y)=\iint F(z_1,z_2,y/Y)e(-z_1\xi-z_2\xi')\,dz_1dz_2,
$$
the weight is separated by Fourier inversion into the two coefficient sequences $A_n e(n\xi/V)$ and $\psi_2(k/K')e(k\xi'/K')$, and the inverse Kuznetsov sum is
$$
  \sum_{Q_c\mid c}\frac{S(Pn,\pm k;c)}{c}
       \phi_{\xi,\xi'}(4\pi\sqrt{Pnk}/c).
$$
The change from a sum without $1/c$ contributes the external factor $C$. The test function is supported on fixed ratios of $Y$, with every fixed scaled seminorm bounded by $O_B((1+|\xi|)^{-B}(1+|\xi'|)^{-B})$. This follows by differentiating the scaled weight and using the Schwartz seminorms of $\widehat W_A$ to absorb powers of $K'/K$. It justifies integrating the estimates below over all Fourier variables. These are the separation and test-function estimates of Paper 6, (Sp.2)–(Sp.3), with $A',B'$ in the two finite coefficient slots.

Use the inverse Kuznetsov formula at $(\infty,\infty)$ for level $Q_c$, with the usual $1/\cosh(\pi t_F)$ Maass measure when the Fourier coefficients are normalized to $\sqrt{|n|}\rho_F(n)$, and the square-root Petersson normalization in holomorphic weight. The inverse formula is [BHM, (2.10)–(2.12)]. The sign of the second index is handled by reflection, which preserves each spectral norm. For the regular Maass, holomorphic, and continuous transforms, with $T_*=|t_F|$, the weight, or the real Eisenstein parameter as appropriate, Paper 6, (Sp.8), gives the following bound for nonnegative even integers $B$. We use only $B=0,4$.
$$
 |\mathcal B(T_*)|\ll_B M_{\phi,B}
    \frac{1+|\log Y|}{1+Y}
    \left(\frac{1+Y}{1+T_*}\right)^B,
 \qquad M_{\phi,B}=\max_{i\le B+1}Y^i\|\phi^{(i)}\|_\infty.    \tag{S.8}
$$
For clarity, the zeroth-order estimate follows by inserting the integral representations with phases proportional to $\sin v$, $\cosh v$, or $\sinh v$. Integration once against the compactly supported $\phi$ gives the integrand bound $M_{\phi,0}\min(1,(Y|f(v)|)^{-1})$. The elementary split at $Y^{-1}$ near simple zeros when $Y\ge1$, or at $O(1+|\log Y|)$ for the hyperbolic phases when $Y<1$, gives $(1+|\log Y|)/(1+Y)$. Applying the Bessel equation under $dy/y$ repeatedly gives the higher-order factor in (S.8). Exceptional Maass parameters have the form $i\theta$, $0<\theta\le\nu=7/64$ by [Kim–Sarnak]. The small-argument $K_{2\theta}$ bound and the mean-value estimate in the order of the $J$-difference give a bound $M_{\phi,0}(1+|\log Y|)(1+Y^{-2\nu})$. The large-argument kernels for these parameters are uniformly bounded. Thus there is a power cost from the exceptional factor only when $Y<1$.

Here are the arithmetic factors accompanying these transforms. At primitive level $Q_0\mid Q_c$, take oldform dilations $u_0,v_0\mid Q_c/Q_0$. Their joint multiplier is at most $q^\varepsilon(Q_0/Q_c)\sqrt{u_0v_0}$, by the level-index normalization and the Fourier coefficient scaling on each dilation. The oldform basis expansion in [KY, §3.5] and [BM, §6] costs $q^\varepsilon$ in its coefficients, which may be bounded before the spectral squares. Since $(P,Q_c)=1$, extract the Hecke factors at $P$ by
$$
 R_F(Pl)=\sum_{r_M\mid(P,l)}\mu(r_M)\lambda_F(P/r_M)R_F(l/r_M).
$$
At fixed $r_M$, the first square has the single index $P/r_M$. In the second, the product $\lambda_F(l)\lambda_F(k)$ groups at indices $lk/f^2$, with $f\mid(l,k)$ and $(f,Q_0)=1$. The resulting sequence is supported up to $O(VK'/(u_0v_0r_M))$ and has norm at most $q^\varepsilon(K'/v_0)^{1/2}\|A_{u_0r_M\cdot}\|_2$. Indeed for each $f$ it is a convolution of two sequences of lengths $V/(u_0r_M f)$, $K'/(v_0 f)$ with the second smooth dyadic coefficient and its Fourier phase. Cauchy–Schwarz on each product uses the divisor bound. Summing over $f$ costs $q^\varepsilon$ by the harmonic sum in the second length and the divisor multiplicity in the first square norm.

At regular spectral cutoff $U\ge1$, the two discrete large sieves give $q^\varepsilon U^\varepsilon(U^2+\sqrt{P/r_M}/Q_0)$ and $q^\varepsilon(U^2+VK'/(u_0v_0r_MQ_0))\|d_{\mathrm{seq}}\|_2^2$, respectively. They give the corresponding estimates with $U=1$ on the exceptional spectrum. These are the singleton and sequence bounds used in Paper 6, from Deshouillers–Iwaniec and Pascadi’s Lemmas G and H. Taking square roots, the arithmetic multipliers apart from the lift are
$$
 \left(\frac{K'}{v_0}\right)^{1/2}\|A_{u_0r_M\cdot}\|_2
 \left(1+\frac{\sqrt{P/r_M}}{Q_0}\right)^{1/2}
 \left(1+\frac{VK'}{u_0v_0r_MQ_0}\right)^{1/2}.               \tag{S.9}
$$
For the continuous spectrum, the induced Hecke basis has $|\lambda_t(P/r_M)|\le\tau(P/r_M)$. The two remaining Hecke polynomial lengths are at most $V/r_M$ and $K'$ at level $Q_c$. The continuous large sieve gives $(1+V/Q_c)^{1/2}(1+K'/Q_c)^{1/2}\sqrt{K'}\|A\|_2$ after the spectral powers are extracted, and there is no exceptional term.

The regular powers on successive layers cost $U^{2+\varepsilon'}$ after the square roots in (S.9). Summing (S.8) at $U_*=1+Y$ and at $2^j U_*$, with $B=4$ on the higher layers, gives
$$
 M_{\phi,4}\frac{1+|\log Y|}{1+Y}
 \left(U_*^{2+\varepsilon'}+(1+Y)^4\sum_{j\ge0}(2^jU_*)^{-2+\varepsilon'}\right)
 \ll M_{\phi,4}(1+|\log Y|)(1+Y)^{1+\varepsilon'}.           \tag{S.10}
$$
This retains the full regular scale cost from Paper 6. From $V\ll JD_s/g_0$, $K'\ll (C/A')q^\chi$, and $Q_c\asymp D_s^2/g_0$ one gets
$$
 Y^2\ll q^{j-c_*+\chi}\ll q^{h+O(\chi)}.
$$
The regular scale factor is $O(q^{h/2+O(\chi+\varepsilon')+o(1)})$ before the outer Type II square root. Hence it adds $h/4$ to each spectral exponent for $\mathcal S/(A'B')$ up to $O(\chi+\varepsilon')+o(1)$. The same upper bound applies if this cost is included on the exceptional contribution. Its additional power cost, accounted for below, is governed by $1+Y^{-2\nu}$. The fixed polynomial scale bounds absorb the logarithm.

#### The three spectral exponent rows

Let $S=\log_qs$, $G=\log_qg_0$, $Q=\log_qQ_c$, $Q_0^\flat=\log_qQ_0$, $U_0=\log_qu_0$, $V_0=\log_qv_0$, $R_M=\log_qr_M$, $X_V=\log_qV$, and $K_V=\log_qK'$. The scale constraints in the exponent calculation are, up to $O(1/\ell)$ from fixed support ratios,
$$
\begin{gathered}
 Q=2t-2S-G,\quad S+G\le t,\qquad
 0\le X_V\le X_0=j+t-S-G,\qquad
 0\le K_V\le K_0+\chi,\qquad K_0=b'+t-a'-2S-G,\\
 Q_0^\flat+U_0,\ Q_0^\flat+V_0\le Q,\qquad R_M\ge0 .
\end{gathered}
$$
The endpoint for a retained $K'$ dyad is $K_0+\chi$. The endpoint expressions below are piecewise affine and have uniformly bounded slopes. Evaluating at $K_0$ in place of $K_0+\chi$ adds $O(\chi)$ to the upper bounds, using the same real formulas when $K_0<0$. The padding of $j$ in (S.1) likewise contributes $O(\chi)$ in the final endpoint bounds. Denote
$$
\begin{gathered}
 R_f=(j-t+S+G)_+,\quad m_2=\min(2j+R_f,X_V+2R_f),\\
 D_1=((1-S)/2-Q_0^\flat)_+,\qquad
 B_1'=(2(Q+b'-t)-(1-S)-X_V-K_V)_+,\quad
 \mathfrak B=2(t-b'-2S-G).
\end{gathered}
$$
The exponent $m_2$ measures the squared fibre norm in (S.6), $D_1$ bounds the singleton density, and $B_1'$ bounds the power of $Y^{-2}$ when $Y<1$. A $g_0$-dyad contributes $O(D_0^2/(s^2q^G))$ short-factor pairs. The product of the Cauchy–Schwarz and Poisson prefactors, the weight separation factor $C$, and the square of the $A'B'$-normalization gives
$$
 \frac{A'M_0\,(A'/C)\,C}{(A'B')^2}=\frac1{D_0 B'}.
$$
Combining this with the pair count gives the prefix $\mathfrak B$ in four times the final exponent $F$, before the common $h/4$ and (S.3). The exponent is multiplied by four because the Type II square root is external and the factorization of the sieve densities already uses square roots. The number of remaining choices of lift, level, and Hecke divisors is divisor-bounded.

For the discrete contribution, the common additional prefix in $4F$ is
$$
 2(Q_0^\flat-Q)+U_0+V_0+D_1+2\nu B_1'.
$$
Expanding the last square root in (S.9) as a sum of the unit part and the length part, the two additions to that prefix are respectively
$$
 K_V-V_0+m_2,\qquad
 2K_V+X_V+m_2-U_0-2V_0-R_M-Q_0^\flat.
$$
For the unit part, the level and lift terms obey
$$
 2(Q_0^\flat-Q)+U_0+D_1\le ((1-S)/2-Q)_+ .
$$
To check this, write $z=Q-Q_0^\flat$ and use $-z+(u+z)_+\le u_+$ with $u=(1-S)/2-Q$. Move $K_V$ to $K_0+\chi$, since its net slope is at least $1-2\nu$, and evaluate at $K_0$ with the stated $O(\chi)$ allowance. At the unpadded endpoint $B_1'=(c_*-j+X_0-X_V)_+$. The maximum of $m_2+2\nu B_1'$ occurs at $X_V=2j-R_f$, since the slopes before and after that point are respectively nonnegative and nonpositive. This point lies in $[0,X_0]$ by $j\le t$ and $S+G\le t$. The difference $X_0-(2j-R_f)=(t-S-G-j)_+$ gives the upper bound $B_1'\le(c_*-j)_++(t-j)_+$ there. Finally $R_f\le S+G$ and
$$
 ((1-S)/2-Q)_+\le(1/2-2t)_++3S/2+G.
$$
Substitution leaves a nonpositive $-7S/2-G$, yielding the common diagonal row of the spectral estimate.

For the length part, use $Q_0^\flat+D_1\le Q+((1-S)/2-Q)_+$, $m_2\le2j+S+G$, and move $X_V,K_V$ to their upper endpoints and replace $K_0+\chi$ by $K_0$ with the stated $O(\chi)$ allowance. The net slopes are at least $1-2\nu$ and $2-2\nu$, respectively. Now $B_1'=(c_*-j)_+$; the same bound for $((1-S)/2-Q)_+$ leaves a nonpositive remainder $-3S-G-V_0-R_M$. This gives the complete old density row at all levels.

For the continuous spectrum the arithmetic multiplier above and (S.6) give
$$
 4F\le\mathfrak B+2j+R_f+K_V+(X_V-Q)_++(K_V-Q)_+.
$$
Move $X_V,K_V$ to the endpoints, evaluate the $K_V$ expression at $K_0$ with the same $O(\chi)$ allowance, and use $(X_0-Q)_+\le S$, $(K_0-Q)_+=(b'-a'-t)_+$, and $R_f\le S+G$. The remaining $-4S-2G$ is nonpositive. In summary, the three unpadded upper bounds before adding $h/4$ and the exponent from (S.3) are
$$
\begin{array}{c|l}
 \text{row} & \text{upper bound for }4F\\ \hline
 \text{complete old density} &
 3j+3t-2a'+(1/2-2t)_++2\nu(c_*-j)_+\\
 \text{discrete common diagonal} &
 2j+3t-a'-b'+(1/2-2t)_++2\nu(c_*-j)_++2\nu(t-j)_+\\
 \text{continuous spectrum} &
 2j+3t-a'-b'+(b'-a'-t)_+
\end{array}                                                     \tag{S.11}
$$
These are the full old estimate of Paper 6 and its common diagonal and continuous estimates, with the large-$Y$ factor already computed in (S.10).

Each bound is increasing in $j,t$ on this range. The smallest possible $j$-slope is $2-4\nu>0$, and the smallest possible $t$-slope is at least $1$. Take $t=b'/2$ and use the padded upper endpoint of $j$ from (S.1). Replacing that endpoint by $\max\{0,c_*+h\}$ costs $O(\chi)+O(1/\ell)$. There $(c_*-j)_+=0$, $(b'-a'-t)_+=0$, and $(t-j)_+\le b'/2$. In the remaining linear terms replace $\max\{0,c_*+h\}$ by $c_*+h$, with the same order of error if $c_*+h<0$. Adding $h/4-h/2-|r|/2$ and leaving $d^{-1}$ external gives the following bounds before these losses.
$$
\begin{aligned}
 F_{\rm dens}^{\,*}
 &\le \frac{a'}4+\frac{9b'}8-\frac34+\frac{(1/2-b')_+}{4}
       +\frac h2-\frac{|r|}2,\\
 F_{\rm diag}^{\,*}
 &\le \frac{a'}4+\frac{5b'}8-\frac12+\frac{(1/2-b')_+}{4}
       +\frac h4-\frac{|r|}2+\frac{\nu b'}4,\\
 F_{\rm cont}^{\,*}
 &\le \frac{a'}4+\frac{5b'}8-\frac12+\frac h4-\frac{|r|}2 .
\end{aligned}                                                    \tag{S.12}
$$
As $(1/2-b')_+\le\delta_d$, the positive parts are absorbed by the decrease from $a',b'$ to their unreduced scales $a,b$ in the linear terms. Substitute $h=x-y+r$ in the density bound. It becomes at most
$$
 \frac{11\kappa-6}{8}+\frac x4-\frac{13y}{8}
        +\frac{r-|r|}{2}-\frac{9\delta_d}{8}
 \le\frac{11\kappa-6}{8}+\frac{3e}{2}
 =\frac{28\kappa-15}{8}.                                         \tag{S.13}
$$
For the other two rows, using $a,b\le\kappa$ and $h\le6e$ gives the conservative bounds $(7\kappa-4)/8+\nu\kappa/4+3e/2$ and $(7\kappa-4)/8+3e/2$. Substituting $h=x-y+r$ directly in (S.12) also gives the bounds $(7\kappa-4)/8+\nu\kappa/4$ and $(7\kappa-4)/8$, respectively. The term in $x$ cancels, the term in $y$ is nonpositive, and $r/4-|r|/2\le0$.

The following values are exponents of $q$, before arbitrarily small losses. In the Type I and Type II rows the displayed bounds cover their zero or equal-frequency terms.

| Contribution | Upper bound | At $\kappa=15/28$ |
|---|---:|---:|
| Type I | $(7\kappa-4)/6+4e$ | $-1/168$ |
| Type II, equal difference and second Poisson zero | $\max\{(5\kappa/3-1)/2,(7\kappa-4)/6\}$ | $-1/24$ |
| Complete old spectral density | $(28\kappa-15)/8$ | $0$ |
| Spectral common diagonal | $(7\kappa-4)/8+\nu\kappa/4+3e/2$ | $-23/7168$, or $-119/7168$ by direct substitution |
| Continuous spectrum | $(7\kappa-4)/8+3e/2$ | $-1/56$, or $-1/32$ by direct substitution |
| Numerator elementary Weil | $(13\kappa-7)/6$ | $-1/168$ |
| Numerator elementary Ramanujan | $\kappa-1$ | $-13/28$ |
| Elementary collision condition | $11\kappa/2-3$ | $-3/56$ |
| Main-term recombination, first error | $4\kappa-5/2$ | $-5/14$ |
| Main-term recombination, second error | $3\kappa/4-1/2$ | $-11/112$ |

Indeed $e=1/112$ at this endpoint, $3e/2=96/7168$, $(7\kappa-4)/8=-224/7168$, and $\nu\kappa/4=105/7168$. The first two rows follow by substituting $\kappa=15/28$ in (S.5) and (S.7). The five elementary auxiliary entries follow by the displayed linear substitutions. The bounds increase with $\kappa$. At every fixed $\kappa<15/28$ the density row is strictly negative as well. Choose the allowance in $L\le e+\mathrm{margin}$ first small enough relative to these strict margins, and then the local Vaughan slack, the complex shift loss, the dyadic and derivative truncation losses, and the divisor exponents sufficiently small. This gives a uniform power saving after summing the logarithmic numbers of dyads and the external weight $d^{-1}$.

### 5.2. Completion of the entire-window estimate

For fixed $\kappa<15/28$ all five rows of the remaining-block estimate are strictly negative, with the density envelope $(28\kappa-15)/8<0$. At $\kappa<9/17$ the elementary argument in §4 suffices. Otherwise choose $\lambda$ small relative to the smallest of the available spectral margins. Choose $\rho$ so that $\rho/4<\lambda/4$, and choose the geometric and contour losses and the fixed frequency padding $\chi$ small relative to $\lambda$ and the spectral margins. After fixing the finite derivative orders needed for localization, take $\xi$ sufficiently small relative to these margins and to $\chi$; then take the height decay order in (1.4) sufficiently large. Logarithmically many blocks and the $\sum d^{-1}$ in (S.3) cost $q^\varepsilon$. It follows from (4.1)–(4.2) that the sum of the height integrals of the hard-block remainders is $O(q^{-\Delta_1})$ for some $\Delta_1>0$, uniformly on $|z|=1/\ell$. The real-height contributions in §3.4 and the easy regions have independent power savings, and their residues give the integral of $\mathcal D_p(\omega;z+it,z-it)$.

The difference of the two integrated expressions is holomorphic in $|z|\le1/\ell$. For $I_p$ this follows from the primitive $L$-functions and the real-axis polynomial bound in §4.1. For $\mathcal D_p$ it follows from cancellation in (1.1), with the same locally uniform integrability obtained on a slightly larger $z$-circle. The maximum-modulus principle now gives the bound at $z=0$. The same proof applies uniformly to a family of entire windows when (1.4) holds with the same fixed $D$ and a uniform bound on $C_D$, and $\tau^{-1}=o(\ell)$ and $B/\tau=o(\ell)$. The cost off the real axis is then $q^{o(1)}$.

### 5.3. Transfer to compactly supported smooth windows

Fix a real even $w\in C_c^\infty(\mathbb R)$. In this paragraph take the Fourier transform with phase $e^{-iu\xi}$ and inversion factor $1/(2\pi)$. Choose an even real $\vartheta\in C_c^\infty([-2,2])$, equal to one on $[-1,1]$, and put
$$
 L_0=\ell^{(1-b)/2},\qquad
 w_{L_0}(u)=\frac1{2\pi}\int_{\mathbb R}
       \widehat w(\xi)\vartheta(\xi/L_0)e^{iu\xi}\,d\xi .
 \tag{5.1}
$$
For fixed width use $b=0$ in the choice of $L_0$ and $\tau=1$. For any fixed $D$ the $L^1$ norms of the first $D$ derivatives of $\widehat w(\xi)\vartheta(\xi/L_0)$ are bounded uniformly in $L_0\ge1$. Integration by parts in $\xi$ gives
$$
 |w_{L_0}(u+iv)|\ll_{w,D}
       (1+|v|)^D e^{2L_0|v|}(1+|u|)^{-D}.
$$
The constants $C_D$ in this bound are uniform in $L_0$. After scaling, $\tau^{-1}=o(\ell)$ and $B/\tau=2L_0/\tau=2\ell^{(1+b)/2}=o(\ell)$, also for the fixed-width convention $b=0$. The exponential-type cost on the line in §4.1 is $\exp(O(L_0/\tau))=q^{o(1)}$. The uniform version of part (a) applies to this approximation.

Define $\operatorname{sinc} u=\sin(u)/u$, with value $1$ at zero, and
$$
 E_K(u)=\operatorname{sinc}(u-\pi/4)^{2K}
       +\operatorname{sinc}(u+\pi/4)^{2K}.
 \tag{5.2}
$$
For any positive integer $K$ it is real even, entire and strictly positive on $\mathbb R$. There are no simultaneous sinc zeros, since the two shifted zero sets differ by $\pi/2$. The numerators satisfy $\sin^2(u-\pi/4)+\sin^2(u+\pi/4)=1$, so for large real $|u|$ one summand gives a constant times $|u|^{-2K}$. On a compact real interval positivity gives the lower bound. Thus $E_K(u)\asymp_K(1+|u|)^{-2K}$ on $\mathbb R$. In the complex plane it satisfies the strip bound in (1.4) with $D=2K$ and $B=2K$, by the exponential bound for sine away from the removable denominator zeros and $\operatorname{sinc} z=\frac12\int_{-1}^1 e^{izs}\,ds$ near them. Fix $K$ large enough for part (a). For every $J_0>0$,
$$
 |w(u)-w_{L_0}(u)|\ll_{w,J_0,K}L_0^{-J_0} E_K(u)
 \qquad(u\in\mathbb R).
 \tag{5.3}
$$
In fact all derivatives of $\widehat w$ decay rapidly. Differentiating $\widehat w(\xi)(1-\vartheta(\xi/L_0))$ up to $2K$ times gives $L^1$ bounds $O_{w,J_0,K}(L_0^{-J_0})$. Fourier inversion bounds the difference times $(1+|u|)^{2K}$, yielding (5.3).

At $z=0$ the full moment for equal coefficients is nonnegative at every real height. For different coefficient polynomials or cutoffs use
$$
 |M_1(\chi)\overline{M_2(\chi)}|
 \le \tfrac12(|M_1(\chi)|^2+|M_2(\chi)|^2).
$$
By (1.2), the combined main-term kernel at the original integers $u_1,u_2\le X$ is bounded by
$$
 \frac{(u_1,u_2)}{u_1u_2}\,O_\kappa\!\left(\ell+\log(2+|t|)\right).
$$
Here $\Re\psi(c_p+it/2)=O(1+\log(2+|t|))$ by Stirling on that vertical line, and $\log(ab)=O(\ell)$ in (1.2). The sum of $(u_1,u_2)/(u_1u_2)$ is $O((1+\log X)^3)$ by writing $u_1=da,u_2=db$ and summing $d^{-1}(1+\log(X/d))^2$. Consequently the integrated absolute main term against $E_{K,\tau}(t)=\tau^{-1}E_K(t/\tau)$ is $O(\ell^4)$, uniformly for $0<\tau\le1$. Applied to $E_{K,\tau}$ and to each equal pair, part (a) and positivity give the same $O(\ell^4)$ bound for the integrated full moment and therefore for the absolute mixed moment.

Combining (5.3) with these two bounds, the replacement of the approximation by the original scaled window changes the difference in (1.5) by $O_{w,J_0,K}(L_0^{-J_0}\ell^4)$. This is $O_{w,b,\kappa,A}(\ell^{-A})$ on taking $J_0$ large in terms of $A,b$. Together with part (a) for $w_{L_0}$, it proves part (b), including fixed width.

## 6. Comparison of the frequency ranges

### 6.1. Arbitrary coefficients and trilinear estimates

Bettin and Chandee's trilinear estimate is the input in Bui, Pratt, Robles and Zaharescu's arbitrary-coefficient theorem at prime conductor. To compare the ranges on the same scale, the first term in [BPRZ, Proposition 3.1, (3.4)] has size at most

$$
q^{-17/20+\varepsilon}(AB)^{-3/20}(AM+BN)^{17/10}
(A+B)^{1/4}(MN)^{-17/20}.
$$

On the symmetric shape $A\asymp B\asymp q^\kappa$, $M\asymp N$, the powers in the two terms of [BPRZ, Proposition 3.1, (3.4)] are $(33\kappa-17)/20$ and $(15\kappa-8)/8$. The first limits this shape to $\kappa<17/33$. The full prime-conductor argument must also allow, for instance, $A\asymp B\asymp N\asymp q^\kappa$, $M\asymp q^{2-3\kappa}$. On this shape the first power is $(101\kappa-51)/20$, giving the $51/101$ threshold when the whole range of blocks is included. The same fraction $17/33$ occurs in Bettin, Chandee and Radziwiłł's theorem for an arbitrary polynomial twisting the height-averaged Riemann zeta function. The symmetry calculation here is for a class of prime-conductor blocks. [BC, Theorem 1](https://arxiv.org/html/1502.00769#Thmtheorem1), [BPRZ, Proposition 3.1 and §4.2](https://arxiv.org/abs/1808.10803), [BCR, Theorem 1](https://arxiv.org/abs/1411.7764).

Pascadi's November 2026 argument gives the zeta height-aspect range $\sigma<207/389$. In Corollary 4.8 of that preprint, one term of the trilinear bound relative to the common scale of the two long sequences is $\sqrt{|\vartheta|K}/D$, where $K$ bounds the variable multiplied by $\vartheta$ and $D$ bounds both long sequence lengths. Direct insertion of the present phase uses $\vartheta=q$, $K=J$, $D\asymp\max(A/d,B/d)$. When $M\asymp N$ and $AM\le BN$, one has $D\asymp B/d$. On a nonempty frequency dyad attaining the unpadded frequency ceiling $J\asymp B^2/(d^2q)$,

$$
\frac{\sqrt{qJ}}{D}\asymp 1.
$$

Smaller dyads have the ratio scaled by the square root of their relative frequency length, while the padding $q^\chi$ allows a factor $q^{\chi/2}$ beyond the unpadded ceiling. At the full extreme used above with $d=1$, the ratio at the unpadded ceiling grows as $q^{2\kappa-1}$. This calculation concerns direct substitution in the corollary with a fixed prime multiplier. [Pascadi, Corollaries 1.3 and 4.8](https://arxiv.org/html/2611.34917v1).

### 6.2. Balanced divisor blocks and the critical block

Paper 6's sharp-cutoff spectral result, as used in the balanced divisor-block coverage of Paper 19, reaches every balanced divisor cutoff strictly below $q^{5/9}$ at the native frequency size $AB/q$ before gcd reduction. In the geometry of the present moment, the condition $BN/(AM)=q^{o(1)}$ gives $J\le (A'B'/q)q^{O(\chi)+o(1)}$ by (S.1), where $A'=A/d$, $B'=B/d$. The condition $M\asymp N$ by itself allows a larger $J$ when the divisor lengths differ. [Paper 6, Proposition on retained sub-blocks](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex), [Paper 19, §4 and Appendix A](PAPER19_N2Q_GOLDBACH_COVERAGE_AND_RESIDUAL_DRAFT.md).

The old spectral density budget identifies the limiting block for the proof of Theorem 2. At $\kappa=15/28$, its upper bound $11\kappa/8-3/4+3e/2$ is zero with $e=1/112$. Equality for the density exponent on an admissible unpadded block forces $x=6e=3/56$ and $y=r=\delta_d=0$ by (S.13). The strict increase of the density row in the frequency exponent $j$ and short-factor exponent $t_s$ (denoted $t$ in §5) forces $j=c_*+h$ and $t_s=b'/2=15/56$. This gives the scale exponents

$$
a=\frac{27}{56},\qquad b=\frac{15}{28},\qquad
r=0,\qquad h=b-a=\frac{3}{56},\qquad
c_*=\frac{1}{56},\qquad j=c_*+h=\frac{1}{14}.
$$

One can take $d=1$ and $M\asymp N$ at these exponents. Then $BN/(AM)\asymp q^{3/56}$, $J\asymp q^{1/14}$ and $AB/q\asymp q^{1/56}$. In particular the frequency exceeds the native size by $q^{3/56}$. For this same shape the two terms of the bound in [BPRZ, Proposition 3.1, (3.4)] have powers $47/1120$ and $5/448$ before height or cutoff losses. The endpoint comparison concerns the bounds used here. The exponent zero is a saturation of the old spectral density estimate.

### 6.3. Polynomially wide height windows

For a hybrid comparison, let $T=q^\upsilon$ with fixed $\upsilon>0$ and consider the usual moving twist, with the Dirichlet polynomial evaluated at $1/2+it$ and a fixed smooth weight supported at $t\asymp T$. Write $X=q^\kappa$. The natural conductor comparison is $X<(qT)^{1/2}$ by a fixed power, or $\kappa<(1+\upsilon)/2$. Indeed, the moving twist puts $u=am$, $v=bn$ into the height phase $(v/u)^{it}$. The approximate functional equation and repeated integration by parts restrict the calculation, up to arbitrarily small losses, to

$$
mn\ll q^{1+\varepsilon}T,\qquad u\asymp v\asymp U\ll X\sqrt{qT}\,q^\varepsilon,
\qquad |u-v|\ll Uq^\varepsilon/T.
$$

Under the half-length inequality, the $u\equiv v\pmod q$ congruence forces $u=v$ on the retained range. In the opposite congruence each of the $O(U/q)$ admissible positive values of $(u+v)/q$ allows $O(1+Uq^\varepsilon/T)$ values of $u$. With the divisor bound and the $U^{-1}$ moment normalization this contributes $O(q^{O(\varepsilon)}(q^{-1}+U/(qT)))$. The principal-character subtraction satisfies the same bound by counting all pairs in the strip and using its factor $O(q^{-1})$. These counts explain the elementary off-diagonal half-length scale in the wide moving-twist setting.

The same half-length inequality has an elementary off-diagonal interpretation for the frozen twist when $X=o(q)$. The height phase now localizes $m\asymp n\asymp H\ll\sqrt{qT}\,q^\varepsilon$ and $0<|n-m|\ll Hq^\varepsilon/T$ away from $n=m$. Write $n=m+v$. For a nonzero congruence displacement $k$, the equation is $(a-\sigma b)m=qk+\sigma bv$. For the positive sign, $k=0$ is the equality $am=bn$ and stays in the equality diagonal even when $m\ne n$. For fixed $b,v,k$ its right side is nonzero because $q\nmid b$ and $0<|v|<q$. The divisor bound therefore counts the choices of $m,a$. Exchange sides to sum over the smaller coefficient variable. There are $O(\max(A,B)H/q)$ nonzero displacements, giving the normalized bound $O(q^{O(\varepsilon)}\sqrt{AB}\,H/(qT))$. At $n=m$, the only congruence among units is $a=b$ in the positive sign. The principal subtraction is bounded by $O(q^{O(\varepsilon)}(X/q+X/\sqrt{qT}))$ by counting all pairs in the same height range. For a fixed $\upsilon>0$, these bounds save a power when $\kappa<\min\{1,(1+\upsilon)/2\}$.

Dickinson's super-half-length branch gives the strict range $1/2<\kappa/(1+\upsilon)<69/128$ for a smooth height weight at $t\asymp T$ with $T\gg q^\varepsilon$. One coefficient sequence has the form $\mu(n)f(n)$, with $f$ smooth and bounded and $f'(x)\ll_\varepsilon x^{-1+\varepsilon}$, and the other may have general coefficients of divisor-bound size. In powers of $q$ the two endpoints are $(1+\upsilon)/2<\kappa<(1+\upsilon)69/128$. The present results fix the polynomial at the central point, so their height phase is $(n/m)^{it}$, and their windows have bounded or vanishing width. [Dickinson, Theorems 1.2–1.3](https://arxiv.org/abs/2211.06264).

### 6.4. The single-piece nonvanishing proportion

With the single-piece main term and $P(x)=x$, the inequality $\kappa/(1+\kappa)>5/13$ is equivalent to $\kappa>5/8$. Evaluating the linear-profile proportion $\kappa/(1+\kappa)$ at Paper 11's length endpoint $27/53$ gives the numerical benchmark $27/80$. The fixed-center limiting lower bound $15/44$ exceeds that benchmark by $3/880$. Khan, Milićević and Ngo obtain $5/13$ with two unequally long, separately weighted pieces, one a direct character sum and one a Gauss-weighted dual sum. Their mixed second moment is part of the optimization. [Khan, Milićević and Ngo, §2 and §5](https://arxiv.org/html/1911.10268).

## Appendix A. Lean 4.36.0 finite certificate blueprint

The proposed module is `FareyGoldbach/TwistedMoment1528.lean` under Lean 4.36.0 with Mathlib. The declarations below specify the finite arithmetic to certify and the types of the analytic inputs.

### A.1. Central-point data

Use rational constants $k_{11}=27/53$, $k_1=15/29$, $k_{\mathrm{el}}=9/17$, $k_2=15/28$, $k_{\mathrm{bal}}=5/9$, and $\nu=7/64$, coerced to $\mathbb R$ when appropriate. Define $C:\mathbb R^2\to(\mathrm{Fin}\,6\to\mathbb R)$ by the ordered exponents in (3.18):
$$
 C(k,\rho)=\left(
 (29k-15)/12+\rho/4,\ (23k-12)/6-\rho,\ 3k-2,\
 11k/2-3,\ 4k-5/2,\ 3k/4-1/2\right).
$$
The theorem `centralEndpoint` asserts $C(k_1,0)=(0,-1/58,-13/29,-9/58,-25/58,-13/116)$. The theorem `centralStrictSlack` takes $0<k<k_1$ and produces $\rho,\Delta>0$ with $C_i(k,\rho)\le-\Delta$ for every $i:\mathrm{Fin}\,6$. The theorem `centralThreshold` proves $C_0(k,\rho)<0,\ \rho>0\implies k<k_1$. The dyadic geometry uses (3.2)–(3.4) in logarithmic coordinates. The forward orientation requires $AM\le BN$, with $A/B$ unrestricted.

The theorem `strictLengthChain` asserts
$$
 k_{11}<k_1<k_{\mathrm{el}}<k_2<k_{\mathrm{bal}},\qquad
 (k_1-k_{11},k_{\mathrm{el}}-k_1,k_2-k_{\mathrm{el}},k_{\mathrm{bal}}-k_2)
 =\left(12/1537,\ 6/493,\ 3/476,\ 5/252\right).
$$
The theorem `nonvanishingComparisons` proves $k_1/(1+k_1)=15/44$, $k_{11}/(1+k_{11})=27/80$, $15/44-27/80=3/880>0$, and $k/(1+k)>5/13\iff k>5/8$ for $k>0$.

Finite arithmetic helpers take positive natural-number indices. They include (3.7) for $n\le Y^2$, greatest-factor grouping, allocation of a gcd to either chosen factor, and $\mu(du)\mu(dv)=\mu(d)^2\mu(u)\mu(v)\mathbf1_{(uv,d)=1}$. Include $d\mid r_0$ given $d=(a,b)$, $am-\sigma bn=qr_0$ with integer $r_0,\sigma$, and $(d,q)=1$. Exact finite Fourier completion quantifies a finitely supported $F:\mathbb Z\to\mathbb C$, positive $b'$, and residue $l$, with coefficient $b'^{-1}\sum_n F(n)e(-ln/b')$, including $l=0$.

### A.2. Height exponents

Use a record `ResidualBox` with real fields $k,x,y,r,d_g,j,t_s$. Define
$$
\begin{gathered}
 e_k=(17k-9)/12,\quad a=k-x,\quad b=k-y,\quad
 a'=a-d_g,\quad b'=b-d_g,\quad h=x-y+r,\quad c_*=a'+b'-1,\\
 L=x/6+y+\min(x,y)/4+|r|/2-r/4,\qquad
 t_0=\min(b'/3,(1-2a'+b')/3),\qquad u_+=\max(u,0).
\end{gathered}
$$
The predicate `Admissible` is the conjunction of
$k_{\mathrm{el}}\le k\le k_2$, $x,y,d_g\ge0$, $h\ge0$, $L\le e_k$,
$0\le j\le c_*+h$, and $t_0\le t_s\le b'/2$. The conclusions of `residualGeometry` already hold without the last two bounds on $t_s$:
$$
 x\le6L,\quad y\le L,\quad |r|\le4L,\quad h\le6L,\quad
 b\ge1/2,\quad (1/2-b')_+\le d_g,\quad
 a'-b'/2\ge1/7,\quad t_0-j\ge1/21\ge5/112 .
$$
Use the affine lower bounds in (S.4) for the last assertion. The theorem `localThreshold` takes $0<k<4/7,\ a\ge1-k$ and gives $k/2<2a/3$. The theorem `heightFourthMomentIdentity` takes arbitrary real $a,b,k,r,\rho$, sets $x=k-a,\ y=k-b$ and $c=2a/3+\rho$, and proves (4.4). The theorem `heightElementaryAux` takes $a\ge1-k,\ a,b\le k,\rho\ge0$ and proves (4.5). The theorem `elementaryRange` takes $0<k<k_{\mathrm{el}}$ and supplies a positive common slack for (4.4) at a small positive $\rho$ over all $x,y\ge0,\ r\in\mathbb R$, for (4.5), and for the collision and recombination rows.

Define $m=-h/2-|r|/2$ and $\Lambda=h/4+m$. Certify the Type I exponents $j-a'+m$ and $j+t_0+a'/2-b'+h+m$, and the Type II elementary exponents $(j-t_s)/2+m$ and $j-t_s/2-b'/2+m$. For each spectral row, the exponent for the normalized finite sum $|\mathcal S|/(A'B')$ is its right side in (S.11) divided by four, plus $h/4$, at $t=t_s$. Define $F_{\mathrm{dens}},F_{\mathrm{diag}},F_{\mathrm{cont}}$ by adding $m$ to these exponents via (S.3). The factor $d^{-1}$ stays external. The theorem `spectralRowBounds` takes an admissible record and bounds the maxima of the Type I and Type II pairs and the three spectral $F$'s, respectively, by
$$
\begin{array}{c|l}
 \mathrm{I}&(7k-4)/6+4e_k\\
 \mathrm{II}&\max((5k/3-1)/2,(7k-4)/6)\\
 \mathrm{density}&(28k-15)/8\\
 \mathrm{common}&(7k-4)/8+\nu k/4+3e_k/2\\
 \mathrm{continuous}&(7k-4)/8+3e_k/2
\end{array}
$$
and bounds the last two by the tighter expressions with $3e_k/2$ dropped. Use monotonicity in $j,t_s$, the endpoint evaluation (S.12), and $h=x-y+r$. For the raw exponent reduction, quantify the nine nonnegative scale variables and their constraints in §5 before (S.11). With $\mathfrak B,m_2,D_1,B_1'$ and the two discrete additions or the continuous expression there, certify each of the bounds for $4F-4\Lambda$ in (S.11) by the specified monotone endpoints and piecewise affine inequalities.

Define $A(k)=((13k-7)/6,\ k-1,\ 11k/2-3,\ 4k-5/2,\ 3k/4-1/2)$. The theorem `heightEndpoint` certifies $e_{k_2}=1/112$, the ordered spectral envelope tuple $(-1/168,-1/24,0,-23/7168,-1/56)$, the two tighter exponents $(-119/7168,-1/32)$, and $A(k_2)=(-1/168,-13/28,-3/56,-5/14,-11/112)$. The theorem `heightStrictSlack` takes $k_{\mathrm{el}}\le k<k_2$ and produces a positive common slack for the five envelopes and all five auxiliary exponents. For `marginStability`, replace $L\le e_k$ by $L\le e_k+\lambda$ and $e_k$ by $e_k+\lambda$ in the bounds involving $4e_k,6e_k,3e_k/2$. In particular $t_0-j\ge1/21-4\lambda$ and the density envelope is $(28k-15)/8+3\lambda/2$. The resulting inequalities yield a positive common margin for sufficiently small $\lambda$ and all sufficiently small dyadic, derivative and truncation losses. For `criticalBlock`, assume an admissible unpadded block with $k=k_2$. The hypothesis $F_{\mathrm{dens}}=0$ is equivalent to
$$
 x=3/56,\quad y=r=d_g=0,\quad j=c_*+h=1/14,\quad t_s=b'/2=15/56,
 \qquad c_*=1/56,\quad h=3/56 .
$$
For the forward implication, the density row in (S.11) has slopes at least $3-2\nu$ in $j$ and $1$ in $t_s$. Thus equality forces both upper endpoints. In (S.13) the terms $13y/8$, $(|r|-r)/2$ and $9d_g/8$ reduce the exponent, and $x\le6e_{k_2}$. Equality forces $x=6e_{k_2}$ and $y=d_g=0$. Then $x/6=e_{k_2}$ exhausts the budget $L\le e_{k_2}$ and forces $r=0$. Substitution verifies the converse.

The theorem `gammaStripRe` quantifies $p:\mathbb N,\ p\le1,\ 0<\eta<1/8,\ \ell\ge2/\eta$, and $t,z,s:\mathbb C$ with $|\Im t|\le1/2-\eta,\ \|z\|\le1/\ell,\ \Re s=\eta$. For each sign it proves real part at least $\eta/4$ for the arguments $c_p+(z\pm it+s)/2,\ c_p+(-z\pm it+s)/2,\ c_p+(z\pm it)/2$, with $c_p=(1/2+p)/2$. Use $|\Re z|\le\|z\|$. Holomorphy and growth estimates belong to the analytic inputs.

### A.3. Analytic interfaces

Each interface is a structure in `Prop`. A $q^\varepsilon$-bound means that for every $\varepsilon>0$ there are $C,q_0$ such that for every odd prime $q\ge q_0$ and every admitted block the norm is bounded by $C$ times the stated length factor times $q^\varepsilon$. Constants may depend on the fixed support ratios, seminorm bounds, specified small margins and requested error exponents. Small powers shown separately enter the stated length factor. All integrals are over the real line, the indicated compact support, or the indicated Mellin contour.

| Proposition | Required analytic fields |
|---|---|
| `ProductAFESpec` | For each parity, primitive character and $\\vert z\\vert =\ell^{-1}$, the product on the real height line equals the sum of the two weights (2.1) with their corresponding character sums. In the strip of §4.1 the direct and combined reflected weights on $\Re s=\eta$ are holomorphic in $t$. For every fixed normalized derivative order the growth is a fixed polynomial in $1+\vert \Re t\vert +\vert \Im s\vert $ times the Gaussian and scale factors there. Include the far-right-line decay with factor $((1+\vert \Re t\vert )q/(MN))^{\Re s}$, and the real-axis bound for $L$. |
| `PoissonRemainderSpec` | Each signed remaining block satisfies (3.5) with the exact finite coefficients, including the zero integral and measure $\vert dm\vert /b'=\vert dn\vert /a'$. For both orientation signs $\epsilon_B$ of §3.1 and both AFE branches, quantify the exact difference (4.1) with the carried coefficients and cutoffs, before cutting any frequencies. Both terms have the common scalar $(N/M)^{i\epsilon_B t}$. Displace their difference to $\Im t=H_\eta\epsilon_B\operatorname{sgn}(r)$, with the real segment for $r=0$, as in (4.2). Include the vertical integrals in the contour identity and the factor $q^{-H_\eta\vert r\vert}$ in the displaced bound. Given any target saving, after displacement some finite derivative order gives (3.6) and negligible $g$-tails. |
| `EasyBlocksSpec` | For each admitted localized signed block in (3.2), include the divisor-count row and the two BPRZ estimates (3.3), with their stated continuum zero terms and finite-seminorm uniformity. |
| `BalancedCompletionSpec` | The integer interpolation has the exact product-step values and Fourier $L^1$ bound (3.8). For independent divisor-bounded coefficients the finite fourth moment satisfies (3.9). In finite completion with a sharp endpoint, the Fourier coefficients and Weil and Ramanujan terms satisfy §3.3. Include the bounds (3.11)–(3.12) obtained by inserting (3.6). |
| `RecombinationSpec` | For bounded hard-cutoff coefficients and real $\vert t\vert \le q^\xi$, the direct and reflected zeros, the equality diagonal and the principal-character subtraction recombine as in §3.4. With the exact hard-block first zeros and the easy-block continuum terms, the result is (1.1), with errors in the two reconstruction rows of (3.18) and the easy-region savings. Include fixed polynomial real-height dependence and holomorphy of the combined main term across $z=0$. |
| `FullSpectrumSpec` | For every coprime-mask exponential sum (S.2) under the scale hypotheses of §5, include the Type I and Type II elementary rows and the inverse Kuznetsov separation with (S.8), the oldform lifts and the sieve squares of (S.9) at all admitted levels. Quantify both signs and regular spectral cutoffs $U\ge1$; include the exceptional contribution with $\nu=7/64$. The full regular factor is $(1+Y)^{1+\varepsilon'}(1+\vert \log Y\vert )$ before the Type II square root. The exceptional factor is $1+Y^{-2\nu}$ up to the same logarithm. For each spectral term of the finite sum (S.2), the exponent for $\lvert\mathcal S\rvert/(A'B')$ is the corresponding right side of (S.11) divided by four, plus $h/4$, up to the padding and other stated small losses. The Type I and Type II elementary terms use their own exponents in §5.1. Multiply these finite-sum bounds separately by (S.3) for the moment block, with the small contour loss from (4.2). |
| `WindowTransferSpec` | The typed approximation and positive-envelope fields are given below. The hypotheses for the entire-window contour and tails are `EntireWindowFamily`, using a single strip constant $C_D$ for the family and both smallness limits. |
| `MainTermKernelSpec` | For the mixed or equal coefficient sequences, the real-axis kernel from (1.2) satisfies the pointwise bound of §5.3. Its absolute sum and its integral against the scaled positive envelope give the main-term bound $O(\ell^4)$. |
| `NonvanishingInputSpec` | For the linear profile and each parity the first moment is $1+o(1)$, and the finite arithmetic sums in (3.19) have the limits justified in (3.20). |

The compact real window and the entire complex window use the following Lean predicates and approximation interface. The two limits through the odd primes encode $\tau^{-1}=o(\ell)$ and $B/\tau=o(\ell)$. Strip order $D$ is fixed and chosen sufficiently large for the contour estimates. The low-pass family is existential inside the proposition.

```lean
import Mathlib

open scoped ContDiff Topology

namespace Paper20Windows
noncomputable section

def CompactWindow (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.Even w

def EntireWindow (W : ℂ → ℂ) : Prop :=
  Differentiable ℂ W ∧ (∀ u : ℝ, (W (u : ℂ)).im = 0) ∧ Function.Even W

def StripBound (W : ℂ → ℂ) (B C_D : ℝ) (D : ℕ) : Prop :=
  ∀ u v : ℝ, ‖W ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
    C_D * (1 + |v|)^D * Real.exp (B * |v|) / (1 + |u|)^D

def OddPrimeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {q : ℕ | Nat.Prime q ∧ 2 < q}

def EntireWindowFamily (W : ℕ → ℂ → ℂ) (τ B : ℕ → ℝ) (D : ℕ) : Prop :=
  (∀ q, 0 < τ q ∧ τ q ≤ 1 ∧ 0 ≤ B q ∧ EntireWindow (W q)) ∧
  (∃ C_D : ℝ, 0 < C_D ∧ ∀ q, StripBound (W q) (B q) C_D D) ∧
  Filter.Tendsto (fun q : ℕ => (τ q)⁻¹ / Real.log (q : ℝ)) OddPrimeAtTop (𝓝 0) ∧
  Filter.Tendsto (fun q : ℕ => (B q / τ q) / Real.log (q : ℝ)) OddPrimeAtTop (𝓝 0)

def sinc (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sin z / z

def envelope (K : ℕ) (z : ℂ) : ℂ :=
  sinc (z - (Real.pi : ℂ) / 4)^(2 * K) + sinc (z + (Real.pi : ℂ) / 4)^(2 * K)

def LowPassCutoff (ϑ : ℝ → ℝ) : Prop :=
  CompactWindow ϑ ∧ Function.support ϑ ⊆ Set.Icc (-2 : ℝ) 2 ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ϑ u = 1

def IsLowPass (ϑ w : ℝ → ℝ) (L : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, W z = (1 / (2 * (Real.pi : ℂ))) *
    (∫ ξ : ℝ, (∫ u : ℝ, (w u : ℂ) * Complex.exp (-(u : ℂ) * (ξ : ℂ) * Complex.I)) *
      (ϑ (ξ / L) : ℂ) * Complex.exp (z * (ξ : ℂ) * Complex.I))

structure WindowTransferSpec (ϑ : ℝ → ℝ) (D : ℕ) : Prop where
  cutoff : LowPassCutoff ϑ
  positiveEnvelope : ∀ K : ℕ, 0 < K →
    EntireWindow (envelope K) ∧ (∀ u : ℝ, 0 < (envelope K (u : ℂ)).re) ∧
    (∃ C_D : ℝ, 0 < C_D ∧ StripBound (envelope K) (2 * (K : ℝ)) C_D (2 * K))
  lowPass : ∀ (w : ℝ → ℝ), CompactWindow w → ∀ K : ℕ, 0 < K →
    ∃ W_L : ℝ → ℂ → ℂ,
      (∀ L : ℝ, 1 ≤ L → IsLowPass ϑ w L (W_L L) ∧ EntireWindow (W_L L)) ∧
      (∃ C_D : ℝ, 0 < C_D ∧ ∀ L : ℝ, 1 ≤ L → StripBound (W_L L) (2 * L) C_D D) ∧
      (∀ J : ℕ, ∃ C_J : ℝ, 0 < C_J ∧ ∀ L u : ℝ, 1 ≤ L →
        ‖(w u : ℂ) - W_L L (u : ℂ)‖ ≤ C_J / L^J * (envelope K (u : ℂ)).re)

end
end Paper20Windows
```

The declarations `centralMoment`, `entireHeightMoment` and `singlePieceNonvanishing` take their analytic propositions as explicit hypotheses and give (1.3), (1.5)(a) and Corollary 1.1, respectively. The declaration `envelopeMomentBound` is derived by applying `entireHeightMoment` to the positive envelope separately for each equal coefficient pair, using `MainTermKernelSpec` and nonnegativity at $z=0$. For each pair the integrated absolute full moment equals the integrated full moment, which is bounded by the integrated absolute main term plus the power-saving error. The mixed absolute moment follows from the inequality for $\lvert M_1\overline{M_2}\rvert$ in §5.3. This gives $O(\ell^4)$ under the envelope. The declaration `compactHeightMoment` applies `entireHeightMoment` to $W_{L_0}$ and uses `envelopeMomentBound`, `MainTermKernelSpec` and the approximation field of `WindowTransferSpec` to obtain the $O(L_0^{-J}\ell^4)$ replacement error and conclude (1.5)(b).

Use real powers $q^u=\exp(u\log q)$, and complex powers only on positive bases in the Mellin integrals. Exact evaluations can use `norm_num` and the affine inequalities `linarith` after splitting signs and extrema. The finite arithmetic theorems have no analytic inputs.

## References

- **[BC]** S. Bettin and V. Chandee, *Trilinear forms with Kloosterman fractions*, Adv. Math. **328** (2018), 1234–1262. [arXiv:1502.00769](https://arxiv.org/abs/1502.00769).
- **[BCR]** S. Bettin, V. Chandee and M. Radziwiłł, *The mean square of the product of the Riemann zeta-function with Dirichlet polynomials*, J. Reine Angew. Math. **729** (2017), 51–79. [arXiv:1411.7764](https://arxiv.org/abs/1411.7764).
- **[BPRZ]** H. M. Bui, K. Pratt, N. Robles and A. Zaharescu, *Breaking the $1/2$-barrier for the twisted second moment of Dirichlet $L$-functions*, Adv. Math. **370** (2020), 107175. [DOI](https://doi.org/10.1016/j.aim.2020.107175).
- **[Dickinson]** G. Dickinson, *Zeros of Dirichlet $L$-functions near the critical line*, Mathematika **70** (2024), no. 1, e12239. [DOI](https://doi.org/10.1112/mtk.12239).
- **[Dickinson thesis]** G. E. Dickinson, *Analytic Number Theory and the Mean Values of $L$-functions*, Ph.D. thesis, University of Manchester, 2023. [Appendix A, Lemma A.1](https://pure.manchester.ac.uk/ws/files/274923527/FULL_TEXT.PDF#page=151).
- **[KMN]** R. Khan, D. Milićević and H. T. Ngo, *Nonvanishing of Dirichlet $L$-functions, II*, Math. Z. **300** (2022), 1603–1613. [DOI](https://doi.org/10.1007/s00209-021-02821-8).
- **[Pascadi, exceptional sieve]** A. Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of $n^2+1$*, Forum Math. Pi **14** (2026), e8. [arXiv:2404.04239v3, Lemmas G and H](https://arxiv.org/abs/2404.04239v3).
- **[Pascadi, fractions]** A. Pascadi, *Sums of Kloosterman fractions and applications*, preprint, 25 November 2026. [arXiv:2611.34917v1](https://arxiv.org/abs/2611.34917v1).
- **[Paper 6]** K. Lin, *The spectral $4/9$ threshold for unconditional sharp-cutoff Goldbach correlations*. [Repository source](../paper/SpectralFourNinths_UnconditionalTruncatedGoldbach.tex).
- **[Paper 11]** K. Lin, *Twisted second moments of Dirichlet $L$-functions modulo a prime with a single-piece Möbius mollifier beyond $51/101$*. [Repository source](../paper/SinglePieceMoebiusTwistedMoment_Prime.tex).
- **[Paper 18]** *An unconditional one-sided Möbius moment at vanishing height*. [Repository draft](PAPER18_UNCONDITIONAL_ONE_SIDED_MOEBIUS_MOMENT_DRAFT.md).
- **[Paper 19]** *Goldbach at twice a prime: Exact detector inversion, divisor-block coverage, and a residual criterion*. [Repository draft](PAPER19_N2Q_GOLDBACH_COVERAGE_AND_RESIDUAL_DRAFT.md).
- **[BHM]** V. Blomer, G. Harcos and P. Michel, *Bounds for modular $L$-functions in the level aspect*, Ann. Sci. Éc. Norm. Supér. **40** (2007), 697–740. [DOI](https://doi.org/10.1016/j.ansens.2007.05.003)
- **[BM]** V. Blomer and D. Milićević, *The second moment of twisted modular $L$-functions*, Geom. Funct. Anal. **25** (2015), 453–516. [DOI](https://doi.org/10.1007/s00039-015-0318-7)
- **[DI]** J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, Invent. Math. **70** (1982), 219–288. [DOI](https://doi.org/10.1007/BF01390728)
- **[Estermann]** T. Estermann, *On Kloosterman's sum*, Mathematika **8** (1961), 83–86. [DOI](https://doi.org/10.1112/S0025579300002187)
- **[Kim–Sarnak]** H. H. Kim and P. Sarnak, Appendix 2 to H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of $\mathrm{GL}_2$*, J. Amer. Math. Soc. **16** (2003), 139–183. [DOI](https://doi.org/10.1090/S0894-0347-02-00410-1)
- **[KY]** E. M. Kıral and M. P. Young, *The fifth moment of modular $L$-functions*, J. Eur. Math. Soc. **23** (2021), 237–314. [DOI](https://doi.org/10.4171/JEMS/1011)
- **[Lee–Leong]** E. S. Lee and N. Leong, *New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*, preprint. [arXiv:2208.06141v5](https://arxiv.org/abs/2208.06141v5)
- **[DLMF]** NIST Digital Library of Mathematical Functions, Chapter 10, *Bessel Functions*. [Chapter 10](https://dlmf.nist.gov/10)
