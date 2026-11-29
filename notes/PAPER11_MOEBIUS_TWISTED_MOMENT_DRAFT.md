# Twisted Second Moments of Dirichlet \(L\)-Functions Modulo a Prime with a Single-Piece Möbius Mollifier Beyond \(51/101\)

*Proof draft. The endpoint \(27/53\) is the supremum certified by the estimates of this paper.*

## 1. Statements

At each odd prime \(q\), let \(\mathcal X_p(q)\) consist of primitive characters with \(\chi(-1)=(-1)^p\), where \(p=0,1\). Its size is \((q-3)/2\) for \(p=0\) and \((q-1)/2\) for \(p=1\). The even average is defined for \(q\ge5\). Fix \(C_0,C_1>0\) and allow independently chosen shifts
$$
|\Re\alpha|,|\Re\beta|\le C_0/\log q,\qquad
|\Im\alpha|,|\Im\beta|\le C_1\log q .
\tag{1}
$$
The heights can have opposite signs, including \(\beta=-\alpha\). Each average is taken at a single prime and at the specified heights.

For coefficients \(w_n\) supported on \(1\le n<q\), write
$$
\begin{aligned}
M_w(\chi)&=\sum_n w_n\chi(n)n^{-1/2},\\
I_p(w;\alpha,\beta)&=\frac1{|\mathcal X_p(q)|}\sum_{\chi\in\mathcal X_p(q)}
 L(1/2+\alpha,\chi)L(1/2+\beta,\bar\chi)|M_w(\chi)|^2,\\
D_w(u,v)&=\sum_{d\ge1}\ \sum_{(a,b)=1}
 \frac{w_{da}\overline{w_{db}}}{d\,a^{1+v}b^{1+u}},\\
X_p(\alpha,\beta)&=(q/\pi)^{-\alpha-\beta}
 \frac{\Gamma((1/2+p-\alpha)/2)}{\Gamma((1/2+p+\alpha)/2)}
 \frac{\Gamma((1/2+p-\beta)/2)}{\Gamma((1/2+p+\beta)/2)},\\
\mathcal D_p(w;\alpha,\beta)&=
 \zeta(1+\alpha+\beta)D_w(\alpha,\beta)
 +X_p(\alpha,\beta)\zeta(1-\alpha-\beta)D_w(-\beta,-\alpha).
\end{aligned}
\tag{2}
$$
On \(\alpha+\beta=0\), the last line denotes the holomorphic continuation of the sum. Indeed, on that plane \(X_p=1\) and \(D_w(\alpha,\beta)=D_w(-\beta,-\alpha)\). The opposite residues cancel.

**Theorem 1 (smooth cutoff).** Let \(0<\kappa<27/53\) and fix \(W\in C_c^\infty((0,\infty))\). The conclusion also holds for a fixed smooth profile on \([0,\infty)\) supported in \([0,C]\), allowing \(W=1\) near zero. Set \(X=q^\kappa\) and \(w_n=\mu(n)W(n/X)\). Take \(q\) sufficiently large in terms of \(\kappa,C,C_0\) so that \(CX<q\) and the real parts of all the gamma arguments in (2) stay positive throughout the shift rectangle and its small enlargement used below. Then
$$
I_p(w;\alpha,\beta)=\mathcal D_p(w;\alpha,\beta)
 +O_{\kappa,W,C_0,C_1,\varepsilon}(q^{-\Delta(\kappa)+\varepsilon}).
\tag{3}
$$
One choice of \(\Delta\) is obtained by setting \(k=\max(\kappa,1/2)\) and
$$
\begin{aligned}
c&=2k/3+\min\{k/12,\,27/53-k\},\\
e_1(k,c)&=-3+23k/4,\qquad e_2(k,c)=-9/4+(17k+c)/4,\\
e_3(k,c)&=-2+9k/2-c,\qquad e_0(k)=3k-2,\\
\Delta(\kappa)&=\tfrac1{100}\min\{1/10,-e_1(k,c),-e_2(k,c),-e_3(k,c),-e_0(k)\}.
\end{aligned}
\tag{4}
$$
Weighting the two identities by their family sizes gives the identity for all primitive characters, with the corresponding weighted gamma factors.

**Corollary 1.1 (rational benchmark).** At \(\kappa=127/250\) one may instead take \(c=7/20\). The hard-block exponents before the small block-boundary losses are
$$
e_1=-79/1000=-0.079,\qquad
e_2=-7/2000=-0.0035,\qquad
e_3=-16/250=-0.064,\qquad e_0=-119/250=-0.476 .
\tag{5}
$$
These choices allow \(\Delta=7/200000\). The upper endpoint of the feasible range is \(27/53\), an increase of \(24/5353\) over \(51/101\).

**Theorem 2 (sharp cutoff under Dirichlet GRH).** Under the generalized Riemann hypothesis for Dirichlet \(L\)-functions, (3) holds with \(w_n=\mu(n)\mathbf1_{n\le X}\) and a positive saving \(\Delta_{\rm sharp}(\kappa)\). The shifts and parity averages are those of Theorem 1. Section 6 gives a permissible saving using relative smoothing width \(q^{-\tau}\).

## 2. Arithmetic identity and factor blocks

Write \(\boldsymbol 1(n)=1\) for \(n\ge1\), \(\delta_1(n)=\mathbf1_{n=1}\), and \(*\) for Dirichlet convolution. Put \(\mu_Y(n)=\mu(n)\mathbf1_{n\le Y}\) and \(F=\boldsymbol 1*\mu_Y-\delta_1\). If \(n\le Y\), every divisor of \(n\) is at most \(Y\), so \(F(n)=0\) by \(\boldsymbol 1*\mu=\delta_1\). In \(F*F\) at \(n\le Y^2\), at least one factor of each divisor pair is at most \(Y\). The same applies to the two arguments of \(F\) in \(F*F*\mu\), since the third argument is at least one. Expanding gives
$$
F*F*\mu=\boldsymbol 1*\mu_Y*\mu_Y-2\mu_Y+\mu,\qquad
\mu(n)=2\mu_Y(n)-(\mu_Y*\mu_Y*\boldsymbol 1)(n)\quad(n\le Y^2).
\tag{6}
$$
This is the Möbius version of Vaughan's identity with equal cutoffs, specialized to the range where its double-tail term vanishes. See [Dickinson, §2.6.1][DickinsonVaughan]. Take \(Y=X^{1/2}\) for upper support \(1\), and \(Y=(\max(C,1)X)^{1/2}\) for general \(C\).

For three positive reals \(x,y,z\) of product \(P\), order them so that \(z\) is greatest. Then \(z^3\ge P\), hence \(xy=P/z\le P^{2/3}\). The partition into \(z\) and \(xy\) bounds both parts by \(\max(z,P^{2/3})\), with the \(2/3\) exponent attained for three equal factors.

Use geometric partitions of unity in the three variables on each side. For fixed \(1<\lambda<2^{1/6}\), normalize translates of a nonnegative smooth bump in the logarithm, supported on an interval of length \(2\log\lambda\) and positive on a subinterval longer than \(\log\lambda\). Each factor is in a box \([P_i,\lambda^2 P_i]\), so the triple product lies in \([P,2P]\), \(P=P_1P_2P_3\). There are \(O((\log q)^6)\) pairs of triples. Take the greatest scale as the singleton in a balanced grouping. This makes the grouping fixed throughout the box. Each grouped sequence is divisor-bounded.

Call a box long if a scale exceeds \(q^c\). Since \(c>2k/3\), only the \(\boldsymbol 1\) variable can have a long scale. Its weight is smooth, and the combined scale of the other variables is \(O(q^{k-c})\). Classify a box straddling the threshold by its scale, thereby retaining smooth weights. There are three cases on the hard blocks of Section 4.

- **A.** Neither side is long. Both sides are convolutions with two scales \(O(q^c)\), since the paired scale is \(O(q^{2k/3})\).
- **B.** Exactly one side is long. The other side is a convolution with two scales \(O(q^c)\).
- **C.** Both sides are long. On each side use the long smooth variable first and the product of the other variables second.

Let \(\omega_A(a/A)\) and \(\omega_B(b/B)\) denote the outer coefficient windows. In the normalized sum (7) the two coefficient weights are \(w_a\omega_A(a/A)(a/A)^{-1/2}\) and \(\overline{w_b}\omega_B(b/B)(b/B)^{-1/2}\). For a triple of product scale \(P\) on the \(A\)-side, put \(u=\log(a/P)\) and Fourier-expand the entire function of that product
$$
\psi(u)\,W(Pe^u/X)\,\omega_A(Pe^u/A)\,(Pe^u/A)^{-1/2},
\tag{6a}
$$
where \(\psi\) is a fixed smooth cutoff equal to one throughout the product box. On the \(B\)-side use the conjugate profile and the corresponding \(B\)-window and normalized square root. Both transforms have rapid decay with constants uniform in the scales: \(P\ll X\) and \(P\asymp A\) for intersecting boxes, and the log support is fixed. Each Fourier mode is a scalar times \(a^{it}\) and hence splits exactly across the chosen factors. The outer square root and both windows are thus included before invoking the two-factor coefficient estimates. In any Poisson argument differentiating a long factor, the modes can be truncated at \(|t|\le q^{\eta/4}\), for any fixed \(\eta>0\), with error \(O(q^{-J})\) for each fixed \(J\), by the rapid decay and polynomial bounds for the finite sums and zero terms. A fixed \(j\)-th derivative of the resulting normalized smooth factor costs \(O_j(q^{j\eta/4})\). The main-term functionals are bilinear in the coefficients, so summing all factorizations recovers the unsplit block main terms by (6).

## 3. Poisson and an elementary fourth-moment bound

For \(e(x)=e^{2\pi ix}\), divisor-bounded coefficients \(u_a,v_b\) on \([A,2A],[B,2B]\) with \(q\nmid ab\), and smooth normalized weights \(W_1,W_2\), put
$$
S_\sigma=\frac1{\sqrt{ABMN}}
 \sum_{\substack{a,b,m,n\ge1\\am-\sigma bn=qr,\ r\in\mathbb Z\setminus\{0\}}}
 u_av_b W_1(m/M)W_2(n/N),\qquad \sigma=\pm1.
\tag{7}
$$
Suppose \(u_a=\sum_{a_1a_2=a}f(a_1)h(a_2)\), where the divisor-bounded factors have scales \(A_1,A_2\) with \(A_1A_2=A\). The reverse estimate below is used on the hard geometry (16), with \(AM\ge BN\), \(A\le B\), and \(A_1+A_2\ll q^c\). All comparisons of supports allow fixed multiplicative constants. Removing the zero frequency gives
$$
E_{\rm rev}\ll_\varepsilon q^{-1+\varepsilon}A^{7/4}\frac MN+
 q^{-3/4+\varepsilon} A B^{1/4}(M/N)^{3/4}(A_1+A_2)^{1/4}.
\tag{8}
$$

Put \(d=(a,b)\), \(a'=a/d,\ b'=b/d\). As \((q,d)=1\), the equation implies \(d\mid r\). Write \(r=dr'\), so \(n\equiv-\sigma qr'\overline{b'}\pmod{a'}\). The supports give \(|r'|\ll AM/(dq)\). Poisson over \(n\bmod a'\) with \(n=a'x\) gives terms
$$
e(-\sigma qr'g\overline{b'}/a')
 \int_{\mathbb R}
   W_1\!\left(\frac{qr'/a'+\sigma b'x}{M}\right)
   W_2\!\left(\frac{a'x}{N}\right)e(-gx)\,dx,\qquad g\in\mathbb Z .
\tag{9}
$$
With \(X_d=dN/A\), the weight is supported at \(x\asymp X_d\). Since \(b'X_d/M\ll BN/(AM)\ll1\) and \(a'X_d/N\asymp1\), its \(j\)-th \(x\)-derivative is \(O_{j,\varepsilon}(q^\varepsilon X_d^{-j})\) when the normalized weights have \(q^{o(1)}\) fixed-order derivatives. The integral in (9) is \(O_{j,\varepsilon}(q^\varepsilon X_d(1+|g|X_d)^{-j})\). For any fixed \(\eta>0\) one may drop \(|g|>q^\eta A/(dN)\) with total error \(O(q^{-J})\) for arbitrary fixed \(J\), by taking \(j\) large and using polynomial lengths. A bound below one leaves no nonzero integer frequency. This truncation precedes reciprocity and Mellin inversion. Applying the derivative estimate to weights after the new Mellin modes were inserted would introduce uncontrolled Mellin frequencies.

By additive reciprocity, \(\overline{b'}/a'+\overline{a'}/b'\equiv1/(a'b')\pmod1\). The additional phase satisfies
$$
T=\frac{q|r'g|}{a'b'}\ll
 \frac{q\, (AM/(dq))\,(q^\eta A/(dN))}{AB/d^2}
 =q^\eta\frac{AM}{BN}.
\tag{10}
$$
The two factors \(d^{-1}\) cancel exactly against the \(d^{-2}\) in the denominator. Fix signs and dyadic scales \(R_0,G_0\) for \(r',g\), set \(K_0=R_0G_0,\ T_0=qK_0d^2/(AB)\), and put
$$
u=\log(|r'|/R_0)+\log(|g|/G_0)-\log(a/A)-\log(b/B).
\tag{11}
$$
Then the additional phase is \(e(\pm T_0e^u)\) on a fixed compact interval. If \(\psi=1\) there and is smooth of fixed compact support, the Fourier transform of \(\psi(u)e(\pm T_0e^u)\) has \(L^1\)-norm \(O((1+T_0)^{1/2})\). For \(|t|\le C(1+T_0)\) use Plancherel and Cauchy–Schwarz, since the original \(L^2\)-norm is \(\|\psi\|_2\). Elsewhere the derivative of \(\pm T_0e^u-tu\) has magnitude \(\gg|t|\) and all higher derivatives are \(O(|t|)\) on the support. Repeated integration by parts gives \(O_j(|t|^{-j})\), whose integral is \(O(1)\) for \(j\ge2\). Fourier inversion in (11) produces individual unit-modulus factors in \(r',g,a,b\), with coefficients independent of the summation variables.

For fixed \(x\), first localize the original two weights in (9) to fixed boxes in \(\log(a/A),\log(b/B),\log(|r'|/R_0)\). Their mixed derivatives are \(O_{j,\varepsilon}(q^\varepsilon)\), since each of \(qr'/(a'M)\), \(b'x/M\) and \(a'x/N\) is bounded there. Multivariate Fourier inversion has \(L^1\)-cost \(O(q^\varepsilon)\) by repeated integration by parts. It is applied to the original weights, independently of (11). Integrate over \(x\) only after using the resulting bounds for each fixed \(x\).

For fixed \(d\), set \(d_1=(a_1,d)\), \(d_2=d/d_1\). At a prime where \(a_1,a_2,d\) have valuations \(s,t,u\), respectively, \(u\le s+t\), and \(v(d_2)=u-\min(s,u)\le t\). If \(v(d_2)>0\), then \(v(a_1/d_1)=0\). Thus \(d_2\mid a_2\) and \((a_1/d_1,d_2)=1\). Conversely, when \(a_i=d_i s_i\), the last coprimality condition implies \((a_1,d)=d_1\). It is a restriction on a single coefficient sequence. The reduced requirement is \((s_1s_2,b')=1\).

Group \(r',g\) by \(l=r'g\); their separated phases, including \(e(-gx)\), give coefficients bounded by the divisor function of \(|l|\). Interchange the two reduced factor slots if necessary so that \(S\le T'\). Write the denominator as \(u=b'\), and use \(\bar s,\bar t\) for the inverses modulo \(u\). The scales are
$$
u\asymp U=B/d,\quad K\ll q^\eta A^2(M/N)/(d^2q),\quad
\{S,T'\}=\{A_1/d_1,A_2/d_2\},\quad ST'\asymp A/d .
\tag{12}
$$
On any nonempty box, bounded scales below one can be increased to one at constant cost. We use the following elementary estimate, also the \(f=h=1\) case of [George E. Dickinson's thesis, Lemma A.1][DickinsonThesis]. The proof is included.

Let \(\Omega\) be the weighted sum over \(u,l,s,t\) at scales \(U,K,S,T'\), with \(0<|l|\ll K\), \((q,u)=(st,u)=1\) and phase \(e(ql\bar s\bar t/u)\). Coefficients are divisor-bounded in each slot. Changing the sign of the multiplier gives the same estimate. After absorbing the coefficient bounds from the \(u,l,s\) slots in \(q^\varepsilon\), let \(N_u(v)\) count pairs with \(ql\bar s\equiv v\bmod u\), \((s,u)=1\), and let \(\Sigma_u(v)=\sum_{t\asymp T',\ (t,u)=1}\gamma_t e(v\bar t/u)\), including the original \(t\)-weight. Apply Hölder with exponents \(2,4,4\) to \(N_u(v)^{1/2},N_u(v)^{1/2},|\Sigma_u(v)|\). With each sum over \(u\) and \(v\bmod u\),
$$
|\Omega|^4\ll_\varepsilon q^\varepsilon
 \Big(\sum N_u(v)\Big)^2\Big(\sum N_u(v)^2\Big)
 \Big(\sum|\Sigma_u(v)|^4\Big).
\tag{12a}
$$
The first sum is \(O(UKS)\). In the second, the collision implies \(u\mid l_1s_2-l_2s_1\), since \((q,u)=1\). When the determinant is nonzero, every quadruple admits at most \(q^\varepsilon\) moduli by the divisor bound. When it is zero, group by the common nonzero integer \(l_1s_2=l_2s_1\). There are \(O(KS)\) possible signed values and \(O(q^\varepsilon)\) factorizations of each. Allowing \(O(U)\) moduli gives
$$
\sum N_u(v)^2\ll_\varepsilon q^\varepsilon(UKS+K^2 S^2).
\tag{12b}
$$
For the fourth moment, expand and sum over \(v\) by additive orthogonality. Each admissible tuple receives a factor \(u\) and satisfies \(u\mid L\), where
\(L=(t_1+t_2)t_3t_4-(t_3+t_4)t_1t_2\), after clearing the invertible denominators. If \(L\ne0\), the divisor bound gives \(O(q^\varepsilon)\) moduli per tuple. If \(L=0\), fix \(t_1,t_2\), write \(1/t_1+1/t_2=a_0/b_0>0\) in lowest terms and use
$$
 (a_0t_3-b_0)(a_0t_4-b_0)=b_0^2.
\tag{12c}
$$
This leaves \(O(q^\varepsilon)\) pairs \(t_3,t_4\) for each of the \(O((T')^2)\) first pairs. Since the sum of \(u\) over its range is \(O(U^2)\), and all integers to which the divisor bound is applied have polynomial size in \(q\), this proves
$$
\sum|\Sigma_u(v)|^4\ll_\varepsilon q^\varepsilon
  \bigl(U(T')^4+U^2(T')^2\bigr).
\tag{12d}
$$
All counts allow truncation of the intervals and treat positive and negative \(l\).

By (16), in the reverse orientation
\[
KS/U\ll q^{O(\eta)}\frac{A^{5/2}(M/N)}{qB\,d^{3/2}}
       \ll q^{15k/2-4+16\delta+O(\eta)} .
\]
The forward orientation \(AM\le BN\) uses \(K\ll q^\eta B^2(N/M)/(d^2q)\) and yields
\[
KS/U\ll q^{O(\eta)}\frac{B\sqrt A\,(N/M)}{q\,d^{3/2}}
       \ll q^{11k/2-3+14\delta+O(\eta)} .
\]
Here \(S\ll\sqrt{A/d}\). Both exponents are strictly negative for the range of \(k,\delta\) in Section 4 and small \(\eta\). Thus (12a)–(12d) give
$$
|\Omega|\ll_\varepsilon q^\varepsilon U K S T'
 \left[(KS)^{-1/4}
 +\left(\frac{U}{KS(T')^2}\right)^{1/4}\right]
 =q^\varepsilon U(KST')^{3/4}\bigl((T')^{1/4}+(U/T')^{1/4}\bigr)
 .
\tag{13}
$$
Since \(U/T'\asymp (B/A)S\), on \(A\le B\) the last bracket is \(O((B/A)^{1/4}(A_1+A_2)^{1/4})\). The use of \(A\le B\) is essential for absorbing the first term of the bracket. Section 4 covers the remaining mixed blocks by a second Poisson summation.

For the reverse orientation, multiplying \(U(KST')^{3/4}\) by \(X_d/\sqrt D\) yields \(q^{-3/4+O(\eta)}d^{-9/4}A^{3/4}B^{1/2}(M/N)^{1/4}\). The reciprocity separation costs \(q^{O(\eta)}(AM/(BN))^{1/2}\). Multiplication by the bracket bound above leaves \(A B^{1/4}(M/N)^{3/4}(A_1+A_2)^{1/4}\) as the length factor in (8). The \(d\)-sum converges with its divisor weight. The first term of (8) is retained as an allowance from the original two-row budget. The new bound on this range already follows from its second term.

In the forward orientation \(AM\le BN\) one Poisson-sums \(m\bmod b'\) directly. With \(m=b'x\), the weight in the integral is
$$
W_1(b'x/M)\,W_2\!\left(\sigma(a'x-qr'/b')/N\right).
\tag{13a}
$$
The sign convention gives the phase \(e(qr'g\overline{a'}/b')\) and the integral factor \(e(-gx)\). The \(x\)-length is \(dM/B\) and the \(r'\)-length is \(O(BN/(dq))\). The derivative bound in \(x\) follows from \(a'(dM/B)/N\ll AM/(BN)\), so the retained \(g\)-range is \(O(q^\eta B/(dM))\). At fixed \(x\), log derivatives of (13a) in \(a,b,|r'|\) are bounded on their boxes because both \(a'x/N\) and \(qr'/(b'N)\) are bounded. As in (9), Fourier inversion separates these weights at \(O(q^\varepsilon)\) cost and the \(r'g\)-weights are divisor-bounded. The product cutoff gives the forward \(K\) just used. No reciprocity is needed. The product of \(U(KST')^{3/4}\) and \(dM/(B\sqrt D)\) is \(O(q^{-3/4+O(\eta)}d^{-9/4}A^{1/4}B(N/M)^{1/4})\). The factor \((B/A)^{1/4}(A_1+A_2)^{1/4}\) gives the \(B^{5/4}\) row in (17). These arguments use the geometric lower bound \(D\gg q^{2-2\delta}\) through (16).

The zero term of (9) has measure \(dn/a'\). Along \(a'm-\sigma b'n=qr'\),
$$
|dm|/b'=|dn|/a'.
\tag{14}
$$
The unsigned differential accounts for reversal of orientation when \(\sigma=-1\). With \(m=b'y\) and \(n=\sigma(a'b'y-qr')/b'\), the zero term is precisely BPRZ (3.3) for the given sign. Therefore the change of side preserves the signed zero-frequency functional.

## 4. Dyadic geometry and the error bounds

Use the product approximate functional equation as in [BPRZ, Lemma 2.2][BPRZ], with gamma parity \(p\). Write
$$
\begin{aligned}
V_+(y)&=\frac1{2\pi i}\int_{(\eta)}G(s)
 \frac{\Gamma((1/2+p+\alpha+s)/2)}{\Gamma((1/2+p+\alpha)/2)}
 \frac{\Gamma((1/2+p+\beta+s)/2)}{\Gamma((1/2+p+\beta)/2)}
 y^{-s}\frac{ds}{s},\\
G(s)&=e^{s^2}\bigl(1-4s^2/(\alpha+\beta)^2\bigr).
\end{aligned}
\tag{15}
$$
First assume \(|\alpha+\beta|\ge1/\log q\). The other branch has the factor \(X_p(\alpha,\beta)\) and shifts \((-\beta,-\alpha)\), with the same \(G\); its coefficient on \(m\) represents \(\chi(m)\). For fixed real part of \(s\), Stirling's formula bounds the exponential factor of the gamma ratios by \(\exp(\pi|\Im s|/2)\), by the triangle inequality for each height. The factor \(e^{s^2}\) dominates this and the remaining powers are polynomial in \(1+|\Im s|+\log q\). Truncating \(|\Im s|\) at a constant times \(\log q\) gives arbitrary power decay. Moving the line to a fixed positive real part gives arbitrary decay for \(y\gg q^\eta\), with fixed powers of \(\log q\); hence \(MN\ll q^{1+\eta}\) suffices after dyadic decomposition. On \(\Re s=\eta\), the powers \(m^{-\alpha-s},n^{-\beta-s}\) in the dyadic weights cost a fixed power of \(\log q\) for every fixed normalized derivative, after the factors \(M^{-\alpha-s},N^{-\beta-s}\) are removed. The \(s\)-integration and contour choices with real parts arbitrarily close to zero cost \(q^\varepsilon\). This treats independent logarithmic heights without a restriction on their signs.

Partition the total coefficient variables into the windows of (6a) and set \(D=ABMN,\ H=AM+BN\). In (7), the moment-variable weights on the \(s\)-line are \(\omega(m/M)(m/M)^{-1/2-\alpha-s}\) and \(\omega(n/N)(n/N)^{-1/2-\beta-s}\); the remaining factors are \(M^{-\alpha-s}N^{-\beta-s}\). Including the half powers here and in (6a) makes the normalization \(D^{-1/2}\) exact. The scale of each box differs from any point in it by a fixed factor at most two. Choose a fixed \(C_*\ge1\) such that on the retained boxes \(A,B\le C_* q^k\) and \(MN\le C_* q^{1+\eta}\). Let \(0<\eta\ll\delta\le 1/1000\). Use the following disjoint regions in the stated order, with thresholds of constant one:
$$
\begin{array}{ll}
\mathcal A_1:&D\le q^{2-2\delta};\\
\mathcal A_{2,<}:&\text{outside }\mathcal A_1,\quad
 BM\le q^{1-6\delta+\eta},\quad A\le q^{-2\delta}N,\quad M\le q^{-2\delta}B;\\
\mathcal A_{2,>}:&\text{outside the preceding two regions},\quad
 AN\le q^{1-6\delta+\eta},\quad B\le q^{-2\delta}M,\quad N\le q^{-2\delta}A;\\
\mathcal A_3:&\text{all other retained boxes}.
\end{array}
\tag{15a}
$$
On \(\mathcal A_1\), the divisor estimate [BPRZ, (3.1)][BPRZ] gives \(O(q^{-1+\varepsilon}\sqrt D)=O(q^{-\delta+\varepsilon})\). The arguments apply also if a scale is below one by a fixed factor, since the supports then contain boundedly many positive integers and the normalized weight estimates are unchanged. On \(\mathcal A_{2,<}\), \(AM/BN=(A/N)(M/B)\le q^{-4\delta}\). For large \(q\), the support therefore excludes \(am=bn\). Apply [BPRZ, Proposition 3.2][BPRZ] to each sign, with error \(O_\varepsilon((q/(BM))^{-1/6+\varepsilon}+q^\varepsilon(\sqrt{A/N}+\sqrt{M/B}))=O(q^{-\delta+O(\eta)+\varepsilon})\). The two signs have the same zero term because the phase at zero is one. On \(\mathcal A_{2,>}\), \(BN/AM\le q^{-4\delta}\), so the exchanged argument also excludes \(am=bn\) and yields the same saving.

Outside \(\mathcal A_1\), the product bound gives \(B\ge C_*^{-2}q^{1-k-2\delta-\eta}\) and likewise for \(A\). If \(N\ge C_*^2 q^{k+6\delta}\), then \(BM\le C_*^2 q^{k+1+\eta}/N\le q^{1-6\delta+\eta}\), \(A/N\le q^{-2\delta}\), and \(M/B\le C_* q^{-4\delta+2\eta}\le q^{-2\delta}\) for sufficiently large \(q\). Such a block lies in \(\mathcal A_{2,<}\). A large \(M\) satisfies the exchanged inequalities and is covered by one of the two easy regions. Consequently in \(\mathcal A_3\),
$$
\begin{aligned}
D&\gg q^{2-2\delta},\qquad M,N\ll q^{k+6\delta+O(\eta)},\\
M,N&\gg q^{2-3k-8\delta-O(\eta)},\qquad A,B\gg q^{1-k-2\delta-O(\eta)},\\
\max(M/N,N/M)&\ll q^{4k-2+14\delta+O(\eta)} .
\end{aligned}
\tag{16}
$$
Use \(M/N=M^2AB/D\) for the last line and exchange \(M,N\) for the other ratio. Since \(1-3k/2-2\delta>0\), both coefficient scales exceed \(Y\) for large \(q\). Thus \(2\mu_Y\) vanishes on both sides. Apply Section 2 and use the exact product scales on each triple pair. These scales differ from the original ones by fixed factors, so (16) still holds with fixed constants. Multiplying by the bounded ratio of square-root normalizations recovers (7), with the same linear zero term.

In A, take the smaller coefficient scale as the balanced \(A\)-side. In B, if the balanced scale is at most the long scale, place the balanced side at \(A\). In both instances \(A\le B\), so Section 3 applies. In the forward orientation it gives
$$
\begin{aligned}
E_{\rm fwd}
&\ll_\varepsilon q^{-1+\varepsilon}A^{1/4}B^{3/2}(N/M)^{1/2}
 +q^{-3/4+\varepsilon}B^{5/4}(N/M)^{1/4}(A_1+A_2)^{1/4}\\
&\ll q^{-2+15k/4+7\delta+O(\eta)+\varepsilon}
 +q^{-5/4+(9k+c)/4+7\delta/2+O(\eta)+\varepsilon}.
\end{aligned}
\tag{17}
$$
The first term is an allowance as in (8). In the reverse orientation, (8) and (16) yield
$$
E_{\rm rev}\ll
 q^{-3+23k/4+14\delta+O(\eta)+\varepsilon}
 +q^{-9/4+(17k+c)/4+21\delta/2+O(\eta)+\varepsilon}.
\tag{18}
$$
Here \(AB^{1/4}\le O(q^{5k/4})\), and in (17) \(B^{5/4}\le O(q^{5k/4})\). The forward constant exponents are at most the reverse ones because \(k\ge1/2\). Each fourth-moment application has therefore retained the factor \((B/A)^{1/4}\) up to the insertion of \(A,B\ll q^k\). Case C and the mixed blocks with the larger balanced scale are handled next.

### The long smooth factor

In C both sides have a long smooth factor. Orient so \(AM\le BN\). In the remaining mixed blocks of B put the long side at \(A\) and use this same proof if \(AM\le BN\). A single long factor on the \(A\)-side suffices for the argument. Write its two slots as \(A_1>q^c\) and \(A_2\ll q^{k-c}\), with \(A_1\) smooth. For a fixed \(d\), allocate the gcd to the rough factor first: \(d_2=(a_2,d),\ d_1=d/d_2,\ a_i=d_i a_i'\). By the valuation argument of Section 3, \(d_1\mid a_1\) and the extra condition is \((a_2',d_1)=1\). Therefore the smooth slot \(a_1'\) only has the restriction \((a_1',b')=1\) from \((a',b')=1\). The divisor-bounded rough slot can absorb all its own restrictions.

Use the first Poisson summation of (13a) and keep \(r',g\ne0\) at cutoffs \(R\ll BN/(dq)\), \(G\ll q^\eta B/(dM)\). For fixed \(x\asymp dM/B\), let \(Y_d=d_2 A_1/B\). The second Poisson is in \(a_1'\bmod b'\), with \(a_1'=b'y\). The smooth factor and (13a) give a function of \(y\) supported on length \(O(Y_d)\). Derivatives in \(y/Y_d\) of the argument \(a_1'a_2' x/N\) are controlled by \(AM/(BN)\ll1\); the term \(qr'/b'N\) is independent of \(a_1'\). The smooth coefficient from Section 2 has \(j\)-th normalized derivative \(O_j(q^{j\eta/4})\) after truncating its Mellin frequency. The AFE weights satisfy the log-derivative bounds from (15). It follows by integration by parts that one can restrict to \(|\ell|\ll q^\eta/Y_d\) with arbitrary power decay in the total omitted sum, by choosing enough derivatives. Each integral is \(O(q^\varepsilon Y_d)\). If \(q^\eta/Y_d<1\) there is no nonzero integer in that range. Otherwise the number of nonzero frequencies times \(Y_d\) is \(O(q^\eta)\).

More explicitly the Poisson coefficients at fixed \(r',g,a_2',b',x\), for either sign of \(r'g\), are
$$
 S(\pm qr'g\,\overline{a_2'},\ell;b')
 =\sum_{v\bmod b'}^{*}
 e\!\left(\frac{\pm qr'g\,\overline{a_2'}\bar v+\ell v}{b'}\right).
\tag{19}
$$
Poisson on each unit class yields (19) with the integrals just bounded. Here \((a_2',b')=(q,b')=1\). The classical Weil bound for Kloosterman sums gives, for every integer \(\ell\), an upper bound \(\tau(b')(b')^{1/2}(r'g,\ell,b')^{1/2}\). It applies with each sign of either frequency. For \(\ell=0\) the sum is \(c_{b'}(\pm qr'g\,\overline{a_2'})\). Inserting the coprimality condition by Möbius inversion and summing each complete additive character gives \(c_u(v)=\sum_{h\mid(u,v)}h\,\mu(u/h)\), so its magnitude is \(O(\tau(b')(r'g,b'))\). If \(j=1/2\) or \(j=1\), then
$$
\sum_{b'\asymp B/d}(r'g,b')^j
 \le\sum_{h\mid |r'g|} h^j\!\!\sum_{\substack{b'\asymp B/d\\h\mid b'}}1
 \ll (B/d)\sum_{h\mid |r'g|}h^{j-1}
 \ll_\varepsilon q^\varepsilon B/d.
\tag{20}
$$
Indeed a nonempty inner interval contains at most \(\lfloor C B/(dh)\rfloor\) multiples, for fixed \(C\), and \(h^{j-1}\le1\). All \(r'g\ne0\) have polynomial size in \(q\). The \(b'\)-average may be taken after bounding the Fourier integrals uniformly, regardless of the \(b'\)-weight. The count of rough \(a_2'\) is \(O(A_2/d_2)\) when its block is nonempty.

For the nonzero \(\ell\)-terms, the first integral length times the number of retained \((r',g)\) is \(O(q^\eta BN/(dq))\). In the second step the length times the number of \(\ell\ne0\) is \(O(q^\eta)\) and the modulus-average Weil factor is \(O(q^\varepsilon(B/d)^{3/2})\). For the zero \(\ell\)-term the second integral has length \(O(Y_d)\) and the modulus-average Ramanujan factor is \(O(q^\varepsilon B/d)\). These bounds apply separately for each factorization \(d=d_1d_2\). Multiplying by the rough count and by \(D^{-1/2}\), and summing \(d^{-5/2}\tau(d)\) or \(d^{-2}\tau(d)\), respectively, gives
$$
\begin{aligned}
E_{\ell\ne0}
 &\ll q^{-1+O(\eta)+\varepsilon}\frac{A_2B^{5/2}N}{\sqrt D}
 \ll q^{-2+9k/2-c+7\delta+O(\eta)+\varepsilon},\\
E_{\ell=0}
 &\ll q^{-1+O(\eta)+\varepsilon}\frac{ABN}{\sqrt D}
 \ll q^{3k-2+7\delta+O(\eta)+\varepsilon}.
\end{aligned}
\tag{21}
$$
For example, the factor \(Y_d(A_2/d_2)(B/d)=A/d\) yields the second line before summation. In both lines \(N\ll q^{k+6\delta+O(\eta)}\) and \(\sqrt D\gg q^{1-\delta}\). The \(\ell=0\) terms are part of the error because the first Poisson frequency \(g\) is nonzero. The terms with \(g=0\) give the same signed main integral as before.

There remains the part of B in which the balanced side has the larger coefficient scale, the long side is at \(A\), and \(AM>BN\). Use the reverse first Poisson (9), truncating against its original weight first. After reciprocity, apply the second Poisson in the long \(a_1'\bmod b'\) as above. Keep the additional phase inside the smooth weight this time, with derivative cost \(O_j((1+T_*)^j)\) in the normalized \(a_1'\) variable, where \(T_*\ll q^\eta AM/(BN)\) is a uniform upper bound for \(q|r'g|/(a'b')\) on the retained boxes. The original weights in (9) still have controlled log derivatives there. For example \(qr'/(a'M)=O(1)\), \(b'x/M=O(1)\), and \(a'x/N=O(1)\) on the fixed supports. Thus \(|\ell|\ll q^\eta(1+T_*)/Y_d\) suffices by integration by parts. The integrals themselves have length \(O(Y_d)\), also when \(\ell=0\). The sum (19) and modulus estimates (20) are unchanged. The first length times the number of \((r',g)\) is now \(O(q^\eta AM/(dq))\). Consequently
$$
\begin{aligned}
E_{\ell\ne0}^{\rm mix}
 &\ll q^{-1+O(\eta)+\varepsilon}\frac{A M A_2 B^{3/2}}{\sqrt D}(1+T_*)
 \ll q^{-4+17k/2-c+21\delta+O(\eta)+\varepsilon},\\
E_{\ell=0}^{\rm mix}
 &\ll q^{-1+O(\eta)+\varepsilon}\frac{A^2M}{\sqrt D}
 \ll q^{3k-2+7\delta+O(\eta)+\varepsilon}.
\end{aligned}
\tag{21a}
$$
For the first row use \(1+T_*\ll q^{4k-2+14\delta+O(\eta)}\) from (16) and \(A,B\ll q^k,\ M\ll q^{k+6\delta+O(\eta)}\). Its constant exponent is below \(e_2\) by a fixed margin: the difference is \(-7/4+17k/4-5c/4<-7/4+41k/12<-1/106\). This covers all mixed blocks while using (8) and (17) only on the scale range where their ratio-refined second terms were proved.

### Optimizing the error budget

For \(0<k<27/53\), the choice of \(c\) in (4) has \(2k/3<c\le3k/4<k\). The first row permits \(k<12/23\), and \(e_0< -25/53\). The smooth nonzero row obeys \(e_3<-2+(23/6)k<-5/106\). Both are strictly negative. For \(c=2k/3+\rho\), the second row is
$$
e_2=-\tfrac{53}{12}(27/53-k)+\rho/4 .
\tag{22}
$$
It is strictly negative for \(0<\rho\le27/53-k\). Conversely, \(c>2k/3\) and \(e_2<0\) imply \(k<27/53\). Thus \(c\downarrow2k/3\) gives the exact upper endpoint of the feasible exponent set. At the benchmark, direct substitution gives (5). For the choices \(k\ge1/2\) in (4) and (5), \(e_2\) is above both new smooth-block exponents. Indeed \(e_2-e_3=-1/4-k/4+5c/4>1/24\) and \(e_2>-1/24>e_0\). The former smooth spectral row is also below \(e_2\) in this range, as their difference \(e_2-(7/64-2+5k-2c)=-23/64-3k/4+9c/4>1/64\) shows. The value of \(\Delta\) is therefore unchanged. Taking \(\delta=\Delta\), the losses in (18), (21), and (21a) are at most \(21\delta\) before the arbitrarily small \(O(\eta)+\varepsilon\) losses. There is more than \(\delta\) of saving in every row. The logarithmically many boxes are absorbed in \(q^\varepsilon\).

## 5. Reassembling the two main terms

Set \(\epsilon_p=(-1)^p\). For \(q\nmid am\,bn\) character orthogonality in the primitive parity family has numerator
$$
\tfrac{q-1}{2}\bigl(\mathbf1_{am\equiv bn}+\epsilon_p\mathbf1_{am\equiv-bn}\bigr)
 -\mathbf1_{p=0}.
\tag{23}
$$
Normalize by \(|\mathcal X_p(q)|\). The congruence prefactor becomes \(1+O(q^{-1})\) and the subtractive prefactor is \((1+\epsilon_p)/q+O(q^{-2})\). For either branch of the approximate functional equation, the weighted absolute diagonal is \(O(q^\varepsilon)\) by the divisor identity in Section 6, and the absolute off-diagonal is \(O(q^{k-1/2+\varepsilon})\) by (3.1) of BPRZ and \(MN\ll q^{1+\eta}\). The unrestricted absolute sum of the two coefficient and two moment variables is \(O(q^{k+1/2+\varepsilon})\). Thus normalization contributes \(O(q^{-1+\varepsilon}+q^{k-3/2+\varepsilon})\). Removing \(q\nmid mn\) in either congruence can only add terms where both \(m,n\) are multiples of \(q\), outside the product truncation. In the unrestricted sum, requiring one to be divisible by \(q\) bounds the sum on those two variables by \(O(q^{-1/2+\varepsilon})\) by writing that variable as \(qj\) and using \(jn\ll q^\eta\). After multiplying by the coefficients and by \(q^{-1}\), this is \(O(q^{k-3/2+\varepsilon})\).

Here are the Mellin and residue details of the signed version of [BPRZ §§4.3–4.6][BPRZ]. First treat the branch with \((\alpha,\beta)\) and \(V_+\). Let \(\omega\) be the smooth geometric partition used on \(m,n\), with \(\widetilde\omega(u)=\int_0^\infty\omega(x)x^{u-1}\,dx\). Abbreviate
$$
U=1/2+\alpha+s+u,\qquad V=1/2+\beta+s+v,\qquad z=U+V-1.
\tag{24}
$$
On a hard block the zero-frequency integral has \(m=bx,\ n=\sigma(ax-qr/b)\), where \(a,b\) are the reduced coprime pair and \(r\) is the reduced nonzero integer. Inserting the two Mellin formulas for \(\omega\) and scaling \(x\) by \(q|r|/(ab)\) reduces the three integrals to
$$
\begin{array}{ll}
\displaystyle\int_1^\infty t^{-U}(t-1)^{-V}\,dt
   =\Gamma(z)\Gamma(1-V)/\Gamma(U),&\sigma=+1,\ r>0,\\[3pt]
\displaystyle\int_0^\infty t^{-U}(1+t)^{-V}\,dt
   =\Gamma(z)\Gamma(1-U)/\Gamma(V),&\sigma=+1,\ r<0,\\[3pt]
\displaystyle\int_0^1 t^{-U}(1-t)^{-V}\,dt
   =\Gamma(1-U)\Gamma(1-V)/\Gamma(1-z),&\sigma=-1,\ r>0 .
\end{array}
\tag{25}
$$
The sign \(\sigma=-1\) forces \(r>0\). In the first integral use \(y=1/t\). In the second use \(y=t/(1+t)\); the third is the beta definition. Initially take \(0<\Re z<1\), \(\Re U,\Re V<1\), so all integrals converge. Define \(H_1,H_2\) as the first and second gamma ratios, each augmented by \(\epsilon_p/2\) times the third. Write \(P_j\) for the integrals with \(H_j\) and the positive \(r\)-sum \(\sum_{r\ge1}r^{-z}\). Their common integrand, apart from \(H_j\), the \(r\)-sum and \(ds\,du\,dv\), is
$$
\frac{w_{da}\overline{w_{db}}}{dab}\,
 \widetilde\omega(u)\widetilde\omega(v)M^uN^v
 \frac{\mathcal G_+(s)}s
 (q/\pi)^s (q/a)^{-(U-1/2)}(q/b)^{-(V-1/2)},
\tag{26}
$$
summed over \((a,b)=1,d\ge1\) and integrated with \((2\pi i)^{-3}\). Here \(\mathcal G_+(s)\) is \(G(s)\) times the product of gamma ratios in (15). Begin with a finite \(r\)-sum. In the physical integrals the compact supports make all \(|r|\gg H/q\) terms zero. After moving the contours, let this truncation tend to infinity on the absolutely convergent lines used below. Formula (26) exhibits all scaling factors.

Use \(\Re u=0,\Re v=\eta\) for \(P_1\) and exchange these for \(P_2\), with initial \(\Re s=\eta\). In \(P_1\), move \(\Re s\) to \(1/2-\eta/3\). With shifts as in (1) and sufficiently large \(q\), the new line has \(\Re z>1\), crosses \(V=1\) and stays left of the next gamma pole. The residue of \(H_1\) in \(s\) at \(V=1\) is \(-(1+\epsilon_p/2)\), since \(z=U\) there. For the residue series move the \(u\)-line to \(2\eta\) term by term, then use the absolutely convergent zeta series. Returning the \(s\)-line with \(\zeta(z)\) now inserted crosses the gamma pole and the additional pole at \(z=1\); the latter has \(s\)-residue \(1/2\) in \(\zeta(z)\). Denote the resulting small-line integral by \(P_1''\), the original gamma residue and its returned version by \(R_1,R'_1\), and the zeta residue by \(R''_1\). Contour orientation gives \(P_1=P_1''-(R_1-R'_1)+R''_1\). The same operations on \(P_2\) exchange \(u,v\), \(\alpha,\beta\) and \(U,V\).

Denote the unrestricted sum for the block, with weights \(\omega(m/M)\omega(n/N)V_+(\pi mn/q)\) and denominator \(\sqrt{ab}\,m^{1/2+\alpha}n^{1/2+\beta}\) in unreduced \(a,b\), by \(\mathfrak C(M,N)\). Moving the \(u\)-line of \(R_1\) back across \(u=v-\alpha+\beta\) gives \(R_1-R'_1\), with coefficient \(-(1+\epsilon_p/2)/q\) times the continuum version of \(\mathfrak C(M,N)\). To see the scale explicitly, at this residue \(U=V=1\) and \(s=1/2-\beta-v\). The two factors \(q/a,q/b\) give \(\sqrt{ab}/q\), and
\(\widetilde\omega(u)M^u=\int_0^\infty x^{u-1}\omega(x/M)\,dx\), where \(u=1/2-\alpha-s\); the analogous \(v\)-expression is the \(n\)-integral. The reflected calculation gives the same coefficient for \(R_2-R'_2\).

At \(z=1\) the third term in (25) vanishes away from the intersecting gamma poles. On this hyperplane \(H_1=2/(\alpha-\beta+u-v)\), \(H_2=-2/(\alpha-\beta+u-v)\). Set \(w=u+v\), so that in both residues \(\Re w=\eta\), \(v=w-u\), and the product Mellin factor is \(M^uN^{w-u}\). Hold \(w\) fixed. The two inner \(u\)-lines have real parts \(0\) and \(\eta\) and straddle the same pole \(u=(w-\alpha+\beta)/2\). Since \(\zeta(z)\) has \(s\)-residue \(1/2\), the signed integrands differ by the denominator \(1/(\alpha-\beta+2u-w)\), with \(u\)-residue \(1/2\). The left-line integral minus the right-line integral gives the negative residue. There \(U=V=1\) and \(s=1/2-\beta-v\). The outer variable becomes \(v=(w+\alpha-\beta)/2\), so \(dw=2\,dv\) cancels the \(u\)-residue factor \(1/2\). Thus the coefficient of the continuum version of \(\mathfrak C(M,N)\) in \(R''_1+R''_2\) is \(-1/q\).

These are the contour moves of BPRZ (4.6)–(4.8), with \(3/2\) replaced by \(1+\epsilon_p/2\) at the two gamma poles. The separated contours avoid the intersections. On the contours the gamma quotients in (25) have at most polynomial growth in the imaginary directions, as their exponential factors are bounded by the triangle inequality. For example \(|\Im z|+|\Im V|\ge|\Im U|\) for the first ratio. Rapid Mellin decay and the Gaussian in \(G\) justify the changes of variables and contour moves.

Euler summation on a compact scaled support changes \(\int x^{u-1}\omega(x/M)\,dx\) to \(\sum_m m^{u-1}\omega(m/M)\) with error \(O((1+|u|)M^{\Re u-1})\), by integrating the derivative on each unit interval. Apply this in both variables on the residue line. Since \(\Re s=1/2+O(\eta),\Re u,\Re v=O(\eta)\), the error after the coefficient \(1/q\) is \(O(q^{k-1/2+O(\eta)+\varepsilon}(M^{-1}+N^{-1}))\). This follows by bounding the coefficient sum by \(O(q^{k+\varepsilon})\) and the two unweighted Mellin integrals or sums by \(M^{O(\eta)},N^{O(\eta)}\). By (16) this is \(O(q^{4k-5/2+8\delta+O(\eta)+\varepsilon})\). Consequently on \(\mathcal A_3\) the signed zero terms are
$$
P_1''+P_2''+\frac{1+\epsilon_p}{q}\mathfrak C(M,N)
 +O(q^{-\delta+\varepsilon}).
\tag{27}
$$
Indeed the coefficient is \(2(1+\epsilon_p/2)-1\). On \(\mathcal A_{2,<}\), the per-sign zero frequency of Proposition 3.2 has the \(n\)-integral in place of the \(n\)-sum. Euler summation on the original \(s\)-line gives error \(O(q^{-1+\varepsilon}\sqrt{ABM/N})\), because the \(m\)-sum is \(O(M^{1/2+\varepsilon})\) and the discrepancy for \(n\) is \(O(N^{-1/2+\varepsilon})\). Since \(ABM/N=(A/N)(BM)\ll q^{1-8\delta+O(\eta)}\) there, the error is \(O(q^{-1/2-4\delta+O(\eta)+\varepsilon})\). The same estimate with \(M,N\) reversed holds on \(\mathcal A_{2,>}\). On \(\mathcal A_1\), \(q^{-1}\mathfrak C(M,N)\ll q^{-1+\varepsilon}\sqrt D\ll q^{-\delta+\varepsilon}\). Thus the signed unrestricted terms can be summed over all blocks and cancel the subtraction in (23). In odd parity both coefficients are zero.

It remains to sum \(P''_1+P''_2\). The real-part estimate in [BPRZ, Lemma 4.2][BPRZ], with the same conditions \(0<\Re z<1,\ \Re U,\Re V<1\) and the signed kernels (25), is
$$
|P_j''(M,N)|\ll_\varepsilon q^\varepsilon
 \min\{\sqrt{ABMN}/q,\sqrt{A/N},\sqrt{B/M}\}.
\tag{28}
$$
For scales of polynomial size this follows by bounding (26) on \((\Re s,\Re u,\Re v)\) equal to \((\eta,1/2-2\eta,1/2-2\eta)\), \((1/2-2\eta,0,-1/2+3\eta)\), and the last triple with the last two entries exchanged. The underlying bound is \(q^{-\Re(s+u+v)+\varepsilon}M^{\Re u}N^{\Re v} A^{\Re(s+u)}B^{\Re(s+v)}\). All gamma and zeta arguments stay a fixed distance from their poles for fixed \(\eta\) and large \(q\). This makes the extension across \(\mathcal A_1,\mathcal A_{2,<},\mathcal A_{2,>}\) cost \(O(q^{-\delta+\varepsilon})\). To include tails in the geometric partition, one can translate the three real parts by \((L,-L,-L)\) for \(L>0\), keeping \(U,V,z\) fixed. This gains \((q/(\pi MN))^L\) for \(MN>q^{1+\eta}\). If a scale is below a fixed positive constant, the estimates giving \(\sqrt{ABMN}/q\) and \(\sqrt{A/N}\) have respectively positive and negative \(N\)-exponents bounded away from zero. For fixed small \(M\) their minimum is bounded at the crossing by \(q^{3k/4-1/2+O(\eta)+\varepsilon}M^{1/4-O(\eta)}\). Summation on either side of the crossing is geometric. The exchanged estimates apply when \(N\) is small. These bounds justify both the large-product and small-scale extensions used in BPRZ §4.5.

Apply the regular-strip form of [BPRZ, Lemma 4.3][BPRZ]. If \(F(u,v)\) is the sum of the two inner \(s\)-integrals from (26) after inserting \(\zeta(z)\), with the two Mellin windows and their scale powers removed, the identity being used is
$$
\sum_{M,N}\frac{1}{(2\pi i)^2}
 \int\!\!\int F(u,v)\widetilde\omega(u)\widetilde\omega(v)
                  M^uN^v\,du\,dv=F(0,0).
\tag{28a}
$$
Here \(F\) is regular for \(u,v\) in a small strip about the imaginary axes with \(\Re s=\eta\), since \(0<\Re z<1\) and \(\Re U,\Re V<1\) there. Moving to the imaginary axes on that strip and using Poisson on the scale grid proves the identity. In fact the translates of \(\omega(e^x)\) by multiples of \(\log\lambda\) sum to one, so the Fourier coefficients at nonzero multiples of \(2\pi/\log\lambda\) vanish. The zero coefficient before normalization is \(\log\lambda\), which cancels the density of each grid. The rapidly decaying Mellin transforms and (28) with the tail estimates justify summing the geometric partition and moving contours in that strip.

With \(u=v=0\), put \(H_p=H_1+H_2\). The Euler reflection formula makes \(H_p\) equal to \(\Gamma(z)\Gamma(1-U)\Gamma(1-V)/\pi\) times
\(\sin(\pi U)+\sin(\pi V)+\epsilon_p\sin(\pi z)\).
The bracket equals \(4\cos(\pi z/2)f_p(U)f_p(V)\), where \(f_0(x)=\sin(\pi x/2)\), \(f_1(x)=\cos(\pi x/2)\). Applying reflection and duplication to this expression gives
$$
H_p=\sqrt\pi\,\frac{\Gamma(z/2)}{\Gamma((1-z)/2)}
 \frac{\Gamma((1-U+p)/2)\Gamma((1-V+p)/2)}
      {\Gamma((U+p)/2)\Gamma((V+p)/2)}.
\tag{29}
$$
For example, duplication yields \(2^{U}\Gamma(1-U)f_p(U)/\sqrt\pi=\Gamma((1-U+p)/2)/\Gamma((U+p)/2)\), and the corresponding formula holds for \(V\). Duplication at \(z\) and reflection at \((1+z)/2\) give the first ratio in (29) since \(U+V=1+z\). By the zeta functional equation the product of its first two factors with \(\zeta(z)\) is \(\pi^z\zeta(1-z)\).

For arbitrary shifts \((u_0,v_0)\) in the direct or reflected order, let \(\mathcal G_p(s;u_0,v_0)\) be the gamma product and \(G\) from (15) with those shifts. Define
$$
\mathcal J_{\rho}(u_0,v_0)=\frac1{2\pi i}\int_{(\rho)}
 \mathcal G_p(s;u_0,v_0)\zeta(1+u_0+v_0+2s)
 \sum_{d,(a,b)=1}\frac{w_{da}\overline{w_{db}}}{d\,a^{1+v_0}b^{1+u_0}}
 \left(\frac{q}{\pi ab}\right)^s\frac{ds}{s}.
\tag{30}
$$
The direct diagonal \(am=bn\), with \(m=b\ell,n=a\ell\) after reducing \(a,b\), is \(\mathcal J_{\eta}(\alpha,\beta)\). In the off-diagonal integral (26), insert (29), apply the zeta functional equation and change \(s\mapsto-s\). The result is \(-X_p(\alpha,\beta)\mathcal J_{-\eta}(-\beta,-\alpha)\). In detail, \((q/\pi)^s (q/a)^{-(\alpha+s)}(q/b)^{-(\beta+s)}\pi^{\alpha+\beta+2s}=(q/\pi)^{-\alpha-\beta}a^\alpha b^\beta(\pi ab/q)^s\). The gamma numerators after cancellation are those at the reflected shifts and reflected contour. The sign comes from \(1/s\) on the new upward-oriented line. Applying the same computation to the dual branch of the approximate functional equation gives \(X_p(\alpha,\beta)\mathcal J_\eta(-\beta,-\alpha)-\mathcal J_{-\eta}(\alpha,\beta)\), since \(X_p(\alpha,\beta)X_p(-\beta,-\alpha)=1\).

For either pair of shifts, moving the \(-\eta\) contour in (30) to \(+\eta\) gives the difference of the integrals as the residue at \(s=0\). The potential zeta pole at \(s=-(u_0+v_0)/2\) is cancelled by \(G\). There is no gamma pole in this strip. Since \(\mathcal G_p(0;u_0,v_0)=1\), the two residues are exactly (2). Estimates (17), (18), (21), (21a), (27) and (28) give the error in (3). To remove \(|\alpha+\beta|\ge1/\log q\), hold \(\alpha\) fixed and apply the maximum-modulus principle to \(I_p-\mathcal D_p\) on the disk \(|\alpha+\beta|\le1/\log q\), using the already proved boundary estimate with \(C_0,C_1\) enlarged by fixed amounts. The analyticity of the difference was verified after (2). This finishes Theorem 1 and Corollary 1.1.

## 6. The hard cutoff

A uniform smoothing estimate is needed because the profile will depend on \(q\). Work with the real Fréchet space of \(C^\infty([0,1])\) functions flat at \(1\), extended by zero above \(1\), with seminorms \(p_j(W)=\max_{\ell\le j}\|W^{(\ell)}\|_\infty\). This permits \(W=1\) near zero. Let \(Q_i(W)\) be \(q^{\Delta/2}(I_p-\mathcal D_p)\) for the coefficients from Theorem 1, indexed by \(i=(q,p,\alpha,\beta)\), with the removable pole already combined. Each \(Q_i\) is a continuous quadratic form. With the fixed choice \(\varepsilon=\Delta/4\) in (3), the \(Q_i\) are pointwise bounded. The closed sets \(\{W : \sup_i|Q_i(W)|\le m\}\) cover the space. Baire's theorem gives \(W_0\), positive \(r\), and an integer \(J\) such that \(W_0+h,W_0-h,W_0\) lie in one such set whenever \(p_J(h)<r\). The parallelogram identity bounds \(|Q_i(h)|\) by \(2m\) there. Scaling \(h\) proves
$$
|I_p-\mathcal D_p|\ll q^{-\Delta/2}p_J(W)^2 .
\tag{31}
$$
The order \(J\) is independent of \(q\) and of the final error parameter. This supplies the needed degree of uniformity from the fixed-profile theorem.

Take \(0<\tau<\min\{\kappa/2,\Delta/(8(J+1))\}\), set \(h=q^{-\tau}\), and choose a fixed smooth function \(F\) valued in \([0,1]\), with \(F=0\) on \((-\infty,0]\) and \(F=1\) on \([1,\infty)\). Then \(W_{q,\tau}(x)=F((1-x)/h)\) equals one on \(0\le x\le1-h\), vanishes for \(x\ge1\), and \(p_J(W_{q,\tau})\ll q^{J\tau}\). Its moment error in (31) is \(O(q^{-\Delta/4})\). The coefficient difference is supported on the integer interval \(\mathcal E=((1-h)X,X]\), including \(X\) if it is an integer.

Under Dirichlet GRH the conditional Lindelöf bound is \(L(1/2+\alpha,\chi)\ll_{C_0,C_1,\varepsilon}q^\varepsilon\) uniformly in (1), and likewise for \(\beta,\bar\chi\). This is the degree-one GRH consequence of the uniform analytic-conductor Lindelöf bound, with conductor \(O(q(1+|\Im\alpha|))\); to the left of the critical line use the functional equation and \(q^{O(1/\log q)}\). See [Michel–Venkatesh, §3][MV]. For a polynomial \(\sum_{n<q}a_n\chi(n)\), all-character orthogonality gives its mean square \(\sum|a_n|^2\), since distinct support indices are distinct nonzero residues. The average over either primitive parity family of the nonnegative square is at most a bounded multiple of the all-character mean. In particular, writing \(M_{\rm sh}\) and \(M_{\rm sm}\) for the two polynomials,
$$
\mathbb E_p|M_{\rm sh}-M_{\rm sm}|^2\ll\sum_{n\in\mathcal E}n^{-1}
 \ll h+X^{-1}\ll q^{-\tau},\qquad
\mathbb E_p(|M_{\rm sh}|^2+|M_{\rm sm}|^2)\ll\log(2X).
\tag{32}
$$
Thus \(\big||M_{\rm sh}|^2-|M_{\rm sm}|^2\big|\le
 |M_{\rm sh}-M_{\rm sm}|(|M_{\rm sh}|+|M_{\rm sm}|)\), Cauchy–Schwarz and the GRH bound give a change \(O(q^{-\tau/2+\varepsilon})\) in the moment.

For the main-term comparison write \(a=d a',\ b=d b'\), \(d=(a,b)\), \(z=\alpha+\beta\) for unreduced \(a,b\). The kernel multiplying \(w_a\overline{w_b}\) in (2) is
$$
\frac{d}{ab}(a'/b')^\alpha
 \left[(a')^{-z}\zeta(1+z)+X_p(\alpha,z-\alpha)(b')^z\zeta(1-z)\right].
\tag{33}
$$
At \(z=0\) the bracket, obtained by combining terms first, is
$$
2\gamma_{\rm E}+\log\frac{q}{\pi a'b'}
 +\tfrac12\psi((1/2+p+\alpha)/2)
 +\tfrac12\psi((1/2+p-\alpha)/2).
\tag{34}
$$
Here \(\psi=\Gamma'/\Gamma\). This follows by expanding \(\zeta(1\pm z)=\pm z^{-1}+\gamma_{\rm E}+O(z)\) and differentiating \(X_p(\alpha,z-\alpha)\) at \(0\). For \(|z|\ge1/\log q\), one-term Euler summation up to \(q\) gives \(\zeta(1\pm z)\ll\log q\) on (1). The initial sum is \(O(\log q)\), the integral tail is \(O(|z|^{-1})\), and the remainder is \(O((1+|z|)q^{-1+O(1/\log q)})\). The other factors have uniformly bounded modulus there by Stirling and \(a,b<q\). For \(|z|<1/\log q\) use the maximum-modulus principle on the combined kernel. The bound is \(O((d/ab)\log q)\) throughout.

Since \((a,b)=\sum_{\ell\mid a,\ \ell\mid b}\varphi(\ell)\), for \(a\ge1\) one has
$$
\sum_{b\le X}\frac{(a,b)}{ab}
 =\frac1a\sum_{\ell\mid a}\frac{\varphi(\ell)}{\ell}
       \sum_{j\le X/\ell}\frac1j
 \ll\frac{\tau(a)\log(2X)}a\ll_\varepsilon q^\varepsilon/a .
\tag{35}
$$
In the last inequality \(a\le X\). A difference of coefficient products in (33) has magnitude at most two, with at least one index in \(\mathcal E\). Apply (35) on that index and sum over the two possibilities. By (32) the change in the combined main terms is \(O(q^{-\tau+\varepsilon})\), including on the pole plane. Combining (31)–(35) proves Theorem 2 with \(\Delta_{\rm sharp}=\tau/2\).

On 20 November 2026, Levent Alpöge announced the original Lean development for RH and Dirichlet GRH. Sutherland reports that the original 175,187 modules were compiled with Lean and Mathlib v4.33.1. Some subsequent checks of exports, including Lean replay and statement comparison, used tools from Lean v4.36.0. His separate record for the shorter 25 November release reports checks of its readable and compact editions with Lean v4.35.0. The records were updated on 27 November. Theorem 2 uses Dirichlet GRH as its stated hypothesis. [Alpöge][Alpoge] · [Original verification][Sutherland] · [Shorter release verification][Shorter]

## 7. Relation to earlier results and to the \(2/2\) cutoff

- **Bui–Pratt–Robles–Zaharescu.** Theorem 1.1 allows arbitrary coefficients satisfying \(w_n\ll_\varepsilon n^\varepsilon\) at length exponent \(\kappa<51/101\), with independent logarithmic shifts. Theorem 1.2 treats coefficients supplied as a convolution of factors of exponents \(\kappa_1,\kappa_2\), subject to \(9(\kappa_1+\kappa_2)+\max(\kappa_1,\kappa_2)<5\). Balanced factors allow \(\kappa<10/19\). Theorem 1.3 treats a supplied convolution with a smooth first factor at the \(q^{1/2+\varepsilon}\) scale and a rough second factor with \(\kappa_2<1/14-(7/64)/7\). Here the coefficient is a single \(\mu(n)W(n/X)\), with local factorizations supplied by (6). [BPRZ, Theorems 1.1–1.3][BPRZ]
- **Dickinson.** Theorem 1.3 is stated for general positive integer moduli and permits the strict range \(\kappa<69/128\) at length \((qT)^\kappa\). It retains the smooth height integration \(t\asymp T\) and the condition \(T\gg q^\varepsilon\) of Theorem 1.2. Only one coefficient sequence must have the form \(\mu(n)f(n)\) with \(f\) smooth and bounded and \(f'(x)\ll_\varepsilon x^{-1+\varepsilon}\). The other sequence is allowed general coefficients of size \(O_\varepsilon(n^\varepsilon)\). [Dickinson, Theorems 1.2–1.3][Dickinson]
- **Khan–Milićević–Ngo.** The mollifier has a direct character sum and a Gauss-weighted dual sum, with separate length parameters and mixed terms. Their result has a different mollifier design. [Khan–Milićević–Ngo, §2][KMN]
- **Pascadi.** The November 2026 preprint gives the strict length range \(\sigma<207/389\) for a height average of \(\zeta\). Its Corollary 4.8 includes the factor \(\sqrt{|\vartheta|K}/N_0\) in the bound, where \(\vartheta\) multiplies the third numerator variable, \(K\) bounds its length and \(N_0\) is the common sequence bound. Take the extremal BPRZ lengths \(d=1,\ A\asymp B\asymp N\asymp q^\kappa,\ M\asymp q^{2-3\kappa}\). Then \(D\asymp q^2\), \(H\asymp q^{2\kappa}\), and the forward Poisson cutoffs are \(R\asymp q^{2\kappa-1}\), \(G\asymp q^{4\kappa-2}\), before arbitrarily small power enlargements. Thus direct substitution of \(K\asymp RG\asymp q^{6\kappa-3}\), \(\vartheta=q\) and \(N_0\asymp q^\kappa\) produces \(q^{2\kappa-1}\) from that factor. Equivalently, \(|\vartheta|K/N_0^2\asymp q^{4\kappa-2}>1\) asymptotically for \(\kappa>1/2\), so the factor is a loss in this direct bound. [Pascadi, Corollaries 1.3 and 4.8 and Theorem 5.1][Pascadi]

In the companion \(2/2\) ratio notation, writing the ambient prime scale as \(Q^\eta\), a rectangular application of the single-piece length bound on the critical line reaches side exponent \(\kappa\eta<(27/53)\eta\), measured with respect to \(Q\). A hyperbolic restriction \(uv\le Q^\eta\) instead has coordinate intercept \(Q^\eta\), so it admits side exponent \(\eta\) near the axes. The accompanying moment estimate with that coupled support requires the separate hyperbolic argument. This comparison concerns the admissible support in the two truncations.

## Appendix A. Lean 4.36.0 declaration blueprint

The intended module is `lean/FareyGoldbach/MoebiusTwistedMoment.lean`. The arithmetic uses `ArithmeticFunction ℤ`, with multiplication denoting Dirichlet convolution, `1` denoting \(\delta_1\), and `(↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)` denoting the constant-one function on positive arguments. The existing module `FareyGoldbach.Target3BMoebiusSplit` supplies `Target3B.moebiusAtMost`, `Target3B.moebiusAbove` and `Target3B.moebius_two_cutoffs`. The block below records the actual imports. Eight declarations are marked `PENDING` and use `axiom` solely as a type-checking placeholder. Their intended proofs are described below. The two rational certificates have proof terms.

```lean
import FareyGoldbach.Target3BMoebiusSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.NormNum

namespace MoebiusTwistedMoment.Blueprint

open ArithmeticFunction

-- PENDING 1
axiom above_mul_above_eq_zero
    {Y n : ℕ} (hn : n ≤ Y * Y) :
    (Target3B.moebiusAbove Y * Target3B.moebiusAbove Y) n = 0

-- PENDING 2
axiom moebius_truncation
    {Y n : ℕ} (hn : n ≤ Y * Y) :
    moebius n =
      2 * Target3B.moebiusAtMost Y n -
        ((Target3B.moebiusAtMost Y * Target3B.moebiusAtMost Y) *
          (↑zeta : ArithmeticFunction ℤ)) n

-- PENDING 3
axiom gcd_factor_split
    {a₁ a₂ b : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb : 0 < b) :
    let d := Nat.gcd (a₁ * a₂) b
    let d₁ := Nat.gcd a₁ d
    let d₂ := d / d₁
    d₂ ∣ a₂ ∧ Nat.Coprime (a₁ / d₁) d₂

-- PENDING 4
axiom cancel_two_gcd_factors
    {d A B M N Q : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hB : 0 < B)
    (hN : 0 < N) (hQ : 0 < Q) :
    (Q * (A*M/(d*Q)) * (A/(d*N))) / ((A/d)*(B/d)) = A*M/(B*N)

-- PENDING 5
axiom triple_grouping
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxz : x ≤ z) (hyz : y ≤ z) :
    x*y ≤ (x*y*z) ^ (2/3 : ℝ)

def E₁ (k : ℚ) := -3 + 23*k/4
def E₂ (k c : ℚ) := -9/4 + (17*k+c)/4
def E₃ (k c : ℚ) := -2 + 9*k/2 - c
def E₀ (k : ℚ) := 3*k - 2

theorem benchmark :
    E₁ (127/250) = -79/1000 ∧ E₂ (127/250) (7/20) = -7/2000 ∧
    E₃ (127/250) (7/20) = -16/250 ∧ E₀ (127/250) = -119/250 := by
  norm_num [E₁, E₂, E₃, E₀]

theorem record_increment :
    (51/101 : ℚ) < 27/53 ∧ (27/53 : ℚ) - 51/101 = 24/5353 := by
  norm_num

def Feasible (k : ℝ) : Prop :=
  0 < k ∧ ∃ c : ℝ, 2*k/3 < c ∧ c < k ∧
    -3+23*k/4 < 0 ∧ -9/4+(17*k+c)/4 < 0 ∧
    -2+9*k/2-c < 0 ∧ 3*k-2 < 0

-- PENDING 6
axiom feasible_iff (k : ℝ) : Feasible k ↔ 0 < k ∧ k < 27/53

-- PENDING 7
axiom feasible_isLUB : IsLUB {k : ℝ | Feasible k} (27/53)

-- PENDING 8
axiom exists_edge_width {κ Δ : ℝ} (hκ : 0 < κ) (hΔ : 0 < Δ) (J : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < κ/2 ∧ 8*((J : ℝ)+1)*τ < Δ

end MoebiusTwistedMoment.Blueprint
```

The block type-checks with Lean 4.36.0 via `lake env lean --stdin` from the repository's Lean project.

For `above_mul_above_eq_zero`, expand `ArithmeticFunction.mul_apply` using `n.divisorsAntidiagonal`. A pair with both entries \(>Y\) would have product \(\ge(Y+1)^2>Y^2\) by natural multiplication monotonicity. Therefore one `moebiusAbove` term vanishes. Apply the double-cutoff theorem with \(R=S=Y\). Its tail is zero after convolution by \(1\) on \(n\le Y^2\), since every divisor of \(n>0\) is at most \(n\). Use `coe_mul_zeta_apply` for that divisor sum and `two_mul` for the two equal terms. At \(n=0\) arithmetic functions vanish by their defining property.

For `gcd_factor_split`, use the prime valuation formulas for gcd, multiplication and division by a divisor on positive naturals. The two valuation conclusions are \(u-\min(s,u)\le t\) and \(\min(s-\min(s,u),u-\min(s,u))=0\), using the notation of Section 3. Divisibility and the gcd-one characterization by valuations give the result. Positivity discharges the denominators in `cancel_two_gcd_factors` with `field_simp` followed by `ring`. For `triple_grouping`, from \(x,y\le z\) get \(xy\le z^2\), multiply by \((xy)^2\), and obtain \((xy)^3\le(xyz)^2\). Taking positive cube roots gives the declared real power inequality, using monotonicity of the cube on nonnegative reals and the real-power multiplication law.

For `feasible_iff`, necessity is the linear bound from \(2k/3<c\) and \(E_2<0\) in (22). For sufficiency introduce \(\rho=\min(k/12,27/53-k)>0\) and \(c=2k/3+\rho\), split out the two inequalities of the minimum, and use the linear bounds in Section 4. This identifies the feasible set with the open interval \((0,27/53)\). For `feasible_isLUB`, the right endpoint is an upper bound. If \(b<27/53\), the midpoint of \(\max(0,b)\) and \(27/53\) is feasible and greater than \(b\), proving leastness. For `exists_edge_width`, take half the minimum of \(\kappa/2\) and \(\Delta/(8(J+1))\), both strictly positive. The Appendix verifies the two `norm_num` certificates and the types of the eight pending declarations. The analytic arguments are given in the body of the draft.

[BPRZ]: https://research.manchester.ac.uk/files/162405762/BuiPrattRoblesZaharescu_submission_post_referee.pdf
[DickinsonThesis]: https://research.manchester.ac.uk/files/274923527/FULL_TEXT.PDF#page=152
[DickinsonVaughan]: https://arxiv.org/html/2211.06264#S2.SS6.SSS1
[Dickinson]: https://arxiv.org/html/2211.06264#S1.Thmtheorem3
[KMN]: https://arxiv.org/html/1911.10268v2#S2.E4
[Pascadi]: https://arxiv.org/html/2611.34917v1
[MV]: https://math.stanford.edu/~akshay/research/linnik.pdf
[Alpoge]: https://alpo.ge/remark.pdf
[Sutherland]: https://math.mit.edu/~drew/grh/
[Shorter]: https://math.mit.edu/~drew/shortgrh/
