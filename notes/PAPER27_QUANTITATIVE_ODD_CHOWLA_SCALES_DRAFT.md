# Quantitative Bad-Scale Bounds and One-Sided Drift Equivalence for Odd-Order Chowla Correlations

**Abstract.** For every fixed odd order and fixed tuple of shifts, the absolute unweighted Möbius and Liouville correlations have mean \(O((\log\log R)^{-c})\) on every interval of logarithmic scales of length \(R\), uniformly in its location. The exponent is the minimum of \(1/2\) and an exponent in the published von Mangoldt uniformity estimate of Tao and Teräväinen. We obtain a corresponding bound for the number of bad dyadic scales. We also show that convergence of the unweighted correlation at all scales is equivalent to either of two one-sided conditions on its doubling increment. The proof combines a finite cyclic entropy inequality with a local Gowers comparison in which the moving endpoint of the correlation is retained exactly on full blocks.

## 1. Introduction, Main Results, and Context

All logarithms are natural. Extend \(f=\mu\) or \(f=\lambda\) to the nonpositive integers by zero. For a tuple \(\mathbf h=(h_1,\ldots,h_k)\), a positive integer \(a\), a real \(t\), and \(X>0\), write
$$
F_a(t)=e^{-t}\sum_{1\le n\le e^t}\prod_{i=1}^k f(n+ah_i),
\qquad C_{k,\mathbf h}(X)=F_1(\log X).
\tag{1}
$$
The normalizer is the real cutoff, and an empty sum is zero. Thus \(|F_a(t)|\le1\) on the whole real line. For an interval \(I\) of positive finite length, \(\|G\|_{1,I}=|I|^{-1}\int_I|G(t)|\,dt\). Constants with subscript \(\mathbf h\) may depend on the length of the tuple. All thresholds and estimates used below can be taken effective.

**Theorem 1 (Uniform quantitative window bound for all fixed odd orders).** Fix an odd integer \(k\ge3\) and a tuple of distinct integer shifts \(\mathbf h\). Let \(\gamma_k>0\) be an effective exponent admissible for both terms of the von Mangoldt bound in [TT25, Theorem 1.4], and set \(c_k=\min\{1/2,\gamma_k\}\). For \(R\ge R_0(\mathbf h)\),
$$
\sup_{\substack{I\subset[0,\infty)\\ I\ {\rm interval},\ |I|=R}}
\frac1R\int_I |C_{k,\mathbf h}(e^t)|\,dt
\ll_{\mathbf h}(\log\log R)^{-c_k}.
\tag{2}
$$
In particular, the logarithmic measure of the \(\varepsilon\)-bad \(X'\) in \([1,X]\) is \(O_{\mathbf h}(\varepsilon^{-1}\log X\,(\log\log\log X)^{-c_k})\) for \(X\) sufficiently large.

**Corollary 1.1 (Quantitative dyadic bad-scale count).** If \(0<\varepsilon<1\), \(J_0\ge0\) is an integer and \(J\ge3\) is an integer, then
$$
\#\{J_0\le j<J_0+J:\ |C_{k,\mathbf h}(2^j)|>\varepsilon\}
\ll_{\mathbf h}\varepsilon^{-2}J(\log\log J)^{-c_k}.
\tag{3}
$$

**Theorem 2 (One-sided drift equivalence).** Write \(\Delta_{k,\mathbf h}(X)=C_{k,\mathbf h}(2X)-C_{k,\mathbf h}(X)\). In the setting of Theorem 1, each of the following two inequalities is individually equivalent to \(C_{k,\mathbf h}(X)\to0\) as \(X\to\infty\).
$$
\limsup_{X\to\infty}\Delta_{k,\mathbf h}(X)\le0,
\qquad
\liminf_{X\to\infty}\Delta_{k,\mathbf h}(X)\ge0.
\tag{4}
$$

The dilation and prime-to-rough comparison follow the architecture of [TT18, §§3–5]. The pointwise finite entropy argument and the full-block comparison allow absolute values on the outer scale variable with a bound uniform in the window location. The \(1/2\) in the exponent comes from a quadratic entropy budget and a rough-number variance estimate. Theorem 2 is a consequence of the uniform window statement and a deterministic argument for bounded summands.

| Source | Result or input relevant here |
| --- | --- |
| [TT18], J. Théor. Nombres Bordeaux, 2018 | Gives a proof of signed logarithmically averaged odd-order Chowla without ergodic theory. Remark 1.3 records the signed Möbius estimate for odd total multiplicity. Its dilation and prime-to-rough arguments are antecedents of the present proof. |
| [TT19], Algebra & Number Theory, 2019 | Corollary 1.8(i) gives logarithmic Banach density zero for a fixed tolerance under weak nonpretentiousness. Corollary 1.14 gives one exceptional set of ordinary logarithmic density zero and expressly permits replacing any one or more Liouville factors by Möbius, including all of them. |
| [TT25], JEMS, 2025 | Theorem 1.4 gives effective quantitative \(U^k\) uniformity against the Cramér model. Corollary 1.5 is a \(W\)-tricked version at its specified smaller cutoff. Equation (1.7) sketches a triply logarithmic estimate for the signed logarithmic average of the summand. |
| [GT08], Proc. Edinburgh Math. Soc., 2008 | Published quantitative \(U^3\) inverse theory. Its role in the \(k=3\) specialization is described in [TT25, Remark 6.4] and in [Section 7](#7-arbitrary-odd-orders-repeated-shifts-and-comparison-with-known-quantitative-results). |
| [TT26], arXiv:2512.01739v2 | Remarks 3.2, item (iii) (the third bullet), gives a power-of-log bound at almost all scales for Liouville affine forms satisfying \(a_1b_2\ne a_2b_1\). Remark 4.2 concerns local limits for arithmetic-function differences and divisor-function ratios. |
| [HLO26], arXiv:2610.12869v2 | Studies qualitative odd-order Liouville averages over arbitrary growing rectangles. Proposition 3.5 and Remark 3.7 establish a closely related prime-wise Pinsker budget on a two-dimensional invariant system with a \(p^{-2}\) conditioning event. Remark 3.7 explicitly records a bound for \(\sum_p |e_p|^2/p\). |
| This article | The quantity in (2) averages the **absolute value** of the unweighted correlation on an arbitrary moving log-scale window. (3) and (4) are consequences of that uniformity. |

The sole higher-order prime-uniformity input in the proof of Theorem 1 is [TT25, Theorem 1.4], used in its un-\(W\)-tricked form. The argument is unconditional and uses no generalized Riemann hypothesis. Both [TT26] and [HLO26] are cited for comparison and attribution and neither is a proof dependency. The published all-order input itself credits the quantitative inverse theory of Manners [Man18] in its proof. For \(k=3\), the published inverse theorem of [GT08] gives the alternative specified in [TT25, Remark 6.4].

## 2. Stride-\(a\) Cyclic-Group Finite Entropy Decrement and Prime-Wise Pinsker

Put \(L=\log\log R\) and set
$$
H_1=\exp((\log R)^{1/8}),\quad H_2=\exp((\log R)^{1/4}),\quad
H_3=\exp((\log R)^{1/2}),\quad H_4=R^{1/10}.
\tag{5}
$$
For large \(R\), these are strictly increasing. Define \(\mathcal P_1=\{p:H_1<p\le H_2\}\), \(\mathcal P_2=\{p:H_3<p\le H_4\}\), and \(S_i=\sum_{p\in\mathcal P_i}p^{-1}\). The notation \(\mathbb E_{\mathcal P_i}^{\log}\) means the probability average with weight \(1/(pS_i)\). By the classical effective reciprocal-prime estimate \(\sum_{p\le y}p^{-1}=\log\log y+M_{\mathbb P}+O(1/\log y)\),
$$
\begin{aligned}
S_1&=L/8+O(e^{-L/8}),\\
S_2&=L/2-\log 10+O(e^{-L/2}),\\
\log(aH_4)&\le (\log R)^{1/4}+\tfrac1{10}\log R
\qquad(1\le a\le H_2).
\end{aligned}
\tag{6}
$$
Indeed, the four values of \(\log\log H_i\) are \(L/8,L/4,L/2,L-\log 10\). In particular the two reciprocal masses are comparable with \(L\).

We first work with shifts translated by \(-\min_i h_i\), so that they are nonnegative and one is zero. For clarity we retain the notation \(\mathbf h\) for these shifts until the end of the proof of Theorem 1. Translation by an integer \(c\) of all shifts changes \(F_a(t)\) by at most \(2a|c|e^{-t}\). This follows by reindexing the sum on two integer intervals whose symmetric difference has at most \(2a|c|\) points. The error for \(F_{ap}(t)\) or \(F_a(t-\log p)\) in the calculation below is therefore \(O_{\mathbf h}(ap e^{-t})\) if one uses the original tuple.

Fix \(t\ge\sqrt R\). Write \(X=e^t\), \(K=\prod_{p\le2H_4}p\), and \(M=K\lfloor X/K\rfloor\). The bound \(\log K\le 2H_4\log(2H_4)=o(\sqrt R)\) gives \(M>0\) and \(M\ge X/2\) for large \(R\). Periodize \(f|_{\{1,\ldots,M\}}\) to a function \(g\) on \(\mathbb Z/M\mathbb Z\), and take \(n\) uniform on this cyclic group. For \(0\le m\le m_*=\lfloor\log_2 H_4\rfloor\), put \(D=2^m\), \(\mathcal D_m=\{p:D<p\le2D\}\), \(Y_p=n\bmod p\), \(Y_m=(Y_p)_{p\in\mathcal D_m}\), and \(Y_{<m}=(Y_0,\ldots,Y_{m-1})\). In expressions with a dyadic index \(m\), \(Y_m\) denotes a block and \(Y_p\) with prime index \(p\) denotes a single coordinate. Write \(Y_{\le m}=(Y_{<m},Y_m)\). Every prime in the full blocks divides \(K\), hence \(M\). The Chinese remainder theorem gives exact independence and uniformity of all these prime coordinates. Including primes up to the end of the last full block allows the actual windows \(\mathcal P_i\) to end at their specified real endpoints.

Take the integer \(B_*=1+2\max_i h_i\), and let \(X_m(n)=(g(n+aj))_{0\le j<B_*D}\), also defined for \(m=m_*+1\). Use natural-log entropies \(H\) and put \(I_m=I(X_m:Y_m\mid Y_{<m})\). The second half of \(X_{m+1}(n)\) is \(X_m(n+aB_*D)\). Under \(n\mapsto n+aB_*D\), the entire tuple \(Y_{\le m}\) is translated by a fixed vector in its product of residue groups. Thus for each conditioning value its fiber is mapped bijectively to the relabeled fiber. In particular \(H(X_m(n+aB_*D)\mid Y_{\le m})=H(X_m(n)\mid Y_{\le m})\). The conditional chain rule and subadditivity give, with \(A_m=H(X_m\mid Y_{<m})\),
$$
A_{m+1}\le2H(X_m\mid Y_{\le m})=2(A_m-I_m),
\qquad
\sum_{m=0}^{m_*}\frac{I_m}{2^m}
\le A_0-\frac{A_{m_*+1}}{2^{m_*+1}}
\le B_*\log 3.
\tag{7}
$$
This argument uses exact relabeling for every integer stride \(a\); the upper budget depends only on the block length at \(m=0\).

For \(p\in\mathcal D_m\) put \(J_p=I(X_m:Y_p\mid Y_{<m})\). Conditional independence before conditioning further on \(X_m\) gives \(H(Y_m\mid Y_{<m})=\sum_{p\in\mathcal D_m}H(Y_p\mid Y_{<m})\). Conditional subadditivity after conditioning on \(X_m\) gives \(H(Y_m\mid X_m,Y_{<m})\le\sum_{p\in\mathcal D_m}H(Y_p\mid X_m,Y_{<m})\). Taking differences yields
$$
\sum_{p\in\mathcal D_m}J_p\le I_m.
\tag{8}
$$
Suppose \(p\nmid a\). For \(x=(x_j)_{0\le j<B_*D}\) and \(y\bmod p\), use the test
$$
 Z_p(x,y)=\frac1D\sum_{j=0}^{D-1}
       (p\,1_{y+aj\equiv0\ ({\rm mod}\ p)}-1)
       \prod_{i=1}^k x_{j+ph_i}.
\tag{9}
$$
The last index is at most \(B_*D-1\), and the residue test can select at most one \(j\), since \(D<p\) and \(a\) is a unit modulo \(p\). Thus \(|Z_p|\le p/D+1\le3\). For each value of \(Y_{<m}\), its expectation under the product of the conditional marginals of \(X_m,Y_p\) is zero. If \(P,Q\) are the joint and product laws at that value, their contribution is at most \(6\,{\rm TV}(P,Q)\) in absolute value. Pinsker's inequality in natural logs is \({\rm TV}^2\le D_{\rm KL}(P\|Q)/2\). In the finite case it follows by coarsening to the event where \(P\ge Q\), then using that the binary relative entropy as a function of the first parameter has second derivative at least \(4\). Averaging over \(Y_{<m}\) and squaring by Jensen gives
$$
|\mathbb E Z_p(X_m,Y_p)|^2\le18J_p.
\tag{10}
$$
For each \(j\) in (9), translating \(n\mapsto n+aj\) is a permutation of the cycle and relabels \(Y_p\) by \(aj\). Consequently
$$
\mathbb E Z_p(X_m,Y_p)=
\frac1M\sum_{1\le n\le M}(p\,1_{p\mid n}-1)\prod_{i=1}^k g(n+ap h_i).
\tag{11}
$$
In particular, for either \(i=1,2\), weighted Cauchy–Schwarz gives
$$
\sum_{\substack{p\in\mathcal P_i\\p\nmid a}}\frac{|\mathbb E Z_p|}{p}
\le \sqrt{18}
\left(\sum_m\frac{\sum_{p\in\mathcal D_m}J_p}{2^m}\right)^{1/2}
\left(\sum_m\sum_{p\in\mathcal P_i\cap\mathcal D_m}\frac{2^m}{p^2}\right)^{1/2}
\ll_{\mathbf h}\sqrt{S_i}.
\tag{12}
$$
The first parenthesis uses (8) and (7), and the second is at most \(S_i^{1/2}\). This finite one-dimensional argument is the counterpart of the weighted prime-wise calculation of [HLO26, Proposition 3.5 and Remark 3.7].

We now compare (11) with the arithmetic sums. The region of wraparound in \([1,M]\) lies in a terminal interval of length \(O_{\mathbf h}(ap)\), and the omitted tail has length less than \(K\). The unweighted contribution of either region is bounded by its length up to a fixed endpoint allowance. On any interval of length \(b\), the \(p\,1_{p\mid n}\) contribution is at most \(b+p\). Replacing \(1/M\) by \(1/X\) costs \(O(K/X)\), since the unweighted mass and the \(p\)-weighted mass on \([1,M]\) are both \(M\). The total error is therefore \(O_{\mathbf h}((K+aH_4)e^{-t})\).

On the \(p\)-weighted part, set \(n=pu\); its denominator is then \(X/p\). Away from \(p\mid u+ah_j\), one has \(\mu(p(u+ah_j))=-\mu(u+ah_j)\). For each \(j\) the exceptional residue class among \(u\le X/p\) contributes at most \(1/p+p/X\) in the normalized average, and changing a product of bounded factors costs at most twice this per factor. This counts all \(k\) possible square-factor exceptions, including coincidences between their classes. Liouville satisfies the identity for every \(u+ah_j\). Because \(k\) is odd, (11) is equal to
$$
-F_a(t-\log p)-F_{ap}(t)+
 O_{\mathbf h}\!\left((K+aH_4)e^{-t}+p^{-1}+pe^{-t}\right).
\tag{13}
$$
The bound \(\sum_{p\in\mathcal P_i:p\mid a}p^{-1}\le\log a/(B_i\log B_i)\) holds with \(B_1=H_1\) and \(B_2=H_3\), since the number of such distinct prime factors is at most \(\log a/\log B_i\). For these primes use the bound \(2\) for the sum of the two correlations. By (6), (12), and (13), uniformly for \(1\le a\le H_2\) and \(t\ge\sqrt R\),
$$
\mathbb E_{p\in\mathcal P_i}^{\log}
    |F_{ap}(t)+F_a(t-\log p)|\ll_{\mathbf h} L^{-1/2}
\quad(i=1,2).
\tag{14}
$$
Indeed \(H_1^{-1}\), \(\log H_2/(H_1\log H_1)\), and \((K+H_2H_4)e^{-\sqrt R}\) are all \(O_A(L^{-A})\) for every fixed \(A>0\).

## 3. Uniform Single and Double Dilations in \(L^1(I)\)

Fix \(I=[T_0,T_0+R]\) with \(T_0\ge0\). For each prime, make the substitution \(s=t+\log p\) in the integral of the defect. With \(D_{a,p}(s)=|F_{ap}(s)+F_a(s-\log p)|\le2\), this gives
$$
\frac1R\int_I |F_{ap}(t+\log p)+F_a(t)|\,dt
=\frac1R\int_{I+\log p}D_{a,p}(s)\,ds
=\frac1R\int_I D_{a,p}(s)\,ds+O\!\left(\frac{\log H_4}{R}\right)
\tag{15}
$$
for \(p\le H_4\). The symmetric difference has length at most \(2\log p\). Averaging over \(p\in\mathcal P_i\), use (14) on \(I\cap[\sqrt R,\infty)\) and bound the contribution of \(I\cap[0,\sqrt R)\) by \(2R^{-1/2}\). The triangle inequality yields
$$
\left\|F_a(t)+
       \mathbb E_{p\in\mathcal P_i}^{\log}F_{ap}(t+\log p)\right\|_{1,I}
 \ll_{\mathbf h} L^{-1/2}+R^{-1/2}+\frac{\log H_4}{R}
 \ll_{\mathbf h} L^{-1/2}.
\tag{16}
$$
This holds for every \(I\) as above, for both prime windows, and for every admissible \(a\). Define
$$
\begin{aligned}
A(t)&=\mathbb E_{q\in\mathcal P_2}^{\log}F_q(t+\log q),\\
U(t)&=\mathbb E_{p\in\mathcal P_1}^{\log}F_p(t+\log p),\\
B(t)&=\mathbb E_{p\in\mathcal P_1}^{\log}\mathbb E_{q\in\mathcal P_2}^{\log}
        F_{pq}(t+\log p+\log q).
\end{aligned}
\tag{17}
$$
Here (16) with \(a=1\) controls \(F_1+A\) and \(F_1+U\). Applied with \(a=p\in\mathcal P_1\), \(i=2\), and \(I+\log p\), it controls \(U+B\) after averaging over \(p\). Hence
$$
F_1=-A+O_{L^1(I)}(L^{-1/2}),\qquad
F_1=B+O_{L^1(I)}(L^{-1/2}),\qquad
2F_1=B-A+O_{L^1(I)}(L^{-1/2}),
\tag{18}
$$
where the norm in the error notation is normalized by \(R\).

## 4. Whole-Block Local \(U^k\) Gowers Comparison Without Freezing Loss

Use the common cutoff \(w=L\) to apply [TT25, Theorem 1.4] directly. Put \(W=\prod_{p<w}p\) and
\(\rho(d)=\Lambda_{\mathrm{Cram\acute er},w}(d)=(W/\varphi(W))1_{(d,W)=1}\).
The strict convention \(p<w\) agrees with its Cramér model. The weight \(\rho\) is nonnegative, has period \(W\), and has total mass \(W\) in one period. In particular its count in any half-open interval differs from the interval length by \(O(W)\). The bound \(W\le\exp(L\log L)\) will suffice. Put \(\theta=\Lambda-\rho\). For \(N\) a positive integer in the range of the theorem, [TT25, Theorem 1.4] gives
$$
\|\theta\|_{U^k[N]}
\ll_k (\log\log N)^{-\gamma_k}+w^{-\gamma_k}
\qquad\bigl(2\le w\le\exp((\log N)^{1/10})\bigr).
\tag{19}
$$
All uses below have \(N\ge\lfloor H_3/2\rfloor\), so the cutoff condition holds for large \(R\). The range is sufficient because \(\log\log N\ge L/2-O(1)\). In the dyadic argument take \(D\) a positive integer with \(D\ge H_3/2\) and \(D\le H_4\), and put \(\delta_D=(\log\log D)^{-\gamma_k}+w^{-\gamma_k}\). We have \(W\ll D\) uniformly in this range.

Let \(X=e^t\) and \(\Phi_a(d)=F_{ad}(t+\log(ad))\) for \(a,d\ge1\) integers. We shall prove
$$
\sup_{D\le u\le2D}
\left|\sum_{D<d\le u}\theta(d)\Phi_a(d)\right|
\ll_{\mathbf h}D(\delta_D+X^{-1})
\qquad(a\ge1,\ X=e^t\ge1).
\tag{20}
$$
Write \(r=as+b\) uniquely with \(1\le b\le a\) and \(s\ge0\). For each \(b\), partition the \(s\)-axis into successive blocks \(s=jD+v\), \(0\le v<D\). The numerator of \(\Phi_a(d)\) sums the terms with \(r\le adX\). Keeping exactly the whole blocks leaves at most \(D\) omitted terms per \(b\), so the normalized error for this \(d\) is at most \(D/(dX)\le X^{-1}\). This contributes \(O(D/X)\) to (20), since \(\sum_{D<d\le2D}|\theta(d)|\ll D\) by Chebyshev's bound for \(\Lambda\), the period mass of \(\rho\), and \(W\ll D\). A whole block is kept precisely when
$$
d\ge \frac{(j+1)D-1+b/a}{X}.
\tag{21}
$$
For \(d\le2D\) this gives \(O(X)\) possible \(j\) for each \(b\). After the two finite sums are interchanged, (21) restricts \(d\) by a fixed lower bound for each \(b,j\).

We establish an unweighted local estimate valid for every interval \(J\subset(D,2D]\) of contiguous integers and every \(b,j\).
$$
\left|\sum_{d\in J}\theta(d)\sum_{v=0}^{D-1}
     \prod_{i=1}^k f\bigl(b+a(jD+v+h_i d)\bigr)\right|
\ll_{\mathbf h}D^2\delta_D.
\tag{22}
$$
Take a prime \(Q\asymp_{\mathbf h}D\) larger than \(4(k+2)(1+\max_i h_i)D\), using Bertrand's postulate. Work on \(G=\mathbb Z/Q\mathbb Z\). Each integer range of \(v+h_i d\) injects into \(G\). On that range assign the factor \(z\mapsto f(b+a(jD+z))\) and extend it as a \(1\)-bounded function \(\phi_i\) on \(G\). For the zero shift choose \(\phi_i\) supported on \(0,\ldots,D-1\). Denote the zero extension of \(\theta1_J\) on \(G\) by \(T\). Then the sum in (22), divided by \(Q^2\), equals \(\mathbb E_{v,d\in G}T(d)\prod_i\phi_i(v+h_i d)\). The map
$$
(x_1,\ldots,x_k)\longmapsto
(d,v)=\left(\sum_i x_i,-\sum_i h_i x_i\right)
\tag{23}
$$
is a surjective homomorphism, since two shifts differ by a unit modulo \(Q\). Its fibers therefore have equal size. Each \(\phi_i\) now omits coordinate \(x_i\). Apply Cauchy–Schwarz first in all coordinates except \(x_1\) to remove \(\phi_1\) and duplicate the \(x_1\) sum. At step \(i\), all \(2^{i-1}\) inherited versions of the \(i\)-th factor omit \(x_i\) and have modulus at most one. Cauchy–Schwarz in the other coordinates, including duplicated coordinates, removes their product and duplicates \(x_i\), assigning conjugation to the second copy. Iterating produces the bound
$$
\left|\mathbb E_{v,d\in G}T(d)\prod_i\phi_i(v+h_i d)\right|^{2^k}
\le
\mathbb E_{\mathbf x^0,\mathbf x^1\in G^k}
 \prod_{\omega\in\{0,1\}^k}\mathcal C^{|\omega|}
   T\!\left(\sum_i x_i^{\omega_i}\right)
=\|T\|_{U^k(G)}^{2^k},
\tag{24}
$$
where \(\mathcal C\) is conjugation. The last equality holds because \(\sum_i x_i^0\) and \(x_i^1-x_i^0\) for \(1\le i\le k\) are jointly independent and uniform. This argument requires a bound on the \(\phi_i\), while \(T\) may be unbounded.

If \(J=(\ell,u]\cap\mathbb Z\) with integers \(D\le\ell\le u\le2D\), write \(T=\theta1_{[1,u]}-\theta1_{[1,\ell]}\) as a difference of zero extensions. For \(D\le N\le2D\), the ambient \(U^k(G)\) norm of \(\theta1_{[1,N]}\) is \(\|1_{[1,N]}\|_{U^k(G)}\|\theta\|_{U^k[N]}\) and hence at most the interval norm. To see independence of the chosen large ambient group, represent each occupied vertex of a supported cyclic cube by its integer in \([1,N]\). On every two-dimensional face the alternating sum of occupied representatives is a multiple of \(Q\) of modulus at most \(2(N-1)\), so it is zero. These equalities characterize integer cubes by their base point and edges. Thus the numerator and the interval-indicator denominator count the same integer cube configurations in any sufficiently large cyclic group. The triangle inequality for \(U^k(G)\) and (19) give \(\|T\|_{U^k(G)}\ll_k\delta_D\), proving (22) via (24).

For fixed \(b,j\), intersect the lower cutoff in (21) and the upper cutoff \(u\) in (20) with \((D,2D]\). All prefixes of this intersection satisfy (22). Discrete partial summation against \(1/d\), whose endpoint value plus total variation on \([D,2D]\) is \(O(1/D)\), gives a contribution \(O_{\mathbf h}(D\delta_D)\) per whole block before division by \(aX\). Summing over \(a\) residues and \(O(X)\) blocks per residue and including the omitted terms proves (20). The normalization cancels the whole block count. The period \(W\) was used only to bound absolute mass, with no decomposition into classes modulo \(W\).

A second partial summation, now against \(1/(d\log d)\), bounds the contribution on every subinterval of \((D,2D]\) by
$$
\left|\sum_{d\in J}\frac{\theta(d)}{d\log d}\Phi_a(d)\right|
\ll_{\mathbf h}\frac{\delta_D+e^{-t}}{\log D}.
\tag{25}
$$
To apply this to \((H_3,H_4]\), partition it by the complete dyadic grid and truncate its first and last blocks. The sum of \(1/\log D\) over the grid is \(O(1+\log\log H_4-\log\log H_3)=O(L)\), by the harmonic-sum estimate on the dyadic indices. All \(\delta_D\ll_k L^{-\gamma_k}\).

For comparison, a frozen cutoff divides \((D,2D]\) into \(O(\vartheta^{-1})\) intervals of length at most \(\vartheta D+1\), where \(D^{-1}\le\vartheta\le1\). Freeze both the upper cutoff and its normalizer at a reference \(d_0\) within each interval, keeping \(d\) in the shifted factors. Replacing \(\Phi_a(d)\) in this way costs \(O(\vartheta+1/(aDX))\) per \(d\), by comparing the two sums and denominators. The total error after normalizing by \(D\) is \(O(\vartheta+X^{-1})\) by the absolute-mass bound. With the frozen cutoff, discarding the final incomplete block costs \(O(X^{-1})\) after normalization across all intervals. Each interval separately costs \(O_{\mathbf h}(D\delta_D)\) before normalization, by (22) and the \(O(aX)\) block count divided by \(ad_0X\). Thus this version gives \(O_{\mathbf h}(\vartheta+\delta_D/\vartheta+X^{-1})\) for a normalized local mean. The exact threshold (21) gives (20) with the full \(\delta_D\) exponent.

## 5. Endpoint Truncation, Cramér Rough-Number Second Moment, and Proof of Theorem 1

Put \(A_\rho(t)=S_2^{-1}\sum_{H_3<d\le H_4}\rho(d)\Phi_1(d)/(d\log d)\) and
\(B_\rho(t)=S_2^{-1}\mathbb E_{p\in\mathcal P_1}^{\log}\sum_{H_3<d\le H_4}\rho(d)\Phi_p(d)/(d\log d)\).
The corresponding expressions with prime-supported \(\Lambda\) are exactly \(A(t)\) and \(B(t)\). The contribution of proper prime powers in a shell \((D,2D]\) is \(O(D^{-1/2}\log D)\) before division by \(S_2\). Indeed, the number of prime powers with exponent at least two is \(O(D^{1/2}\log D)\) there, and \((\log p)/(d\log d)\le 1/D\). Summing these errors on the dyadic grid gives \(O(H_3^{-1/2}\log H_3/S_2)\). By (25) and (6), uniformly for \(t\ge\sqrt R\),
$$
|A(t)-A_\rho(t)|+|B(t)-B_\rho(t)|\ll_{\mathbf h}L^{-\gamma_k}.
\tag{26}
$$
In the double average all \(\Phi_p\) refer to the same \(\rho\) and the same normalizer \(S_2\).

We record a weighted count for real \(1<U<V\) and positive integers \(q\) coprime to \(W\). The substitution \(v=qd\) and the identity \(\rho(qd)=\rho(d)\) give \(\sum_{U<v\le y,\ q\mid v}\rho(v)=(y-U)/q+O(W)\) uniformly in \(y\ge U\), by taking complete periods plus the two end pieces. Integrating by parts against \(1/(v\log v)\) gives
$$
\sum_{\substack{U<v\le V\\q\mid v}}\frac{\rho(v)}{v\log v}
=\frac{\log\log V-\log\log U}{q}
 +O\!\left(\frac{W}{U\log U}\right).
\tag{27}
$$
Here the boundary contribution and the integral of the absolute derivative are each bounded by \(O(W/(U\log U))\). Write \(T=\sum_{H_3<v\le H_4}\rho(v)/(v\log v)\) for the total rough mass. By (27) with \(q=1\) and (6),
$$
T=L/2-\log 10+O(W/(H_3\log H_3)),\qquad
T/S_2=1+O\!\left(\frac{W/(H_3\log H_3)+1/\log H_3}{L}\right).
\tag{28}
$$

For \(p\in\mathcal P_1\) let \(\alpha=e^{-L/4}\), so \(\log p/\log H_3\le\alpha\). For \(i=3,4\) each endpoint interval \((H_i/p,H_i]\) has \(\rho(d)/(d\log d)\)-mass
$$
\begin{aligned}
\log\!\left(\frac{\log H_i}{\log H_i-\log p}\right)
 + O\!\left(\frac{Wp}{H_i\log(H_i/p)}\right)
&\ll \alpha+\frac{W H_2}{H_3\log(H_3/H_2)}\\
&\ll \alpha .
\end{aligned}
\tag{29}
$$
The first line uses (27) with \(q=1\) and \(\log H_i\ge\log H_3\). The second follows from \(\log W\le L\log L\), \(\log H_2=e^{L/4}\), and \(\log H_3=e^{L/2}\). This yields \(O(e^{-L/4}/L)\) per endpoint after division by \(S_2\). Moreover \(pH_3<H_4\) for sufficiently large \(R\), as \(e^{L/4}+e^{L/2}<e^L/10\).

Set \(v=pd\) in \(B_\rho\). Since \(p>w\), \(\rho(v/p)=\rho(v)\) on multiples of \(p\). The factor \(p\) from \(1/d=p/v\) cancels \(1/p\) in the prime average. The range becomes \((pH_3,pH_4]\). Moving it to \((H_3,H_4]\), with the weight \(1/\log(v/p)\) still in place, removes or adds precisely the endpoint pieces in (29) when expressed in the variable \(d\). Summing their absolute contributions with probability weights \(1/(pS_1)\) costs \(O(\alpha/L)\). On the new range the logarithmic factor changes by relative \(O(\alpha)\), since
$$
\frac{1}{\log(v/p)}=\frac{1}{\log v}
 \left(1+O\!\left(\frac{\log p}{\log H_3}\right)\right)
\quad(H_3<v\le H_4).
\tag{30}
$$
For this replacement the original positive total weight is \(T/S_2\) at \(\Phi=1\), and the endpoint step changes it by \(O(\alpha/L)\). It is therefore \(O(1)\), and (30) contributes \(O(\alpha)\) after normalization. Using \(\Phi_p(d)=\Phi_1(pd)\), we have obtained
$$
B_\rho(t)=\frac1{S_2}\sum_{H_3<v\le H_4}
\frac{\rho(v)}{v\log v}\Phi_1(v)G(v)+O(\alpha),
\qquad
G(v)=\frac1{S_1}\sum_{p\in\mathcal P_1}1_{p\mid v}.
\tag{31}
$$

Let \(\nu\) be the probability measure \(\rho(v)/(T v\log v)\) on this range. For \(q=1\), a prime in \(\mathcal P_1\), or a product of two distinct such primes, \((q,W)=1\). From (27) and (28), writing \(E_*=W/(T H_3\log H_3)\), we have
$$
\mathbb E_\nu1_{q\mid v}=\frac1q+O(E_*).
\tag{32}
$$
For every fixed \(A>0\),
$$
H_2^2W/H_3
\le\exp\!\left(2e^{L/4}+L\log L-e^{L/2}\right)\ll_A L^{-A}.
\tag{33}
$$
Let \(N_1=\#\mathcal P_1\le H_2\). Applying (32) to a single prime and then to pairs of distinct primes, while using \(1_{p\mid v}^2=1_{p\mid v}\) on the diagonal, gives
$$
\begin{aligned}
\mathbb E_\nu G&=1+O(N_1E_*/S_1),\\
\mathbb E_\nu G^2&=1+
  \frac{\sum_{p\in\mathcal P_1}(p^{-1}-p^{-2})}{S_1^2}
  +O(N_1^2 E_*/S_1^2),\\
\mathbb E_\nu(G-1)^2&\ll L^{-1}.
\end{aligned}
\tag{34}
$$
In the last line the diagonal is at most \(S_1^{-1}\) and both errors are \(O_A(L^{-A})\) by (33). In particular \(\mathbb E_\nu G=1+o(L^{-1})\). Since \(|\Phi_1|\le1\), (31), (28), and Cauchy–Schwarz now give \(|A_\rho(t)-B_\rho(t)|\ll L^{-1/2}+\alpha\). It follows from (26) that
$$
|A(t)-B(t)|\ll_{\mathbf h} L^{-1/2}+L^{-\gamma_k}\qquad(t\ge\sqrt R).
\tag{35}
$$

Finally, on \(I\cap[0,\sqrt R)\), use \(|A-B|\le2\) at a cost \(O(R^{-1/2})\) in the normalized norm. Combining (35) with (18) proves (2) for the translated shifts. The cost of undoing the translation in \(F_1\) is \(O_{\mathbf h}\bigl(R^{-1}\int_I e^{-t}\,dt\bigr)=O_{\mathbf h}(R^{-1})\) uniformly in the starting point. Markov's inequality on \(I=[0,\log X]\) and \(dt=dX'/X'\) give the claimed triply logarithmic bad-scale saving.

## 6. Dyadic Bad-Scale Counting and One-Sided Drift Equivalence

Let \(P(n)=\prod_i f(n+h_i)\), so \(|P(n)|\le1\). For \(u\ge0\) and \(e^t=x\), splitting the sum at \(x\) gives
$$
\begin{aligned}
 |F_1(t+u)-F_1(t)|
 &\le (1-e^{-u})|F_1(t)|
 +\frac{\lfloor x e^u\rfloor-\lfloor x\rfloor}{xe^u}\\
 &\le 2(1-e^{-u})+e^{-t-u}.
\end{aligned}
\tag{36}
$$
If \(x\) is an integer, the floor difference is at most \(x(e^u-1)\). Thus for \(t_j=j\log2\) with \(j\ge0\) the bound improves to
$$
|F_1(t_j+u)-F_1(t_j)|\le2(1-e^{-u})\le2u.
\tag{37}
$$
If \(|F_1(t_j)|>\varepsilon\), then \(|F_1(t_j+u)|>\varepsilon/2\) for \(0\le u\le\varepsilon/4\). These forward intervals are pairwise disjoint, since \(\varepsilon/4<\log2\). For \(J_0\le j<J_0+J\) they lie in \([J_0\log2,(J_0+J)\log2]\). The integral of \(|F_1|\) over that window is at least \(\varepsilon^2/8\) times the number of bad points. Apply (2) with \(R=J\log2\), and use \(\log\log(J\log2)\asymp\log\log J\) for large \(J\). Enlarging the implied constant covers the remaining \(J\ge3\) by the bound \(J\); the same trivial bound covers \(J=1,2\) if the rate is written with \(\log\log(e^e+J)\). This proves (3).

For Theorem 2 we need the good-point statement on an arbitrary phase of the doubling lattice. Fix \(0<\varepsilon<1\), set \(\tau=\log2\), and take \(s\) large enough that \(e^{-s}\le\varepsilon/4\). If all \(N\) values \(s+j\tau\), \(0\le j<N\), have \(|F_1(s+j\tau)|>\varepsilon\), then by (36) each of their right intervals of length \(\varepsilon/8\) contributes at least \(\varepsilon^2/16\) to the integral. The mean on \([s,s+N\tau]\) would be at least \(\varepsilon^2/(16\tau)\). By (2) this is impossible once \(N=N(\mathbf h,\varepsilon)\) is fixed sufficiently large, uniformly in \(s\). In particular, for every sufficiently large \(t\), there exist \(j_+,j_-\in\{0,\ldots,N-1\}\) with
$$
 |F_1(t+j_+\tau)|\le\varepsilon,\qquad
 |F_1(t-j_-\tau)|\le\varepsilon.
\tag{38}
$$
For the second use of the good-point statement take \(s=t-(N-1)\tau\). The forward and backward statements hold for sufficiently large real \(t\), uniformly in its dyadic phase.

If \(\limsup_{X\to\infty}\Delta_{k,\mathbf h}(X)\le0\), then \(F_1(v+\tau)-F_1(v)\le\varepsilon/N\) at all sufficiently large \(v\). For sufficiently large \(t\), telescope from the backward point in (38) to \(t\) and from \(t\) to the forward point. This gives
$$
-\varepsilon-j_+\varepsilon/N
 \le F_1(t)\le
 \varepsilon+j_-\varepsilon/N.
\tag{39}
$$
Thus \(\limsup_{t\to\infty}|F_1(t)|\le2\varepsilon\), and then \(F_1(t)\to0\).

For the lower drift inequality in (4), apply the same argument to \(-F_1\), whose absolute-window bounds are identical and whose doubling increment has nonpositive limsup. Conversely \(F_1(t)\to0\) gives \(F_1(t+\tau)-F_1(t)\to0\), hence both inequalities in (4). This yields full real-scale convergence under either one-sided hypothesis.

## 7. Arbitrary Odd Orders, Repeated Shifts, and Comparison with Known Quantitative Results

**Corollary 2.1 (Repeated shifts).** Theorem 1, Corollary 1.1, and Theorem 2 hold for every tuple \(\mathbf h\in\mathbb Z^k\), with repetitions permitted, for each fixed odd \(k\ge3\).

**Proof.** After translating the minimum shift to zero, group the factors with equal shifts. A group of multiplicity \(m\) contributes \(f^m\). At odd multiplicity this is \(f\). At even multiplicity the Möbius factor is \(\mu^2\), and the Liouville factor is \(\mathbf 1_{x>0}\) under the zero extension. The entropy and dilation arguments still count the original total multiplicity, so the product has the same odd dilation sign, with the same union bound for the Möbius exceptions.

In the whole-block comparison, the actual zero-shift factor enforces \(0\le v<D\) by its support. If there are at least two distinct shifts, the map in (23) is onto, and one may pad the grouped factors with constants to keep \(k\) factors in (24). If all shifts coincide, retain the actual zero-shift factor with that support and add an identically one factor at shift \(1\). Use constant factors for any remaining slots. The shifts \(0\) and \(1\) make (23) onto, and the block restriction still comes from the actual factor. In either case (19) at order \(k\) gives the original exponent. The dyadic counting and drift arguments then apply to the resulting window estimate. \(\square\)

**Signed averages and exceptional scales.** For \(X\ge1\), term-by-term integration of the finite sum gives
$$
\sum_{n\le X}\frac{P(n)}{n}
=\int_0^{\log X} F_1(t)\,dt+F_1(\log X).
\tag{40}
$$
Indeed the contribution of \(n\le X\) to the integral is \(P(n)(1/n-1/X)\). Thus (2) implies the triply logarithmic signed estimate discussed in [TT25, (1.7)] and yields an effective rate for the fixed-tolerance exceptional scale measure of the kind treated qualitatively by [TT19, Corollary 1.8(i)]. The drift argument uses only the qualitative uniform-window conclusion and (36). In particular, the criterion also follows by combining the qualitative fixed-tolerance conclusion of [TT19] with the bounded-summand argument. Its quantitative antecedent here is the explicit window rate. [TT18, Remark 1.3] already records the signed logarithmic mean for products of Möbius powers with odd total multiplicity. For distinct shifts, [TT19, Corollary 1.14] allows any number of Liouville factors to be replaced by Möbius, including all of them. Its common exceptional set has ordinary logarithmic density zero. The fixed-tolerance logarithmic Banach density statement used here is [TT19, Corollary 1.8(i)].

For a comparison at order two, [TT26, Remarks 3.2, item (iii)] gives a bound \(O((\log N)^{-c})\) for the unweighted correlation of \(\lambda(a_1n+b_1)\) and \(\lambda(a_2n+b_2)\) when \(a_1,a_2,b_1,b_2\) are positive integers at most \((\log N)^c\) and \(a_1b_2\ne a_2b_1\). Its exceptional set \(\mathcal E\) of real scales satisfies
$$
\frac{1}{\log X}\int_{[1,X]\cap\mathcal E}\frac{dt}{t}
 \ll(\log X)^{-c}.
$$
Here item (iii) is the third bullet of those remarks.

 [HLO26] permits the two sides of its rectangles to grow independently in its qualitative setting. Its weighted prime-wise entropy estimates supply the closest antecedent for (12).

**The \(U^3\) inverse input.** [TT25, Remark 6.4] identifies [GT08] as a replacement for the bounded-function inverse step of [TT25, Theorem 6.2] at \(k=3\). The single global nilsequence test of [GT08, Theorem 12.9 in print] guarantees a correlation of scale \(\exp(-\eta^{-O(1)})\) when the \(U^3\) norm is at least \(\eta\). To meet the polynomial-correlation hypothesis of [TT25, Theorem 8.1], use the local inverse theorem and average the bounded tests before transferring.

Let \(G=\mathbb Z/Q'\mathbb Z\) have odd prime order, let \(g\) be \(1\)-bounded with \(\|g\|_{U^3(G)}\ge\eta\), and put \(e(u)=e^{2\pi i u}\). By [GT08, Theorem 2.7(i)] there is a regular Bohr set \(B=B(S,\rho)\) with \(d=|S|\ll\eta^{-O(1)}\), \(\rho\gg\eta^{O(1)}\), and locally quadratic phases \(\phi_y\) on \(B\). Choose unit scalars \(\ell_y\) so that the individual local correlations are nonnegative. For some absolute \(C>0\) this yields
$$
\mathbb E_{y\in G}\mathbb E_{u\in B}
 \ell_y g(y+u)e(-\phi_y(u))\gg\eta^C .
$$
If there are no nontrivial characters in \(S\), use the corresponding global quadratic phases on \(G\), realized on a filtered circle, and their average. In the other case take \(B^-=B(S,(1-\epsilon_B)\rho)\), where \(\epsilon_B\) is a small constant times a sufficiently large power of \(\eta\), so \(d\epsilon_B\) is small compared with \(\eta^C\). Choose a proper progression \(P\subset B(S,\epsilon_B\rho/2)\) containing \(B(S,\rho_0)\), with \(\rho_0\ge\exp(-\eta^{-O(1)})\), by [GT08, Corollary 10.6]. Let \(\chi\) be a smooth function between zero and one, supported in \((-\rho_0,\rho_0)\) and equal to one on \([-\rho_0/2,\rho_0/2]\), with derivative \(O(1/\rho_0)\). Use
$$
K(z)=\prod_{\xi\in S}\chi(\{\xi(z)\})^{1+4d},\qquad
\beta=\mathbb E_{z\in G}K(z)
 \ge\frac{|B(S,\rho_0/2)|}{|G|}
 \ge(\rho_0/2)^d.
$$
The last bound is [GT08, Lemma 8.1], so \(\beta^{-1}\le\exp(\eta^{-O(1)})\).

For \(b\in B^-\), [GT08, Proposition 10.10 in print] represents \(\phi_y(b+z)-\phi_y(b)\) on \(P\) by a bracket quadratic \(q_{y,b}(z)\) with frequencies in \(S\). Set \(A_{y,b}(z)=K(z)e(-q_{y,b}(z))\), \(c_{y,b}=\ell_y e(-\phi_y(b))\), and form the normalized test
$$
\Psi(x)=\beta^{-1}\mathbb E_{y\in G}\mathbb E_{b\in B^-}
     c_{y,b} A_{y,b}(x-y-b).
$$
The average of \(K(x-y-b)\) over \(y\) is \(\beta\) for each \(x,b\), giving \(|\Psi(x)|\le1\). Expanding \(\mathbb E_x g(x)\Psi(x)\) gives the \(K(z)/\beta\)-weighted average in \(z\) of the local correlations over \(b+z\). For \(K(z)>0\), \(B^-+z\subset B\); regularity gives total variation \(O(d\epsilon_B)\) between uniform measure on \(B^-+z\) and uniform measure on \(B\). The normalized test therefore retains correlation \(\gg\eta^C\).

The cutoff power distributes among the linear and quadratic factors in [GT08, Lemma 12.11 in print]. Its constructions realize the complete scalar test \(A_{y,b}\) as a two-step nilsequence, using torus and Heisenberg factors and degree-two polynomial circle orbits for pure quadratic phases. The full scalar test is \(Q'\)-periodic because its bracket frequencies are characters of \(G\). This periodicity assertion concerns the full scalar test. The underlying nilorbit and the individual factors are allowed to be aperiodic. The dimension is \(\eta^{-O(1)}\), and the complexity and Lipschitz norms, including the cutoff loss, are at most \(\exp(\eta^{-O(1)})\). The total absolute coefficient mass in \(\Psi\) is at most \(\beta^{-1}\). Translates and conjugates preserve these bounds. Taking the tests at all thresholds at least \(\eta\) gives the nested class needed in [TT25, Theorem 8.1].

At order three, with \(0<\delta\le1/2\), the transference theorem requires a nonnegative majorant \(\nu\) with \(|f|\le\nu\), \(\|f\|_{U^3(G)}\ge\delta\), and \(\|\nu-1\|_{U^6(G)}\le\delta^{C_0}\) for sufficiently large absolute \(C_0\). For \(W_{\rm tr}=\prod_{p<(\log N)^\epsilon}p\), fix an integer \(1\le b\le W_{\rm tr}\) with \((b,W_{\rm tr})=1\) and set \(M=\lfloor(N-b)/W_{\rm tr}\rfloor\). By [TT25, (8.11) and Proposition 8.4], the weight \(\frac{\varphi(W_{\rm tr})}{W_{\rm tr}}(\Lambda-\Lambda_{\mathrm{Siegel}})(W_{\rm tr}m+b)\) is bounded in modulus by \(C\nu\) on \([M]\), with \(\|\nu-1\|_{U^6[M]}\ll(\log N)^{-c_\epsilon}\). Divide the weight by \(C\) and extend it by zero and \(\nu\) by one to a prime cyclic group of size comparable to \(M\), large enough for the interval cubes. The interval-to-cyclic normalization costs a bounded factor, so the \(U^6\) condition holds at \(\delta=(\log\log N)^{-c}\) for fixed \(c>0\) and large \(N\). The transference conclusion tests against a product of seven bounded tests. Expanding their representations adds dimensions and multiplies absolute coefficient masses, retaining the same types of bounds.

For the prime term, [TT25, Theorem 2.7, equation (2.13)] estimates
$$
\frac1N\left|\sum_{n\in P}(\Lambda-\Lambda_{\mathrm{Siegel}})(n)
 J(g_0(n)\Gamma)\right|
 \ll_\epsilon \exp\!\left(-(\log N)^{1/10-\epsilon}\right)
$$
for every arithmetic progression \(P\subset[N]\), normalized by \(N\). Here the phase is a polynomial nilorbit of the stated degree. The theorem allows dimension at most \((\log\log N)^{c_1(\epsilon)}\), complexity at most \(\exp((\log N)^{c_1(\epsilon)})\), and a \(1\)-bounded observable \(J\) of Lipschitz norm at most \(\exp((\log N)^{1/10-\epsilon})\). Its Möbius version is equation (2.12). For the transferred prime test use \(P=\{W_{\rm tr}m+b:1\le m\le M\}\) and reparametrize the polynomial orbit by \(m=(n-b)/W_{\rm tr}\) on this progression. This uses the ordinary affine substitution in the polynomial exponents in the connected simply connected nilpotent group. The factor for the normalized tricked average is \(\varphi(W_{\rm tr})N/(W_{\rm tr}M)\ll W_{\rm tr}\). Taking \(\epsilon\) small and the inverse threshold a sufficiently small negative power of \(\log\log N\) keeps this factor, the complexity, and the coefficient mass within the orthogonality saving. This discussion explains the third-order alternative. The proof of Theorem 1 above directly invokes [TT25, Theorem 1.4] in (19).

**The exponent one-half via Leng's estimates.** The dimension threshold in the preceding discussion belongs to the route described in [TT25, Remark 6.4]. That remark identifies raising the allowable dimension in Theorem 2.7 from \((\log\log N)^{c_1}\) to \((\log N)^{c_1}\) as the requirement for the proposed singly logarithmic improvement along that route. In the published paper, [TT25, p. 1333, footnote 5] attributes the effective \(U^3\) improvement of the Siegel-corrected estimates in Theorem 2.6 to Leng's different use of quadratic inverse theory [Len23]. The proof of Theorem 1 in this article uses the published estimate (19) and the common cutoff \(w=L\) chosen here. Its bound from [Section 5](#5-endpoint-truncation-cramér-rough-number-second-moment-and-proof-of-theorem-1) is doubly logarithmic in \(R\), hence triply logarithmic in \(X\) at \(R=\log X\). The restriction to \(w=L\), with its \(w^{-\gamma_k}\) term, is a parameter choice of that proof.

A separate refinement uses [Len24, Theorem 7], which gives, for any fixed \(k\ge2\), the effective bound
$$
\|\Lambda-\Lambda_{\mathrm{Siegel}}\|_{U^k[N]}
 \ll_k \exp\!\left(-(\log N)^{\kappa_k}\right)
$$
with some \(\kappa_k>0\). At the common model cutoff \(Q=\exp((\log N)^{1/10})\), the triangle inequality splits \(\Lambda-\Lambda_{\mathrm{Cram\acute{e}r},w}\) into the Leng difference, the Siegel correction to the Cramér model at \(Q\), and the difference of the Cramér models at \(Q\) and \(w\). Apply [TT25, Theorem 2.5, equation (2.9)] to the second term and [TT25, Proposition 1.2] to the third. The \(Q\)-saving is smaller than any fixed negative power of \(\log N\). There is therefore an effective \(\sigma_k>0\) such that
$$
\|\Lambda-\Lambda_{\mathrm{Cram\acute{e}r},w}\|_{U^k[N]}
 \ll_k (\log N)^{-\sigma_k}+w^{-\sigma_k}
 \qquad(2\le w\le Q).
$$

For this refinement choose \(w=e^{L/16}\). For every prefix in the whole-block argument, \(N\ge\lfloor H_3/2\rfloor\), so \(\log N\gg e^{L/2}\) and \(\log Q\gg e^{L/20}\). Thus \(w\le Q\), and the new block error is \(O_k(e^{-\sigma_k L/16})\). The estimate \(w<H_1\) ensures \((p,W)=1\) on \(\mathcal P_1\). Also,
$$
\begin{aligned}
\log W &\le w\log w=O(Le^{L/16})=o(\log H_3),\\
\log(H_2^2W/H_3) &=2e^{L/4}+O(Le^{L/16})-e^{L/2}
                     \le-\tfrac12 e^{L/2}
\end{aligned}
$$
for large \(R\). In particular \(W\ll D\) on every block. The period errors in (28), (29), and (32) are still negligible, including the shift by \(H_2\) at the endpoints and the \(H_2^2\) possible terms in the second moment. The normalized endpoint error remains \(O(e^{-L/4})\), and the variance in (34) remains \(O(L^{-1})\).

The argument consequently gives \(O_{\mathbf h}(L^{-1/2})\) for the same uniform window mean in every fixed odd order, including the repeated shifts of Corollary 2.1. The dyadic counting argument gives \(O_{\mathbf h}(\varepsilon^{-2}J(\log\log J)^{-1/2})\). The exponent \(1/2\) comes from the quadratic entropy and variance estimates. This separate refinement uses Leng's version-pinned preprint. Theorem 1 and its proof above retain [TT25, Theorem 1.4] as the sole higher-order prime-uniformity input.

## Appendix A. Lean 4.36.0 Finite-Core Certificate

The compiled main module `lean/FareyGoldbach/QuantitativeOddChowlaScales.lean` has 2,345 lines, 148 explicitly authored public top-level declarations, and 113 public theorems.

Its companion `lean/tests/RouteP27Audit.lean` has 189 lines. In the recorded validation the main module built successfully, the audit compiled with `--trust=0`, and `leanchecker` accepted both modules.

The count excludes generated constants such as constructors, recursors, and projections, so the explicitly authored `ChowlaWeight` declaration counts once.

The audit locks the structural type fingerprints of all 148 declarations and runs `#check` and `#print axioms` for each of the 113 theorems. The checked transitive axiom dependencies are among `propext`, `Classical.choice`, and `Quot.sound`.

| Lean section | Inclusive lines | Representative public declarations |
| --- | ---: | --- |
| `MobiusDilation` | 16–171 | `moebius_odd_dilation`, `square_factor_exception_card_le`, `opposite_dilation_integral` |
| `LocalGowers` | 179–762 | `sum_completeBlocks_swap`, `localGowers_abel_identity`, `abs_cyclic_linear_forms_le_of_gowers`, `supported_cube_vertex_no_wrap` |
| `BadScalesAndDrift` | 768–1308 | `uniformGood_of_uniformWindowSmall`, `normalized_full_scale_drift_iff`, `dyadic_bad_card_of_window_bound` |
| `FiniteEntropyCRT` | 1313–1898 | `finiteResidueVector_translate`, `finiteEntropy_stride_split`, `finiteEntropy_telescope_bound`, `finiteCRT_pair_uniform`, `finiteConditionalPinsker`, `finitePrimeBudget_weighted` |
| `RoughMoments` | 1905–2139 | `cramerWeight_interval_error`, `rough_second_moment_expansion`, `rough_variance_le` |
| `ParametersAndMain` | 2146–2274 | `JEMSPrimeUniformity`, `ClassicalMertensEstimate`, `reciprocal_prime_window_error`, `quantitative_window_of_estimated_defects` |
| `ArithmeticChowla` | 2276–2343 | `bad_dyadic_scales_count`, `full_chowla_iff_one_sided_drift` |

The kernel-checked components cover the finite stride entropy calculation, CRT relabeling and the pair-uniformity law, the conditional Pinsker inequality for a bounded observable, and the quadratic weighted Cauchy–Schwarz budget. They also cover the whole-block decomposition, the finite-field cyclic linear-forms estimate including order three, the vertexwise no-wrap identity, and finite Abel summation. The periodic rough-number count and the second-moment expansion yield the stated variance bound under the single- and pair-probability estimates. The formal derivations contain no admitted proofs.

The scope of the certificate is the finite and conditional part of Theorem 1. The declaration `quantitative_window_of_estimated_defects` proves the window estimate given bounds for the single-dilation, double-dilation, and comparison defects. The declaration `bad_dyadic_scales_count` assumes the quantitative continuous-window estimate, and `full_chowla_iff_one_sided_drift` assumes `UniformWindowSmall`. The passage from the finite CRT/Pinsker bounds to the arithmetic dilation estimate (14) remains in the analytic proof. The application of [TT25, Theorem 1.4] and the rough-number moments to the arithmetic window comparison (35) also remains in the analytic proof. The complete Theorem 1 therefore has no end-to-end Lean theorem in this development.

For comparison with the Python test in [Appendix B](#appendix-b-reproducible-in-memory-python-sanity-check), let \(X'_m(n)=X_m(n+aB_*2^m)\). The exact split behind (7) is
$$
\frac{A_m}{2^m}-\frac{A_{m+1}}{2^{m+1}}
=\frac{I_m}{2^m}
 +\frac{I(X_m:X'_m\mid Y_{\le m})}{2^{m+1}}.
\tag{41}
$$
The conditional entropy of \(X_{m+1}\) is that of the pair \((X_m,X'_m)\). The two marginal conditional entropies are both \(A_m-I_m\) by translation and relabeling, giving (41).

- Main source SHA-256 `ab8086fe3794755aacd253dfb45e82eb30e7b8b809ddaa167d144a4d5206329c`.
- Audit source SHA-256 `0580bbb05caf5bcae8bc47aa907b9a66c1b215aab5529e905b76b1ba7e10aedc`.
- Signature manifest SHA-256 `8d257a77c05d548538d4415636ec2dd5c3132b44f423505d46cdd2c050c622b4`. To reproduce it, take lines 14–161 of `RouteP27Audit.lean`, preserve the original indentation and punctuation, join the lines with LF and no terminal newline, and hash the UTF-8 bytes.

The toolchain and dependency manifest pin Lean and mathlib to version 4.36.0, with mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The recorded Lake run reported local modifications in cached dependency checkouts, including mathlib, under `lean/.lake/packages`. The manifest revision records the dependency pin, and the validation described above refers to the previously verified local build.

## Appendix B. Reproducible In-Memory Python Sanity Check

The calculation uses only the Python standard library and keeps its arrays and histograms in memory. For shifts \((0,1,2)\), it evaluates all \(C_3(2^j)\) with \(0\le j\le19\), all corresponding doubling increments with \(0\le j\le18\), and \(C_3(10^6)\) for both functions. The arrays are independently checked up to \(10^6+2\). The numerical sign changes only describe this finite sample.

The entropy test has modulus \(30030\) and verifies the exact CRT relabeling by comparing joint frequency tables. To check (41), it expresses conditional entropies as finite integer linear combinations of \(\log c\) divided by the modulus, where \(c\) ranges over positive cell counts. It checks the telescoping identity on the integer coefficient vectors after clearing the common dyadic factor. The floating-point entropies are reported only after this exact check. The parameter test uses 60-digit decimal arithmetic and stores \(u_i=\log H_i\), which avoids constructing the double exponentials. It checks the ordering, the two differences in \(\log\log H_i\), the endpoint ratio, the shifted upper endpoint ordering, and the signs of the wraparound and second-moment exponent bounds.

| \(j\) or \(X\) | \(C_3\) for \(\mu\) | \(\Delta_3\) for \(\mu\) | \(C_3\) for \(\lambda\) | \(\Delta_3\) for \(\lambda\) |
| --- | ---: | ---: | ---: | ---: |
| \(j=10\) | \(7/1024\) | \(7/2048\) | \(7/128\) | \(1/512\) |
| \(j=12\) | \(-3/4096\) | \(5/4096\) | \(27/1024\) | \(-67/4096\) |
| \(j=14\) | \(-3/2048\) | \(-3/4096\) | \(59/4096\) | \(-43/4096\) |
| \(j=16\) | \(-181/65536\) | \(119/65536\) | \(-15/8192\) | \(277/65536\) |
| \(j=18\) | \(13/65536\) | \(-119/524288\) | \(51/131072\) | \(7/262144\) |
| \(j=19\) | \(-15/524288\) | — | \(109/262144\) | — |
| \(X=10^6\) | \(-19/500000\) | — | \(-99/500000\) | — |

| Stride | Weighted information | Weighted coarsening deficit | Endpoint entropy difference |
| --- | ---: | ---: | ---: |
| \(2\) | \(0.613091566054\) | \(0.282111222192\) | \(0.895202788246\) |
| \(5\) | \(0.603626763277\) | \(0.343296480880\) | \(0.946923244157\) |

| \(L\) | \(e^{-L/4}\) | Upper endpoint-mass model divided by \(L/2-\log 10\) | \(\log(H_2^2W/H_3)\) |
| --- | ---: | ---: | ---: |
| \(8\) | \(0.135335283237\) | \(0.0856675979860\) | \(-34.4729303046\) |
| \(12\) | \(0.0497870683679\) | \(0.0138121315100\) | \(-355.512716843\) |
| \(20\) | \(0.00673794699909\) | \(0.000878314282284\) | \(-21713.5518721\) |

The endpoint-mass model in the table is \(-\log(1-u_2/u_3)\), the larger of the two continuous endpoint masses at \(p=H_2\). The discrete error is covered by (29).

```python
from array import array
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import fsum, log, prod


def mobius_liouville(limit):
    mu = array('b', [0]) * (limit + 1)
    lam = array('b', [0]) * (limit + 1)
    composite = bytearray(limit + 1)
    primes = []
    mu[1] = lam[1] = 1
    for n in range(2, limit + 1):
        if not composite[n]:
            primes.append(n)
            mu[n] = lam[n] = -1
        for p in primes:
            v = n * p
            if v > limit:
                break
            composite[v] = 1
            lam[v] = -lam[n]
            if n % p == 0:
                break
            mu[v] = -mu[n]
    return mu, lam


def independent_sieve(limit):
    composite = bytearray(limit + 1)
    mu = array('b', [1]) * (limit + 1)
    lam = array('b', [1]) * (limit + 1)
    mu[0] = lam[0] = 0
    for p in range(2, limit + 1):
        if composite[p]:
            continue
        for multiple in range(2*p, limit + 1, p):
            composite[multiple] = 1
        for multiple in range(p, limit + 1, p):
            mu[multiple] = -mu[multiple]
        for multiple in range(p*p, limit + 1, p*p):
            mu[multiple] = 0
        prime_power = p
        while prime_power <= limit:
            for multiple in range(prime_power, limit + 1, prime_power):
                lam[multiple] = -lam[multiple]
            prime_power *= p
    return mu, lam


def correlations():
    limit = 10**6
    points = [2**j for j in range(20)] + [limit]
    assert points[-2] <= limit < 2 * points[-2]
    values_by_name = mobius_liouville(limit + 2)
    assert values_by_name == independent_sieve(limit + 2)
    for name, values in zip(('mu', 'lambda'), values_by_name):
        totals, running, first = [], 0, 1
        for cutoff in points:
            running += sum(values[n] * values[n+1] * values[n+2]
                           for n in range(first, cutoff + 1))
            totals.append(running)
            first = cutoff + 1
        means = [Fraction(total, cutoff) for total, cutoff in zip(totals, points)]
        drifts = [means[j+1] - means[j] for j in range(19)]
        for j in (10, 12, 14, 16, 18, 19):
            drift = drifts[j] if j < 19 else None
            print(name, j, totals[j], means[j], drift)
        print(name, 'million', totals[-1], means[-1])


def count_logs(groups):
    return Counter({size: size * multiplicity
                    for size, multiplicity in Counter(groups.values()).items()})


def add_logs(*terms):
    result = Counter()
    for factor, coefficients in terms:
        for size, coefficient in coefficients.items():
            result[size] += factor * coefficient
    return {size: coefficient for size, coefficient in result.items()
            if coefficient and size != 1}


def conditional_logs(block, residues):
    return add_logs((1, count_logs(Counter(residues))),
                    (-1, count_logs(Counter(zip(block, residues)))))


def entropy_test():
    groups = ((3,), (5, 7), (11, 13))
    primes = sum(groups, ())
    modulus = 2 * prod(primes)
    values = [0 if n % 7 == 0 else
              (1 if (n*n + 3*n + 7) % 17 < 8 else -1)
              for n in range(modulus)]
    for stride in (2, 5):
        left, information, deficit = [], [], []
        for m in range(1, 4):
            d = 2**m
            used = sum(groups[:m], ())
            old = sum(groups[:m-1], ())
            y = [tuple(n % p for p in used) for n in range(modulus)]
            prev = [tuple(n % p for p in old) for n in range(modulus)]
            x = [tuple(values[(n + stride*j) % modulus] for j in range(d))
                 for n in range(modulus)]
            x_shift = [x[(n + stride*d) % modulus] for n in range(modulus)]
            relabel = [tuple((r - stride*d) % p for p, r in zip(used, row))
                       for row in y]
            assert Counter(zip(x_shift, y)) == Counter(zip(x, relabel))
            before = conditional_logs(x, prev)
            after = conditional_logs(x, y)
            assert conditional_logs(x_shift, y) == after
            doubled = conditional_logs([u + v for u, v in zip(x, x_shift)], y)
            left.append(before)
            information.append(add_logs((1, before), (-1, after)))
            deficit.append(add_logs((2, after), (-1, doubled)))
            endpoint = doubled
        factor = 2**4
        lhs = add_logs((factor//2, left[0]), (-1, endpoint))
        rhs = add_logs(*[(factor//2**m, information[m-1]) for m in range(1, 4)],
                       *[(factor//2**(m+1), deficit[m-1]) for m in range(1, 4)])
        assert lhs == rhs

        def evaluate(counts):
            return fsum(c * log(n) for n, c in counts.items()) / modulus

        info = fsum(evaluate(c)/2**m for m, c in enumerate(information, 1))
        gap = fsum(evaluate(c)/2**(m+1) for m, c in enumerate(deficit, 1))
        assert info >= 0 and gap >= 0
        print('entropy', stride, modulus, f'{info:.12f}', f'{gap:.12f}',
              f'{evaluate(lhs)/factor:.12f}')


def scale_test():
    with localcontext() as ctx:
        ctx.prec = 60
        for level in map(Decimal, (8, 12, 20)):
            log_r = level.exp()
            u1, u2, u3, u4 = ((level/8).exp(), (level/4).exp(),
                              (level/2).exp(), log_r/10)
            eta = (-level/4).exp()
            tol = Decimal('1e-55')
            assert 0 < u1 < u2 < u3 < u4
            assert abs(u2/u3 - eta) < tol
            assert abs(u2.ln() - u1.ln() - level/8) < tol
            s2 = level/2 - Decimal(10).ln()
            assert abs(u4.ln() - u3.ln() - s2) < tol
            worst = -(1 - u2/u3).ln()
            assert 0 < -(1 - u2/u4).ln() <= worst <= 2*eta
            assert u2 + u3 < u4
            assert u2 + u4 < log_r/2
            log_upper_k = Decimal(2).ln() + u4 + (Decimal(2).ln() + u4).ln()
            assert log_upper_k < log_r/2
            log_w = sum((Decimal(p).ln() for p in (2, 3, 5, 7, 11, 13, 17, 19)
                         if p < level), Decimal(0))
            assert 2*u2 + log_w - u3 < 0
            print('scales', level, *(f'{u:.12g}' for u in (u1, u2, u3, u4)),
                  f'{eta:.12g}', f'{worst/s2:.12g}', f'{2*u2+log_w-u3:.12g}')


correlations()
entropy_test()
scale_test()
```

## References

- **[GT08]** B. Green and T. Tao, *An inverse theorem for the Gowers \(U^3(G)\)-norm*. Proc. Edinb. Math. Soc. (2) **51** (2008), 73–153. [DOI 10.1017/S0013091505000325](https://doi.org/10.1017/S0013091505000325).
- **[HLO26]** Q. Huo, Z. Lian, and K. Ouyang, *Odd order cases of Chowla's averages over arbitrary rectangles*. Preprint, [arXiv:2610.12869v2](https://arxiv.org/abs/2610.12869v2), revised 30 November 2026.
- **[Len23]** J. Leng, *Improved quadratic Gowers uniformity for the Möbius function*. Preprint, [arXiv:2212.09635v3](https://arxiv.org/abs/2212.09635v3), revised 20 March 2023.
- **[Len24]** J. Leng, *Efficient equidistribution of nilsequences*. Preprint, [arXiv:2312.10772v5](https://arxiv.org/abs/2312.10772v5), revised 12 August 2024.
- **[Man18]** F. Manners, *Quantitative bounds in the inverse theorem for the Gowers \(U^{s+1}\)-norms over cyclic groups*. [arXiv:1811.00718](https://arxiv.org/abs/1811.00718), first posted in 2018. This is the inverse-theory reference credited in [TT25].
- **[TT18]** T. Tao and J. Teräväinen, *Odd order cases of the logarithmically averaged Chowla conjecture*. J. Théor. Nombres Bordeaux **30** (2018), 997–1015. [DOI 10.5802/jtnb.1062](https://doi.org/10.5802/jtnb.1062).
- **[TT19]** T. Tao and J. Teräväinen, *The structure of correlations of multiplicative functions at almost all scales, with applications to the Chowla and Elliott conjectures*. Algebra Number Theory **13** (2019), 2103–2150. [DOI 10.2140/ant.2019.13.2103](https://doi.org/10.2140/ant.2019.13.2103).
- **[TT25]** T. Tao and J. Teräväinen, *Quantitative bounds for Gowers uniformity of the Möbius and von Mangoldt functions*. J. Eur. Math. Soc. **27** (2025), 1321–1384. [DOI 10.4171/JEMS/1404](https://doi.org/10.4171/JEMS/1404).
- **[TT26]** T. Tao and J. Teräväinen, *Quantitative correlations and some problems on prime factors of consecutive integers*. Preprint, [arXiv:2512.01739v2](https://arxiv.org/abs/2512.01739v2), revised 25 April 2026.
