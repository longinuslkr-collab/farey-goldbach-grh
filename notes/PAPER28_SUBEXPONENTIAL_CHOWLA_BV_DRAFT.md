# Subexponential Prime-Modulus Bombieri--Vinogradov Bounds for Two-Point Chowla Correlations at Worst Nondegenerate Residue Classes

**KenRui Lin**  
Independent Researcher, Guangzhou, China  
<longinuslkr@gmail.com>

**MSC 2020.** Primary 11N37. Secondary 11N13, 11N36, 11B30.

**Keywords.** Two-point Chowla correlations, Bombieri--Vinogradov bounds, prime moduli, Möbius function, matrix concentration.

## Abstract

We prove a prime-modulus Bombieri--Vinogradov estimate for the ordinary two-point Möbius correlation, with an independent choice of the worst nondegenerate residue class at each prime. For moduli up to \(\exp(c(\log X)^\theta)\), with \(1/2\leq\theta<1\), the saving is \((\log X)^{-2(1-\theta)+\varepsilon}\). At the square-root-log cutoff this gives the logarithmic exponent of Lichtman's unweighted theorem. The proof extends the prime-lifetime determinant method to exterior congruence labels. On the major arcs we aggregate the moduli before taking a mean square and use a joint character--time Bessel inequality on exceptional time intervals. On the minor arcs two unit restrictions give exact shear centering of exterior labels, including at resonant determinants. Random bipartition and rectangular matrix concentration yield a contraction for the lifted operators, which is transferred to integer paths at growing moment order.

## 1. Introduction

For a prime \(p\geq3\), write
\[
 C_p(X;a)=\sum_{\substack{1\leq n\leq X\\n\equiv a\ ({\rm mod}\ p)}}
             \mu(n)\mu(n+1),\qquad
 {\cal R}_p=\{a\in\mathbb F_p:a(a+1)\ne0\}.
 \tag{1}
\]
The nondegeneracy condition applies to both entries of the pair.

**Theorem 1 (Prime-modulus Bombieri--Vinogradov estimate).** For every fixed \(c>0\), \(\theta\in[1/2,1)\), and \(\varepsilon>0\), as \(X\to\infty\),
\[
 \sum_{\substack{3\leq p\leq\exp(c(\log X)^\theta)\\p\ {\rm prime}}}
       \max_{a\in{\cal R}_p}|C_p(X;a)|
 \ll_{c,\theta,\varepsilon} X(\log X)^{-2(1-\theta)+\varepsilon}.
 \tag{2}
\]

**Corollary 1.1 (Square-root-log cutoff).** For every fixed \(c>0\) and \(\varepsilon>0\),
\[
 \sum_{\substack{3\leq p\leq\exp(c\sqrt{\log X})\\p\ {\rm prime}}}
       \max_{a\in{\cal R}_p}|C_p(X;a)|
 \ll_{c,\varepsilon}X(\log X)^{-1+\varepsilon}.
 \tag{3}
\]
This is Theorem 1 with \(\theta=1/2\). The comparison of exponents is with [L, Theorem 1.1].

We use the geometric and arithmetic construction of [L, §§3--11] in the specified preprint version. Character cancellation and Mellin separation are those of [LWW, Proposition 2.2 and §5], and the full matrix congruence count is [LWW, Appendix A, Lemma A.1]. The prime-lifetime state space comes from [O], which is [L, reference 19]. The additional analytic inputs include classical Möbius Bombieri--Vinogradov, fixed-order van der Corput differencing and rectangular matrix Bernstein. All inputs are unconditional. The argument requires neither GRH nor an unproved distribution hypothesis.

An exterior label is an arithmetic progression placed on the argument of the correlation. The primes supplying the determinant construction are called internal. The exterior residues and scalar coefficients are fixed but arbitrary in each shell, and all estimates are uniform in that assignment.

## 2. Parameters, shells and arithmetic reduction

Use \(x\) for the local scale and \(L=\log x\). Let \(I\subset[x,2x]\) be an interval, \(Q\leq\exp(cL^\theta)\), and \({\cal P}_F\) any subset of primes in \([F,2F)\cap[3,Q]\). Given \(|\rho_p|\leq1\) and \(a_p\in{\cal R}_p\), put
\[
 (\sigma,\kappa_p)=(+1,a_p)\ \text{or}\ (-1,a_p+1),
 \qquad W(u)=\sum_{p\in{\cal P}_F}\rho_p{\bf1}_{u\equiv\kappa_p\ (p)} .
 \tag{4}
\]
In the second orientation \(u=n+1\). In both cases \(\kappa_p\) and \(\kappa_p+\sigma\) are units modulo \(p\). Quadratic forms use conjugate exterior coefficients at the second endpoint.

### 2.1. Core Lemma 1: strict-interior allocation and prefix aggregation

**Lemma 2.1.** Fix \(c>0\), \(1/2\leq\theta<1\), and \(0<b<2(1-\theta)\). There are fixed parameters satisfying
\[
 0<\alpha<\beta<\tfrac12,\quad
 \beta<\zeta<1,\quad \jmath>0,\quad
 \beta+\jmath<\varrho<1-\beta-\jmath,\quad
 \varrho+\theta<1,\quad \theta<\zeta,\quad b<2(\beta-\alpha).
 \tag{5}
\]
If the summed prime-modulus bound with exponent \(b\) holds for intervals \(I\subset[x,2x]\) and any fixed cutoff constant \(c\), it holds for \([1,X]\) with the same exponent and any fixed \(c>0\).

**Proof.** The conditions through the two bounds for \(\varrho\) in (5) are [L, (3.1)]. Let \(h_0=1-\theta\) and take
\[
 0<\delta<\min\{h_0/(21/10),(2h_0-b)/(21/5)\},\quad
 \varrho=h_0-\delta,\quad\beta=h_0-2\delta,\quad
 \jmath=\delta/2,\quad\alpha=\delta/10,\quad
 \zeta=\tfrac12(1+\max\{\theta,\beta\}).
 \tag{6}
\]
Besides the bounds on \(\alpha,\beta,\zeta,\jmath\), the four margins are
\[
 \varrho-\beta-\jmath=\delta/2,\quad
 1-\varrho-\beta-\jmath=2\theta-1+5\delta/2,\quad
 1-\varrho-\theta=\delta,\quad
 2(\beta-\alpha)-b=2h_0-(21/5)\delta-b .
 \tag{7}
\]
All are positive. Conversely, (5) gives \(\beta<\varrho<1-\theta\) and hence \(b<2(1-\theta)\). This gives the supremum of exponents from this parameter allocation.

Put \(L_X=\log X\) and \(H=X/L_X^2\). For every integer \(j\geq0\) with \(x_j=2^jH<X\), take the interval \((x_j,\min\{2x_j,X\}]\). These intervals partition \((H,X]\), each is contained in \([x_j,2x_j]\), and the first left endpoint is exactly \(H\). In particular \(x=x_j\geq X/L_X^2\) in every local application. The fixed global cutoff is represented locally by
\[
 c_x=c(L_X/\log x)^\theta\leq2c
 \tag{8}
\]
for large \(X\), since \(\log x\geq L_X-2\log L_X\geq L_X/2\) and \(\theta\leq1\). Apply the interval estimate with constant \(2c\), restricting to the desired primes. The dyadic scales sum to \(O(X)\) and \(\log x\asymp L_X\). The triangle inequality permits different maximizing classes and phases on each interval. The short tail \(1\leq n\leq H\) has at most \(H/p+1\) integers in each class, giving \(O(H(1+\log\log(3Q))+Q)=o(XL_X^{-b})\). \(\square\)

Fix (5) hereafter. Let \(z=\exp(L^\zeta)\), \(W_0=x^{1/100}\), and \(R_z(m)={\bf1}_{P^-(m)>z}\), with \(R_z(1)=1\). The base intervals come from [L, (4.1)--(4.2)]. A pattern specifies success and failure of prime divisibility in some of these intervals. From its first \(3k\) successes take every third as an active interval, giving a ratio of successive logarithmic scales at least \(8\). The other prescribed tests are passive. Here \(k\) is a sufficiently large fixed integer. Write \({\cal A}\) for the products of one prime from each active interval, \(V\) for the product of their reciprocal prime sums, \(Y\) for the dyadic size of a product in \({\cal A}\), and \(D\) for the dyadic size of a list product. We use
\[
 J=\lfloor L^\jmath\rfloor,\quad R=\lceil L^\varrho/2\rceil,\qquad
 L^\alpha\ll\log Y\ll_k L^\beta,\qquad
 \log(DY)\ll_k L^{\beta+\jmath}.
 \tag{9}
\]
These follow from [L, (3.3)--(3.4), (6.2), (9.5), (9.22)]. In a Type II box \(X_0=MN\asymp x\) and \(M,N\geq W_0^2/2\). Denote fixed polynomial losses in \(L\) by \(L^C\), allowing the exponent to increase. The allocation also gives \(\theta<1-\alpha/2\), so \(Q<\exp(L^{1-\alpha/2})\) eventually.

**Parameter Dependency Table.** Fix the strict-interior parameters in (5) and a final precision \(A\geq10\). The precision in a single high shell is \(A_{\mathrm{hi}}=A+10\). Write \(U_{\mathrm{hi}}=2A_{\mathrm{hi}}+20\) for the quadratic-form precision. The following choices are made in order. In each branch the coefficient exponent \(C_{\mathrm{br}}\) is fixed before the corresponding \(E_{0,\mathrm{br}}\).

| Stage | Choices and dependencies |
| --- | --- |
| Common | Fix \(\alpha,\beta,\jmath,\varrho,\zeta,A\), with \(2(\beta-\alpha)>b\). |
| High shells | Choose \(C_{\mathrm{hi}}>A_{\mathrm{hi}}+12\), \(E_{0,\mathrm{hi}}>U_{\mathrm{hi}}+4C_{\mathrm{hi}}+2\), and \(E_{1,\mathrm{hi}}=E_{0,\mathrm{hi}}+5\). Choose \(A_{0,\mathrm{hi}}>E_{1,\mathrm{hi}}+\beta+12\), then \(k_{\mathrm{hi}}\) with \(\jmath k_{\mathrm{hi}}/2>E_{1,\mathrm{hi}}+12\). |
| Cutoff | Take \(K_0\) to be the least positive integer satisfying the high-shell domination requirements below, once the high-shell choices are fixed. |
| Low primes | Set \(A_{\mathrm{low}}=A+K_0+10\), \(B_{\mathrm{low}}=A_{\mathrm{low}}+5\) and \(U_{\mathrm{low}}=2B_{\mathrm{low}}+20\). Choose \(C_{\mathrm{low}}>A_{\mathrm{low}}+12\), \(E_{0,\mathrm{low}}>U_{\mathrm{low}}+4C_{\mathrm{low}}+2\), and \(E_{1,\mathrm{low}}=E_{0,\mathrm{low}}+5\). Choose \(A_{0,\mathrm{low}}>E_{1,\mathrm{low}}+\beta+2\), then \(k_{\mathrm{low}}\) with \(\jmath k_{\mathrm{low}}/2>E_{1,\mathrm{low}}+3\). |

We apply the high-shell argument to \({\cal P}_F=\{p\text{ prime}:F\leq p<2F,\ 3\leq p\leq Q\}\), with \(F=2^j L^{K_0}\) for \(j\geq0\). In the high-shell proof \(A_0,k,C,E_0,E_1\) denote the high-shell choices. All bounds requiring \(K_0\) use only those choices and the given final precision. The low branch uses the disjoint list of odd primes \(p\leq Q\), \(p<L^{K_0}\).


### 2.2. Core Lemma 2: shell-specific bands, CRT moments and Type I

**Lemma 2.2.** Use (4)--(9). For a high exterior shell remove all base intervals meeting \([F,2F)\) and rebuild the typical and exceptional sets and lists from the retained bank using \(k_{\mathrm{hi}}\). For low primes the analogous arithmetic estimates hold for each singleton prime using the full bank and \(k_{\mathrm{low}}\): for sufficiently large \(x\), every such prime is below \(L^{K_0}<\exp(L^\alpha)\), the lower bound for the first basic band. Thus the low bank needs no deletion. The double-exceptional terms summed over the respective exterior moduli are \(O_{k,c}(xL^{-2(\beta-\alpha)}(\log L)^{O_k(1)})\). The weighted Type I sums in either orientation are \(O_A(xL^{-A})\) for every fixed \(A>0\). The determinant extraction and exceptional endpoint estimates of [L, (6.7), (6.13), Lemma 9.2] retain arbitrary logarithmic precision with the weights at their endpoints.

**Proof.** A high logarithmic shell of width \(\log2\) meets at most two base intervals. Every retained interval keeps its original reciprocal prime sum. The two-point sieve product in [L, Lemma 4.1] changes by at most \(2^4+o(1)\) on deleting these bands, since a band contributes \(\exp(-2\log 2+o(1))\). Fix an exterior prime and its residue before applying that sieve. All internal primes are distinct from it, so every floor count uses \(x/p\) in the main term, with error at most one. At sieve level \(x^{1/3}\) the total floor error per prime is \(O(x^{1/3}L^C)\), and the fundamental-lemma remainder from [FI, Theorem 6.9] is \(O_A((x/p)L^{-A})\). Summing uses \(Q=x^{o(1)}\) and \(\sum_{p\leq Q}1/p=O(\log L)\). The reciprocal bound also sums the main term over shells. The surviving pattern and list definitions are those of [L, (4.1)--(4.4), (6.1)--(6.3), (9.5)--(9.16)]. Removing bands can only increase the separation between successive retained successes.

For each fixed positive integer \(j\), interval \({\cal I}\) of length \(H_1\), and integers \(v_1,v_0\) with \(v_1\) a unit at all exterior primes, CRT gives
\[
 \sum_{u\in{\cal I}\cap\mathbb Z}|W(v_1u+v_0)|^j
 \ll_j H_1\left(1+\sum_{p\in{\cal P}_F}p^{-1}\right)^j+(2Q)^j.
 \tag{10}
\]
Expand the \(j\)-th power of the unsigned sum and partition tuples by their distinct primes. Each tuple prescribes one class modulo the product of its distinct primes, and contributes at most \(H_1\) divided by that product, plus one. This argument applies to fixed affine cofactor intervals of length \(x^{1-o(1)}\). On an extra prescribed exterior progression, parameterize the progression and treat the prime already prescribed as a fixed indicator. This gives the same statement for the other primes.

For the smooth part of [L, Proposition 5.2], if the smooth divisor of \(u\) exceeds \(W_0\), it has a divisor \(s\in(W_0,W_0z]\) by successive multiplication of prime factors. On \(u\equiv\kappa_p\), one has \((p,s)=1\). The bound \(x/(ps)+1\), the reciprocal tail [L, (3.5)] and \(W_0zQ=x^{1/100+o(1)}\) pay for this discard. For the second Vaughan coefficient truncate as in [L, Lemma 5.3]. The dropped weight is bounded by \(L^{-C}\) times its square. Fix its variable \(r\), use \(x/(pr)+1\) for the other variable if \((p,r)=1\), and use zero otherwise. The square-divisor harmonic sum is \(L^{O(1)}\), and \(r\leq 3x/W_0^2\) gives a total floor error \(x^{49/50+o(1)}\). Increasing \(C\) gives any prescribed precision.

For Type I use the two Brun truncations of [L, (5.12)--(5.18)] at a sufficiently large multiple of \(\log L\). With \(u=qh\), \(h=rj_0\), and \(v=qrj_0+\sigma\), the inner congruences are
\[
 v\equiv\sigma\pmod{qr},\qquad v\equiv0\pmod d,\qquad
 v\equiv\kappa_p+\sigma\pmod p.
 \tag{11}
\]
Compatibility forces \((d,qr)=1\) and \(p\nmid qrd\), by the two exterior unit conditions. This applies also in the upper truncation remainders. The point count is \(O(x/(pqrd)+1)\). The Brun reciprocal factorial bounds thus multiply \(x\sum_p1/p\). All floor terms have total \(x^{1/20+o(1)}\) because the \(r,d,p\) ranges have size \(x^{o(1)}\). Set \(m_0=pqrd\leq x^{1/20+o(1)}\) in the main sum. Each interval sum of \(\mu(v)\) is bounded by twice \(E_\mu(4x;m_0)\), the maximum over all residue classes and initial partial sums. The sum of absolute tuple coefficients per modulus is at most \(\sum_{pqrd=m_0}\tau(q)\leq\tau_5(m_0)\), allowing \(\rho_p\) to vary on every modulus and interval. By [MV, Proposition 3] and [L, Lemma 5.4], Cauchy--Schwarz gives
\[
 \sum_{m\leq x^{1/20+o(1)}}\tau_5(m)E_\mu(4x;m)
 \leq
 \left(\sum_m E_\mu(4x;m)\right)^{1/2}
 \left(\sum_m \tau_{25}(m)E_\mu(4x;m)\right)^{1/2}
 \ll_A xL^{-A}.
 \tag{12}
\]
Here \(\tau_5^2\leq\tau_{25}\), and the second sum is \(O(xL^{25})\) by \(E_\mu(4x;m)\leq 4x/m+1\). Apply the first sum estimate at the correspondingly greater precision.

For fixed \(A,B\in{\cal A}\cap[Y,4Y]\), the raw cofactor variable \(q\) ranges over length \(O(X_0/Y)\). Its endpoints are \(Aq-\sigma,Bq-\sigma\). Their weighted factorization mass is \(O((X_0/Y)L^C)\) by Hölder with the fourth moments of the two divisor counts and the two \(W\)'s. Use (10) and \(\tau^4\leq\tau_{16}\). In the latter inequality, count each ordered 16-factor representation by the product of its 15 smaller factors, which is \(O(x^{15/16})\). This product is coprime to the coefficient of \(q\), so the reciprocal sum gives a power of \(L\) and the floor sum is a fixed power smaller than \(X_0/Y\). Thus the \(O(Y^2e^{-L^\alpha})\) shared-product count of [L, (6.13)] gives every logarithmic saving, including on the diagonal \(A=B\).

For the comparison kernel use the strip \(|Bu-Av|\ll Y\), with \(O(1)\) points in either fibre. When a specified internal prime divides an exceptional endpoint, this leaves \(O(x/q_0)\) points. Hölder with exponent \(2\) on this restriction and \(8\) on each of the four divisor and \(W\) factors bounds the mass by \(xL^Cq_0^{-1/2}\). Use \(\tau^8\leq\tau_{256}\) and (10). Multiply by the kernel bound \(L^{3A_0}/Y\) and sum over the pairs and their \(O_k(1)\) exceptional primes. The unrestricted strip count treats shared products in the comparison kernel. For (6.7) of [L], fix \(m\) and an internal prime \(q_0\), and solve \(mn+\sigma\equiv0\pmod{q_0^2}\) for \(n\). The count is \(O(X_0\sum_{q_0}q_0^{-2}+M\#{\cal P}_0)\), where \({\cal P}_0\) is the active prime union. The second term has a fixed power saving. Passing to the product variable, Cauchy--Schwarz with the fixed moments of \(\tau(u)W(u)\) absorbs the weights on this small set. The extraction identity [L, (6.4)--(6.5)] now gives the weighted version of (6.7). \(\square\)


## 3. Core Lemma 3: aggregated major arcs

Use the active products and smoothing \(\eta_Y\) of [L, §6]. For \(t=Bmn-Ars\) use the two kernels of [L, (6.15)--(6.18)] with phase \(e(\xi(t+\sigma(B-A)))\), where \(e(v)=\exp(2\pi i v)\). The reduced major-arc denominator is at most \(L^{A_0}\), and the displacement is at most \(2L^{A_0}/Y\). Both kernels are supported on \(|t|\ll Y\) and the major kernel is \(O(L^{3A_0}/Y)\). Write \(Q_Y^{\rm maj}(W)\) for the major form with \(W(mn)\overline{W(rs)}\) inserted and normalization \(V^{-2}\).

**Lemma 3.1.** In a box as in (9), with fixed \(A_0,C,C_0,C_w>0\), let \(\alpha_m=\mu(m)R_z(m)m^{iv}w(m)\), \(|v|\leq x^{C_0}\), \(\|w\|_\infty+\operatorname{Var}(w)\leq C_w\), and \(|\beta_n|\leq L^C\). Then \( |Q_Y^{\rm maj}(W)|\ll X_0Y L^{-U_{\mathrm{hi}}}\), uniformly in the exterior residues and coefficients, for \(F\geq L^{K_0}\) with the high-shell choices in the parameter dependency table.

**Proof.** Use [L, (8.4)] with either shift. Both internal products and rough \(m\) are units at the small rational denominator. For each term write \(\chi_0\) for the resulting small-modulus character on \(m\) and \(\beta'_n\) for the product of the second coefficient with the resulting factor of size at most one. The Mellin separation in [LWW, §5, (5.13)--(5.16)] on the endpoint products \(Bmn,Ars\) gives
\[
 D_W(t)=\frac1{MN}\sum_{m,n}\alpha_m\chi_0(m)\beta'_n W(mn)(mn)^{it},
 \qquad
 P_\xi(t)=\frac1P\sum_{P\leq q<2P}v_q q^{i(t+\xi)},\quad |v_q|\leq1 .
 \tag{13}
\]
Here \(q\) is internal, \(L^\alpha\ll\log P\ll L^\beta\), and \(\xi\) is fixed in the estimate. The other internal factors have bounded normalized reciprocal sums [L, (8.2)]. The major-arc width contributes \(Y^{-1}\), the two unnormalized sums contribute \((YX_0)^2\), and the smooth Mellin kernel at the determinant scale contributes \(X_0^{-1}\). Rational sums, dyadic slices and smooth kernel bounds cost a fixed power of \(L\). As in [L, (8.5)] it suffices to prove
\[
 \int_{-T}^{T}|P_\xi(t)D_W(t)|^2\,dt\ll_H L^{-H},
 \qquad T=2X_0L^{B_1},
 \tag{14}
\]
for \(H,B_1>0\) fixed at the precision needed for \(U_{\mathrm{hi}}\) before fixing \(K_0\). The tails in [LWW, (5.13)--(5.14)] require the translated mean square (5.2). A sharp interval restriction on \(mn\) is separated by Perron as in [L, Proposition 7.1] and incorporated through common twists in the endpoint coefficients.

Apply Cauchy--Schwarz with \(\tau^4\leq\tau_{16}\) and (10) at \(j=4\). The coefficient square sum of the unnormalized \(D_W\) is then \(O(xL^C)\). The usual mean square is \(O(L^C)\) on \([-T,T]\) and on its translates. This handles \(|P_\xi|\leq L^{-A_s}\). Let \({\cal I}\) be the family of unit intervals with integer endpoints that meet the set
\[
 \{t\in[-T,T]: |P_\xi(t)|>L^{-A_s}\}.
\]
For \(\ell=\lfloor\log(4T)/\log(2P)\rfloor\) the squared coefficient norm of \(P_\xi^\ell\) is at most \(\ell!(2/P)^\ell\) by unique factorization. Three-color separated sampling and [O, Lemma 2.2, (2.3)] as in [L, (8.6)] give
\[
 \log(2+\#{\cal I})\ll L^{1-\alpha}\log L+L^\beta=o(L).
 \tag{15}
\]

For primitive \(\psi\) of conductors \(f\leq (2Q)L^C\) and \(x^{1/50}/2\leq D_0\ll x\), consider atoms \(D_0^{-1/2}\psi(u)u^{it_{\psi,I}}\) times the square root of a nonnegative smooth envelope in \(u/D_0\), supported on \([1/2,3]\) and at least one on \([1,2]\). Use one point in \(I\cap[-T,T]\) per interval of a fixed color. For \(|t_{\psi,I}-t_{\psi',I'}|\leq x^{1/200}\), complete periods of length \(\operatorname{lcm}(f,f')\) and partial summation give normalized error \(O(x^{-3/200+o(1)})\). Distinct primitive characters have zero complete-period mean. The same-character mean contributes \(\varphi(f)/f\) times the envelope integral against the real power phase. Its decay \(O_A((1+|t_{\psi,I}-t_{\psi,I'}|)^{-A})\) gives bounded Schur sums within these blocks.


For larger time differences \(u_0\), split into progressions modulo \(\operatorname{lcm}(f,f')\). Their length is \(H_0\geq x^{1/50-o(1)}\), and the \(128\)-th derivative in progression coordinates of the phase \(u_0\log(u)/(2\pi)\) has size \(\asymp |u_0|H_0^{-128}\) and constant sign. Apply [AR, (2) and Theorem 11] with \(d=128\) (negating the phase when necessary) and \(x^{1/200}<|u_0|\leq2T\). Its normalized terms are fixed positive powers of \(H_0^{-1}\), \(|u_0|H_0^{-128}\) and \(|u_0|^{-1}\). For the partial summation use the same bound on subintervals of length at least \(H_0x^{-1/(400\cdot128)}\): the derivative bound times that length to power 128 is \(\gg x^{1/400}\). Shorter subintervals are bounded trivially. The resulting bound for the Gram entry is \(O(x^{-c_1+o(1)})\) with absolute \(c_1>0\). There are at most \((2Q)^4L^C(\#{\cal I})^2=x^{o(1)}\) entries. Combining the error with the same-character envelope blocks gives bounded Gram norm and hence
\[
 \sum_{\psi,I}\sup_{t\in I\cap[-T,T]}
 \left|\frac1{D_0}\sum_{u\sim D_0}b_u\psi(u)u^{it}\right|^2
 \ll \frac1{D_0}\sum_{u\sim D_0}|b_u|^2.
 \tag{16}
\]
Choose points in \(I\cap[-T,T]\) approaching the supremum separately for each character, then sum the three colors. The one-time form follows by taking one sample. The coefficients \(b_u\) are common across the primitive family and can include a common large Perron twist.

Expand the exterior indicators in (13):
\[
 D_W(t)=\sum_{p\in{\cal P}_F}\frac{\rho_p}{p-1}
    \sum_{\psi\bmod p}\overline{\psi(\kappa_p)}M_\psi(t)N_\psi(t).
 \tag{17}
\]
The factors \(M_\psi,N_\psi\) are the normalized separate sums with \(\psi\) inserted in (13). For principal \(\psi\), the \(m\)-factor is common since \(2Q<z\) eventually. The summed mask on \(n\) has size at most \(\sum_p1/(p-1)\). Proposition 8.1 of [L] bounds the common \(M\) with arbitrary precision, and the one-character (16) bounds its other factor. For a high shell use the distinct primitive nonprincipal exterior characters, keeping \(\chi_0\) with the common coefficients. Weighted Cauchy--Schwarz in (17) puts \(1/(p-1)\) in both square sums. The one-time estimate bounds the \(M\)-square sum by \(O(F^{-1})\), and (16) bounds the summed \(N\)-square supremum by \(O(F^{-1}L^C)\). The high-shell contribution to (14) is \(O(F^{-2}L^C)\). If \(C_{\mathrm{maj}}\) is the fixed exponent in this bound, the table cutoff satisfies \(2K_0>H+C_{\mathrm{maj}}\). This supplies the needed precision in (14). All estimates are uniform for each \(\xi\), which suffices for the outer Mellin integration. This proves (14) and the lemma. \(\square\)

## 4. Core Lemma 4: projected congruences and resonances

**Lemma 4.1.** Use the box, shell and kernels of Lemma 3.1, with \(A,B\) coprime internal products and \(d\) an internal common list product. In the determinant operator with
\[
 P=(x_1,y_1)=(Bdm,s),\quad P'=(x_2,y_2)=(Adr,n),\quad
 t=(x_1y_2-x_2y_1)/d ,
 \tag{18}
\]
the exterior mark at \(mn\) is the sum of a projected principal term and a centered mark:
\[
 c_p^*(P,P')=
 {\bf1}_{x_1x_2\ne0\ (p)}
 \left({\bf1}_{x_1y_2\equiv\kappa_pdB\ (p)}
       -\frac{{\bf1}_{x_1y_2\ne0\ (p)}}{p-1}\right),
 \qquad
 \pi_p^*=\frac{{\bf1}_{x_1x_2\ne0\ (p)}{\bf1}_{x_1y_2\ne0\ (p)}}{p-1}.
 \tag{19}
\]
For any fixed primitive endpoint vectors in root coordinates the Haar mean of \(c_p^*\) is zero, also conditional on the root first row, and the conditional absolute mean is at most \(2/p\). The sum of the same-exterior-prime terms of the raw quadratic form over coprime \(A,B\) is \(O(X_0YL^C/F)\), and the same terms in the major form are \(O(X_0YL^{-U_{\mathrm{hi}}})\).

**Proof.** In physical coordinates, \(x_1,x_2\) are units modulo \(p\) since \(m,r\) are \(z\)-rough and \(p\nmid ABd\). Also \(x_1y_2=dBmn\), so the mark and principal term in (19) sum to the physical indicator. After full matrix transfer (Lemma 6.1), fix the first row of the random root matrix \(G_p\). Every second row with the prescribed determinant occurs equally often and differs by an additive multiple of the first row. With \(x_1x_2\ne0\), the product \(x_1y_2\) consequently runs uniformly over all of \(\mathbb F_p\), since its change is \(s x_1x_2\) on a shear by \(s\). With \(x_1x_2=0\), the mark is identically zero. These statements hold even when the two transported vectors are dependent modulo \(p\). Conditional on \(x_1x_2\ne0\), the exact absolute mean is \(2(p-2)/(p(p-1))\). The conjugate endpoint is treated by interchanging the two vectors. The principal term satisfies \(0\leq\pi_p^*\leq1/(p-1)\), and its difference from \(1/(p-1)\) is supported on a zero coordinate of a nonzero transported vector.

On the raw locus \(mn+\sigma=Aq,rs+\sigma=Bq\), one has \(t=\sigma(A-B)\). The mark at \(mn\) has an exact fixed-column description,
\[
 (1+\sigma\kappa_p)x_1y_2-\sigma\kappa_p y_1x_2
       \equiv\kappa_p dA\pmod p .
 \tag{20}
\]
Indeed substitute \(B=A-\sigma t\) into the hit \(x_1y_2\equiv\kappa_pdB\). Both coefficients are units. This gives a nonzero linear form in the source vector when the column is fixed. Before using this substitution the two possible resonances are \(t\equiv\kappa_p B\) and \(t\equiv-\kappa_p A\). At a resonance a cross product has zero complementary cross product. Formula (19) still has zero conditional mean on those shears. To see the effect of omitting the projection, take a uniform pair of columns of determinant \(\Delta\ne0\) in \(\mathbb F_p\). The number of pairs with \(x_1y_2=v\) is \(\nu_p(v)\nu_p(v-\Delta)\), where \(\nu_p(0)=2p-1\) and \(\nu_p(v)=p-1\) for \(v\ne0\). The unprojected mark is the parenthesized expression in (19) with nonzero target \(v_0\), retaining the indicator of \(x_1y_2\ne0\) in the principal subtraction. Its mean is
\[
 \frac{p-2}{p^2-1}\quad(v_0=\Delta),\qquad
 -\frac1{p^2-1}\quad(v_0\ne\Delta).
 \tag{21}
\]

For an equal exterior prime at both physical endpoints the unit \(\kappa_p+\sigma\) forces \(Aq\equiv Bq\equiv\kappa_p+\sigma\pmod p\). Thus \(A\equiv B\pmod p\) and \(q\) is fixed modulo \(p\). The internal shared-product terms were removed in Lemma 2.2. In particular \(A\ne B\) in this count. For \(p>3Y\) there are no pairs. For \(p\leq3Y\) there are \(O(Y^2/p)\) by counting nonzero differences. For one pair, Cauchy--Schwarz reduces the factorization count to square divisor moments of \(Aq-\sigma\) and \(Bq-\sigma\) on that progression for \(q\). Bound \(\tau^2\leq\tau_4\) and use the three smaller factors. Their product is \(O(x^{3/4})\) and is coprime both to \(A\) (or \(B\)) and to \(p\) because the endpoint is the unit \(\kappa_p\pmod p\). Thus the moment is \(O(X_0L^C/(Yp)+x^{3/4}L^C)=O(X_0L^C/(Yp))\). Summing gives \(O(X_0YL^C\sum_{p\sim F}p^{-2})\), as claimed. To isolate the equal-prime major terms, multiply \(\rho_p\) by independent real Rademacher signs, apply Lemma 3.1 uniformly, and take expectation. Terms removed by the shared-product and exceptional endpoint restrictions have the same arbitrary-logarithmic-precision bound by Lemma 2.2. With \(C_{\mathrm{diag}}\) the fixed loss exponent in the raw diagonal estimate, the table cutoff satisfies \(K_0>U_{\mathrm{hi}}+C_{\mathrm{diag}}\). Fourier orthogonality then leaves only \(p\ne p'\) in the marked minor form up to \(O(X_0YL^{-U_{\mathrm{hi}}})\). \(\square\)


## 5. Core Lemma 5: contraction of marked rectangular operators

**Lemma 5.1.** Use the high-shell choices, including \(E=E_{1,\mathrm{hi}}\), box lengths as in (9), and a high shell \(F\geq L^{K_0}\). Use the position cutoffs, distinct-current-state compression, good-state tests and prime-lifetime weights of [L, §§9--11] with the retained bank from Lemma 2.2. The full congruence comparison assigns one Haar matrix \(G_p\) to each exterior prime for the whole path. After integrating the internal projective lines at fixed real root parameters, the lifted transitions act on the compressed reachable lift \(\mathcal S_{\leq 2kR}\), whose states have total inactive memory length at most \(2kR\). For each fixed real root parameter there is an event \(\mathcal E_{\mathrm{ext}}\), measurable in the exterior matrices alone, whose complement has probability at most \(\exp(-cL\log L)\) for some \(c>0\). On this event all off-diagonal lifted transitions on this space have norm at most \(L^{-E}\). The distinct-birth expansion uses this estimate on unmodified transitions and a polynomial crude bound with fixed-birth savings on the modified transitions.

**Proof.** Fix the real root parameters and write \(\mathcal I_R\) for the full-coset comparison moment at those parameters. The retained bank is disjoint from the exterior shell. Consequently the internal projective lines \(\mathcal L_{\mathrm{int}}\) and the exterior Haar matrices \(\mathcal G_{\mathrm{ext}}\) form independent families in the CRT comparison of Lemma 6.1.

First fix \(\mathcal G_{\mathrm{ext}}\) and integrate \(\mathcal L_{\mathrm{int}}\) path by path. For an internal prime \(q\) appearing at vertices \(J_q\), its line integral is \((q+1)^{-1}\) if the reduced vectors at those vertices lie on a common line and zero otherwise, as in [L, (11.5)]. Each reduced vector is nonzero by primitivity. On a fixed path the multiplier in (19) depends on the exterior matrices through the two physical coordinates and current products \(A,B,d\), so it is constant as the internal lines are integrated. The primewise identity therefore gives exactly the lifetime expansion [L, (11.3)--(11.6)] with these exterior kernel multipliers. On retained interval \(\mathcal P_i\) a birth has weight \(\nu_i(q)=1/(V_i(q+1))\) using the actual retained \(V_i\). The state measures for the active product and the inactive prime--line tuples are those of [L, §11]. Temporary absences carry the same prime and line at weight one. The starting and ending vector \(b_0\) has empty inactive memory and \(\|b_0\|_2\leq1\) by [L, (11.6)]. The line integral is the distinct-birth path form before taking the remaining expectation. In particular the two steps give the identity
\[
 \mathcal I_R
 =\mathbf E_{\mathrm{ext}}\Big[
   \big\langle b_0,\mathsf E_0(\mathcal G_{\mathrm{ext}})
     \cdots\mathsf E_{2R-1}(\mathcal G_{\mathrm{ext}})b_0
   \big\rangle_{\mathrm{birth\ distinct}}
  \Big].
\]
The subscript restricts the path sum to distinct births. The memory-state measure already includes the normalized line integrals.

Let \(\ell_j\) be the total inactive memory length at vertex \(j\). A step sends at most \(k\) active primes into memory and returns at most \(k\) remembered primes to activity, one per retained interval in each direction. This also holds for the adjoint steps. Hence \(|\ell_{j+1}-\ell_j|\leq k\) and \(\ell_0=\ell_{2R}=0\), so \(\ell_j\leq\min(jk,(2R-j)k)\leq kR\). Since \(2kR<\lceil L^2\rceil\) for large \(x\), projecting both endpoints of every step onto \(\mathcal S_{\leq2kR}\) preserves the path form exactly. The distinct-birth expansion changes the weights on existing transitions without changing their support, so the same projection preserves each modified path form.

The second step takes the exterior expectation on this integrated lift. In an unlinked block, fix \(d\), the two interacting position strips and the shared and inactive lines recorded by its state indices. These are deterministic block indices in the integrated operator. The line recorded in a shared or memory index belongs to that state. Global internal line values are integrated out before this operator is formed. The lattice basis and rectangle are [L, (11.9)--(11.10)] and [LWW, (4.42)--(4.46)]. Write its coordinates as \(\mathsf{k},\mathsf{l}\). Its side lengths \(A',B'\) satisfy \(A'B'\asymp Y\) and \(\min(A',B')\geq Y^{1/10}\). The basis has determinant \(d\), a unit at every exterior prime. Passing to counting measure gives a factor \(O(1/Y)\) from \(\eta_Y(A)\eta_Y(B)\sqrt{m(A)m(B)}\) as in [L, (11.10)--(11.11)]. The remaining restrictions can be imposed by masks that can only decrease absolute sums.

For the raw kernel and a fixed row \((B,\mathsf{k})\), each possible \(\mathsf{l}\) determines \(A\) by the determinant. The residue hit \(x_1y_2=\kappa_p dB\) is a nonzero linear constraint in \(\mathsf{l}\) on the unit support. It leaves \(O(Y/p+Y^{9/10})\) lattice points by slicing the rectangle in a coordinate with nonzero coefficient. At a fixed column \((A,\mathsf{l})\), each \(\mathsf{k}\) determines \(B\). The same count follows from (20). For the comparison kernel at a fixed row, the linear constraint on target vectors is unchanged and there are \(O(Y)\) choices of \(A\) at kernel cost \(O(L^{3A_0}/Y)\) each. At a fixed column, every source vector fixes one class of \(B\bmod p\), so there are \(O(Y/p+1)\) values of \(B\) for each of \(O(Y)\) source vectors and use the same kernel bound. The principal part of \(c_p^*\) has pointwise weight \(O(1/p)\), with crude unmarked row and column sums \(L^{O(1)}\). The conjugate endpoint interchanges rows and columns. Hence, for each centered single-prime kernel matrix \(M_p\), the absolute row and column sums are bounded by
\[
 r_p=L^C(p^{-1}+Y^{-1/10}).
 \tag{22}
\]
These are deterministic estimates even when \(p\) exceeds a rectangle side. Conditional on all exterior first rows, Lemma 4.1 gives mean zero and expected absolute row and column sums \(O(L^C/p)\). In particular these expectations keep \(p^{-1}\) even in the long-modulus part of (22).

For a matrix \(U\) with absolute row sums at most \(r\), let \(c(U)\) be its vector of absolute column sums. Weighted Cauchy--Schwarz gives
\[
 U^*U\preceq r\,\operatorname{diag}(c(U)).
 \tag{23}
\]
The analogous \(UU^*\) bound uses its column sum and the vector of row sums. In (23), for each row \(i\) bound \(|\sum_jU_{ij}v_j|^2\) by \(\sum_j|U_{ij}|\) times \(\sum_j|U_{ij}||v_j|^2\), and then sum rows. By [Tr, Theorem 1.6], a sum of independent, zero-mean, rectangular matrices satisfies
\[
 \mathbf P\!\left(\left\|\sum_pM_p\right\|>s\right)
 \leq(d_1+d_2)
       \exp\!\left(-\frac{s^2/2}{\sigma_{\rm B}^2+r s/3}\right),
 \quad
 \sigma_{\rm B}^2\ll rL^C\sum_{p\sim F}p^{-1},\quad
 r=\max_pr_p .
 \tag{24}
\]
The variance estimate follows from (23) and the expected absolute sums. Here the \(d_i\) are the block dimensions. Multiplication by a fixed deterministic entrywise factor of absolute value \(B_*\) costs at most \(B_*\) in the norm parameter and \(B_*^2\) in the variance bound, by the same row and column argument on the multiplied matrices.

For the terms with two centered endpoint marks let \(\epsilon_p\in\{0,1\}\) be independent fair colors. Pointwise in the matrices, for any ordered pair \(p\ne p'\),
\[
 \mathbf E_\epsilon[{\bf1}_{\epsilon_p=0,\ \epsilon_{p'}=1}]=1/4 .
 \tag{25}
\]
Take the union over the block and entry indices on \(\mathcal S_{\leq 2kR}\) at the fixed real root parameters. The relative vectors lie in the box \(|\mathsf w|\ll RDY\) from [L, (11.1)], so vector and strip indices have at most \((1+RDY)^{O(1)}\) possibilities. The active, shared and memory products and lines at the two endpoints use \(O_k(R+J+1)\) slots. A recorded prime--line pair has at most \(\sum_{q\leq\exp(2L^\beta)}(q+1)=\exp(O(L^\beta))\) possible values. Thus the logarithm of the number of indices, including the \(2R\) transition positions and all the entry indices, is \(O_k(\log(2RDY)+(R+J+1)L^\beta)=o(L)\) by (5) and (9). This also bounds the logarithms of the rectangle dimensions. The union includes the actual prime and line labels of the compressed states. On an unlinked edge the inactive tuple stays unchanged. For a fixed shared-line rectangle the tuple thus imposes only two distinct-live-prime endpoint masks, so its norm is controlled by the shared-line block under endpoint compression. The entry count above also covers the linked scalar restrictions.

At a fixed entry, conditional on the exterior first rows, the unit-gated hits at either endpoint are independent across primes with probabilities at most \(1/p\), by Lemma 4.1. For the separate count of failures of the finitely many coordinate unit tests, use the full Haar matrices. Primitivity gives probability \(O(1/p)\) per prime, with independence across primes. Each count has bounded expected value on a dyadic shell. Call the scalar event that all these full-shell counts are at most \(L^2\) at every entry \(\mathcal E_{\mathrm{sc}}\). Chernoff's bound and the preceding union give failure probability \(\exp(-\Omega(L^2\log L))\). On \(\mathcal E_{\mathrm{sc}}\) the scalar sum \(C\) of centered marks on any subset of the shell, with either endpoint orientation and the exterior weights, satisfies \(\sup|C|\leq2L^2\), since the sum of the principal subtractions is \(O(1)\).

For concentration, fix a coloring and condition on the exterior first rows. First use the same scalar count bound for the left group alone. Condition on its shear family when its left multiplier is bounded by \(2L^2\). The right shears remain independent and their matrices have conditional mean zero, so (24) applies with that left entrywise multiplier. The high-shell cutoff \(K_0\) in the table includes the following lower bound, computed from the fixed high-branch constants and prescribed norm and probability powers. At a test level \(s=L^{-D_*}\), for a fixed \(D_*\) chosen with room for the block overlap losses, the denominator in (24) is at most \(L^{C_{\mathrm{tail}}}(F^{-1}+Y^{-1/10})\) after inserting the left multiplier. This contributes the lower bound \(K_0>C_{\mathrm{tail}}+2D_*+3\) in the parameter dependency table. The \(Y^{-1/10}\) term beats every logarithmic power, and the dimension prefactor is \(\exp(o(L))\). Thus the colored contraction can be made to hold at any needed fixed power of \(L^{-1}\), with exceptional probability at most \(\exp(-\Omega(L^2\log L))\) for the fixed coloring. The deterministic block norm on its complement is at most \((2Q)^2L^{O(1)}\). Taking the \(L^m\) norm for \(m=\lceil L\rceil\) therefore preserves any prescribed fixed-power contraction. By (25) and Minkowski's inequality the \(L^m\) bound for the uncolored off-diagonal block follows with factor four. Markov's inequality at a slightly weaker fixed-power threshold gives failure probability \(\exp(-\Omega(L\log L))\), even after the union over the compressed blocks. The same argument with one centered group gives the single-mark bounds. Let \(\mathcal E_{\mathrm{ext}}\) be the intersection of \(\mathcal E_{\mathrm{sc}}\) and these uncolored rectangular norm events on \(\mathcal S_{\leq 2kR}\). It is measurable in \(\mathcal G_{\mathrm{ext}}\) alone. A given matrix \(G_p\) may occur at several edges, since the event controls all blocks and steps simultaneously.

For the principal terms, on \(\mathcal E_{\mathrm{sc}}\) the sum of projected principals differs from \(\sum_p\rho_p/(p-1)\) by \(O(L^2/F)\) at every entry, since at most \(L^2\) primes fail a unit test and each has principal weight \(O(1/F)\). Equal-prime terms involving at least one principal contribute \(O(L^2/F)\) pointwise by the scalar sum bound. The two-principal part is therefore a constant times the old minor kernel plus \(O(L^{O(1)}/F)\) in Schur norm. The mixed terms are bounded by the single-mark estimate and the same Schur error. The table cutoff satisfies \(K_0>E_1+C_{\mathrm{Schur}}\), with \(C_{\mathrm{Schur}}\) a fixed exponent allowing the polynomial losses and block overlaps. The constant part of the unlinked minor kernel uses [L, (11.11)] with the prescribed \(A_0\) precision. Bounded strip adjacency and the old overlap bounds give the unlinked transition estimate on \(\mathcal S_{\leq 2kR}\).

For linked transitions, use the absolute row and column estimates [L, (11.12)--(11.14)] separately for the raw and the comparison kernels. On \(\mathcal E_{\mathrm{ext}}\) the full exterior multiplier is \(O(L^4)\) by the scalar event. The raw norm is \(O_k(L^{1-\jmath k/2})+O_B(L^{-B})\) before this loss, for any fixed \(B\). Use \(B>E_1+5\). The comparison norm has every fixed logarithmic saving since \(p_{\min}\geq\exp(L^\alpha)\) and \(\log Y\gg L^\alpha\). In the unlinked constant term the high-shell \(A_0>E_1+\beta+12\) supplies the saving, and in the linked raw term \(\jmath k/2>E_1+12\) absorbs the scalar loss, with both choices fixed before \(K_0\). Together with the uncolored norm events, proved at a stronger block precision to allow the fixed overlap bounds, this yields the asserted \(L^{-E}\) contraction. This step only uses high-shell choices.

On \(\mathcal E_{\mathrm{ext}}\), the birth measures, memory weights and endpoint norm in the first Fubini step remain valid pointwise for each exterior realization. The exterior marks increase the absolute row bound of [L, (11.8)] by at most \(L^{O(1)}\). Prescribing \(s\) internal birth values thus still yields \(\Delta^s\) with \(\Delta=\max_{i,q}\nu_i(q)\ll_k e^{-\lambda_1}\). The exterior multipliers are invariant under permutations of the inactive tuples, and the old Fourier flags in [O, (4.53)] depend only on internal birth choices. There are \(L^{O_k(1)}\) possible birth slots in \(\mathcal B\) by [L, (11.16)]. At rank \(l\) the coefficient mass is at most \(\mathcal B^{2l}\) and absolute row iteration at high rank gains \(\Delta^l\). At low rank at most \(2l\) transitions use modified weights and the crude norm, and each other transition uses the contraction of the compressed lift. These are the estimates of [L, (11.17)--(11.18)] and [O, §4.8, (4.44)--(4.55)]. With cutoff

\[
 l_0=\left\lceil C_*\frac{2R\log L}{\lambda_1}\right\rceil ,
 \qquad l_0\log L=o(R),
 \tag{26}
\]
choose \(C_*\) larger than twice the sum of the crude exponent and the prescribed moment precision. This absorbs the high-rank series since \(\mathcal B^2\Delta\leq e^{-\lambda_1/2}\) eventually. At low rank the losses from the crude norms and the coefficient mass are \(\exp(o(R))\). The bound \(\|b_0\|_2\leq1\) then gives a distinct-birth path form of size \(O(L^{-2R(E_0+1)})\) on \(\mathcal E_{\mathrm{ext}}\) with the fixed transition precision \(E=E_1=E_0+5\).

On \(\mathcal E_{\mathrm{ext}}^c\) use the unmarked absolute row and column estimates [L, (11.8)] on every edge and \(\|b_0\|_2\leq1\). Each exterior occurrence has a deterministic sum of absolute weights bounded by \(2F\leq2Q\). The full absolute path form for the \(4R\) exterior occurrences is at most \((2Q)^{4R}L^{O(R)}=\exp(O(L^{\varrho+\theta}))=\exp(o(L))\), even after restricting to distinct births. Its expectation over the bad event is consequently \(\exp(-\Omega(L\log L))\ll L^{-2ER}\) for any fixed \(E\). This estimate and the good-event bound control the exterior expectation in \(\mathcal I_R\). \(\square\)

## 6. Core Lemma 6: full-coset transfer and endpoint interpolation

**Lemma 6.1.** Use (5), (9), and a Type II box with \(M,N\geq x^\nu\) for a fixed \(\nu>0\) and \(X_0=MN\asymp x\). In the high-shell off-diagonal minor form, expand the \(2R\)-edge moment before transferring it to the full matrix Haar model of Lemma 5.1. The normalized transfer and boundary errors are \(O(x^{-\eta+o(1)})\) for some fixed \(\eta>0\). Deletion of either bad endpoint in the one-edge form costs \(O_A(X_0Y L^{-A})\) after the usual \(D\)-summation. The high-shell weighted Type II estimate is \(O(xL^{-A_{\mathrm{hi}}})\), uniformly in the shell and exterior residue assignment.

**Proof.** The physical operator is [L, (9.7)--(9.13)] with the off-diagonal product of exterior indicators inserted into its edge kernel and with the two unit tests in (19). The same identity producing the list weights works with this multiplier, since at physical endpoints the multiplier depends on \(mn,rs\) independently of the choice of auxiliary primes. The exceptional list estimate [L, (9.14)] is relative to the unweighted candidate list mass. Multiplying by the conditioned two-endpoint absolute bound from the strip and cofactor counts in Lemma 2.2 and using \(Y^{-1}L^{3A_0}\) on the comparison part preserves arbitrary logarithmic precision. The physical \(p\ne p'\) sum is symmetric under exchanging endpoints and conjugation. Thus the operators obtained by the one-sided goodness deletions, and then by compression to two good endpoints, have the adjoint relation of [L, (9.18)--(9.20)] and the compressed operator is self-adjoint. The endpoint norm bounds (9.21) of [L] apply with the fixed coefficient exponent \(C_{\mathrm{hi}}\). The exterior factor stays in the kernel.


Expand the path moment in relative primitive vectors \(\mathsf w_j\) with \(\mathsf w_0=\mathsf w_{2R}=(1,0)\), as in [L, (10.3)--(10.4)]. The two exterior occurrences per edge give at most \(4R\) distinct query primes. In each term let \(S_0\) be the squarefree internal product and let \(S\) be the radical of its product with all query primes occurring in that term. Then
\[
 S\leq S_0(2Q)^{4R}=x^{o(1)},\quad
 \log S_0+\log\mathfrak W_R
 \ll_k L^{\varrho+\beta+\jmath+o(1)}=o(L),\quad
 4R\log(2Q)=O(L^{\varrho+\theta})=o(L).
 \tag{27}
\]
Here \(\mathfrak W_R\) bounds the old absolute path weights. The additional sum over exterior choices and the full pointwise bounds on all label factors contribute at most \((2Q)^{4R}\) times a fixed constant to the power \(R\). A repeat of an exterior prime contributes only one factor to \(S\). In particular one must average its entire product of local tests against a single matrix.

Set \(U=DYM\), \(V_0=N\). Apply [LWW, Appendix A, Lemma A.1, (A.1)] to the normalized root completion on each real box in \([1,16]\times[1,2]\times[0,1]\), using the determinant sign change in [L, Corollary 10.1]. For a given full matrix class modulo the squarefree \(S\), the normalized discrepancy is \(O(S^2\min(U,V_0)^{-1/100})\). Since \(|{\rm SL}_2(\mathbb Z/S\mathbb Z)|\leq S^3\), summing all classes costs at most \(S^5\min(U,V_0)^{-1/100}\). The main term is normalized Lebesgue measure times the primitive density \(1/\zeta(2)\) and the uniform full-matrix distribution. CRT gives a full matrix at each exterior prime and a projective line at each internal prime. These families are independent because \(\mathcal P_{\mathrm{int}}\cap\mathcal P_F=\varnothing\) by the band deletion. Supplying unused primes with independent coordinates puts all finite path integrals on a common product space without increasing the CRT modulus of any individual path. The comparison is performed term by term in the expanded integer moment for an arbitrary fixed choice of \((\kappa_p,\rho_p)\). Once the comparison is made, the model moment \(\mathcal I_R\) is evaluated in the two Fubini steps of Lemma 5.1. First integrate the internal lines with the exterior family fixed and pass to the compressed lifetime lift. Then take the exterior expectation there. The good event \(\mathcal E_{\mathrm{ext}}\) belongs to the comparison model and does not enter the CRT arithmetic test at all primes simultaneously.

In each expanded path the new arithmetic tests are constant on the chosen matrix class, independently of the real mesh. The remaining position and good-state boundaries are those of [L, (10.5)--(10.6)] with bounded transverse derivatives from below and \(x^{o(1)}\) coordinate-boundary complexity. In particular the transported completion ratio depends on the relative vectors and the real completion parameter. Use mesh side \(h=x^{-\nu/8000}\), as in [L, Proposition 10.2]. The volume of boundary boxes is \(h x^{o(1)}\). Summing the arithmetic discrepancy over \(O(h^{-3})\) boxes, with the old path weight and the extra factors in (27), yields
\[
 \frac{\mathcal E_{\rm classes}+\mathcal E_{\rm boundary}}{DYMN}
 \ll h^{-3}x^{-\nu/1000+o(1)}+hx^{o(1)}
 =O(x^{-\eta+o(1)})\ll_E L^{-2ER}
 \tag{28}
\]
for fixed positive \(\eta\), using \(\varrho<1\). This proof also gives the normalized discrepancy for absolute one-edge counts with either bad endpoint, using the same argument with two exterior slots and without a return condition.

For the separate one-edge comparison, the exterior expected absolute product at fixed real parameters and fixed internal edge indices is \(O(1)\) when summed over the two exterior primes. Independence lets this bound multiply the internal line integral in the bad-state count. For distinct primes the bound is \(\ll\sum_{p\ne p'}1/(pp')\) by shear averaging. The same-prime terms, if included in a one-edge comparison, cost \(\ll\sum_p1/p\). Both are \(O(1)\) on a dyadic prime shell. Consequently the one-edge argument of [L, (10.8)] applies with the same bad-state measure \(O_k(e^{-c_{\mathrm{sep}}L^\alpha})\) from (9.17). To see the raw and comparison counts involved, at fixed starting vector there are \(O(1)\) second-coordinate lifts for the prescribed raw determinant. The comparison term has \(O(Y)\) possible determinants at kernel weight \(O(L^{3A_0}/Y)\) each. The normalized list mass remains at most one, \(V^{-(J+2)}\prod_i(\sum_{q\in{\cal P}_i}1/(q+1))^{J+2}\leq1\), using the actual \(V_i\). Multiply by the endpoint supremum bounds and use adjunction for a bad target. The one-edge discrepancy in (28) completes the arbitrary-precision deletion, with the \(O_k(L)\) outer \(D\)-summation absorbed by increasing the precision.

Let \(\mathsf A\) be the result of the compression in a fixed \(D\), with the endpoint counting vectors \(u_{\mathsf v}\) of [L, (9.22)]. For each fixed real root parameter, Lemma 5.1 bounds the contributions of both exterior events to \(\mathcal I_R\). Integrating over the real root parameters and applying (28) gives
\[
 {\cal T}_R/(DYMN)\ll L^{-2RE_0},\qquad
 {\cal T}_R=\sum_{\mathsf v}\langle u_{\mathsf v},\mathsf A^{2R}u_{\mathsf v}\rangle,
 \tag{29}
\]
with the normalization at the starting vector occurring once, as in [L, (11.6)]. The exterior masks leave the original determinant support unchanged. Thus two endpoints of a \(2R\)-edge path have determinant \(O(RDY)\), so for each primitive initial endpoint there are \(O(RDY)\) possible final vectors, by lifting along its primitive direction. Cauchy--Schwarz on the vectors \(\mathsf A^R u_{\mathsf v}\) gives \(\|\mathsf A^R f\|^2\ll RDY(\sup |f|)^2{\cal T}_R\), and spectral Hölder gives \(|\langle f,\mathsf A f\rangle|\leq\|f\|^{2-1/R}\|\mathsf A^R f\|^{1/R}\). Together with [L, (9.21)] and \(R^{1/(2R)}\ll1\), this reproduces (9.23) in the marked setting. In particular
\[
 \frac{|\langle f,\mathsf A f\rangle|}{DYMN}
 \ll L^{4C_{\mathrm{hi}}}(DY)^{1/(2R)}
       \left(\frac{{\cal T}_R}{DYMN}\right)^{1/(2R)},\qquad
 (DY)^{1/(2R)}
   =\exp\!\left(O_k(L^{\beta+\jmath-\varrho})\right)=O_k(1).
 \tag{30}
\]
With the fixed high-shell choice \(E_0>U_{\mathrm{hi}}+4C_{\mathrm{hi}}+2\), formula (30) and the decompositions [L, (9.13), (9.20)] give \(O(X_0YL^{-U_{\mathrm{hi}}})\) for the minor form. The equal-exterior-prime part was removed by Lemma 4.1 at a cost of the same size by the fixed choice of \(K_0\).


Finally let \(\mathfrak S_{Y,W}(q)\) be the weighted cofactor sum of [L, (6.8)--(6.9)] with \(W(mn)\) in its endpoint. Then \(Q_Y=V^{-2}\sum_q|\mathfrak S_{Y,W}(q)|^2\). The coefficients left by the Ramaré extraction have modulus at most one, so Cauchy--Schwarz bounds the \(Y\) contribution to the linear Type II form by \(O_k((X_0Q_Y/Y)^{1/2})\). Combine Lemma 3.1 and the minor estimate at precision \(U_{\mathrm{hi}}=2A_{\mathrm{hi}}+20\) before taking the square root. The weighted extraction error has arbitrary logarithmic precision by Lemma 2.2. Truncated Perron on half-integer endpoints [L, Proposition 7.1] contributes \(O(L)\) to the norm of the integration kernel. The coefficients of the finite Dirichlet polynomial are bounded by a fixed power of \(L\) times \(\tau(u)|W(u)|\). The trivial pointwise bound \(|W(u)|\leq Q=x^{o(1)}\) suffices for the Perron truncation at height \(x^3\), since the original truncation error has a fixed power saving. The common imaginary twist stays in the fixed-power time range of Lemma 3.1. The Type II decomposition of [L, Corollary 7.2] has \(O(L^2)\) boxes, with both sides at least \(W_0^2/2\). The remaining dyadic and Perron losses are absorbed by the buffer in \(U_{\mathrm{hi}}\), giving \(O(xL^{-A_{\mathrm{hi}}})\) in each high shell. \(\square\)

### 6.1. Low-shell Type II estimates

Fix \(3\leq p<L^{K_0}\) with \(p\leq Q\) and use the full bank and the low-shell patterns. Expand the congruence in the linear Type II sum before any Cauchy--Schwarz step. Since \(\kappa_p\) is a unit, Dirichlet character orthogonality gives
\[
 {\bf1}_{u\equiv\kappa_p\ (p)}
 =\frac1{p-1}\sum_{\chi\bmod p}\overline{\chi(\kappa_p)}\,\chi(u).
\]
Here characters are extended by zero on \(p\mid u\), so those terms contribute zero on both sides. The coefficients, including \(\rho_p\), have total absolute value at most one for a fixed \(p\) in each orientation. Allowing both orientations gives at most two, and at most \(2L^{K_0}\) over all the low primes.

For \(u=mn\) the twist separates as \(\chi(m)\chi(n)\). The second factor preserves the boundedness of the coefficients of \(n\), while the first preserves the rough support and coefficient bound on the \(m\)-side. On the major arcs in [L, §8], the character in the rough \(m\)-sum has modulus dividing \(pq\), where the rational denominator \(q\leq L^{A_{0,\mathrm{low}}}\). Thus [L, Proposition 8.1] applies with fixed modulus exponent \(A_{0,\mathrm{low}}+K_0\). In the complementary time ranges the mean-square bounds in the proof of [L, Proposition 8.2] apply to the twisted coefficients. On the minor arcs [L, Proposition 9.1] uses only rough support and logarithmically bounded coefficients. These give quadratic-form precision \(U_{\mathrm{low}}\) with the independent low-shell choices in the table. The saving used in Proposition 8.1 is selected within the major-arc proof after fixing that modulus exponent.

Apply the Cauchy--Schwarz and Perron steps of [L, Proposition 7.1] to a single twisted sum with target \(B_{\mathrm{low}}\), using the reflected version for \(\sigma=-1\) [L, Corollary 7.2 and Remark 11.1]. This gives \(O(xL^{-B_{\mathrm{low}}})\) in each Type II box. The \(O(L^2)\) boxes and at most \(L\) patterns, with the low-shell truncations at exponent \(C_{\mathrm{low}}\), leave \(O(xL^{-A_{\mathrm{low}}})\) when summed over the low-shell patterns for each twist. Summing the linear character coefficients yields \(O(xL^{-A})\) over all low primes.

## 7. Completion of the proof

Split the correlation into low primes \(3\leq p\leq Q\) with \(p<L^{K_0}\) and high primes \(L^{K_0}\leq p\leq Q\). Apply [L, (7.9)] in the two orientations, using the low bank for every low prime and the retained bank for each high shell. The coefficient depending on the smooth divisor is either one or the exceptional indicator, as in [L, (7.8)], and in either case has absolute value at most one. Insert (4) in the weighted Vaughan decomposition. In the high branch Lemma 2.2 gives Type I and Lemma 6.1 gives Type II, each with precision \(A_{\mathrm{hi}}\). The at most \(L\) patterns and \(O(1+\log Q)\) shells leave \(O(xL^{-A})\) in total. In the low branch Lemma 2.2 gives Type I at precision \(A_{\mathrm{low}}\) for each prime, allowing the sum over at most \(L^{K_0}\) primes, and the preceding low-shell argument gives \(O(xL^{-A})\) for Type II after the linear character summation. These are the two bounds for the typical terms.

The exceptional decompositions use the same \(\alpha,\beta\) in both branches. Their double-exceptional terms are \(O(xL^{-2(\beta-\alpha)+o(1)})\): the singleton low-prime sieve counts use \(\sum_{p<L^{K_0}}1/p=O(\log L)\), and the high shells use Lemma 2.2 with the CRT conditions and \(\sum_{p\leq Q}1/p=O(\log L)\). The strict inequality \(2(\beta-\alpha)>b\) absorbs this error. The high shell cutoff is fixed before the low parameters are selected. Thus for every assignment of \(a_p\in{\cal R}_p\) and \(|\rho_p|\leq1\), and every \(I\subset[x,2x]\),

\[
 \left|\sum_{\substack{3\leq p\leq Q\\p\ {\rm prime}}}\rho_p
       \sum_{\substack{n\in I\cap\mathbb Z\\n\equiv a_p\ (p)}}
                            \mu(n)\mu(n+1)\right|
 \ll xL^{-b}.
 \tag{31}
\]
Here \(b<2(\beta-\alpha)\) absorbs the fixed powers of \(\log L\). Each moduli family may be chosen as a subset of the stated cutoff.

For each \(p\) independently choose a residue attaining the maximum and a phase turning its correlation into a nonnegative real number. The estimate (31) is uniform in this one assignment and gives the summed maximum. By Lemma 2.1 pass to the prefix. For \(0<\varepsilon<2(1-\theta)\) take \(b=2(1-\theta)-\varepsilon\). For larger \(\varepsilon\) use any smaller positive \(\varepsilon\) in the result just obtained. This proves Theorem 1. \(\square\)

## 8. Other multiplicative functions and shifts

The marked operator and finite-field counting are formulated so that their dependence on the shift is visible. Extending to a fixed \(|h|\geq2\) would require tracking \(\kappa_p(\kappa_p+h)\) and the corresponding fixed-column coefficients in both orientations, treating exterior and internal primes dividing \(h\), and rechecking the exceptional endpoints and the determinant kernel with the shift in its phase. The appropriate starting range has both arguments positive. The classification of nondegenerate residues would have to follow that new shift.

For \(h=-1\), restrict to \(n\geq2\) so both arguments are positive. The substitution \(m=n-1\) sends the residue \(a\) to \(a-1\) modulo \(p\), and maps \(a\not\equiv0,1\pmod p\) bijectively onto \(a-1\not\equiv0,-1\pmod p\). It gives the \(h=1\) correlation with upper cutoff \(m\leq X-1\). Extending to \(m\leq X\) adds at most one term in each residue sum and costs \(O(Q)\) after summing over the moduli.

For Liouville one must supply the complete-multiplicativity version of the arithmetic reduction and the corresponding rough character cancellation and Type I inputs. Alternatively, the identity \(\lambda(n)=\sum_{d^2\mid n}\mu(n/d^2)\) produces pairs of scaled linear forms, which require a uniform two-form result and a quantitative square-divisor tail after summing the exterior moduli. Theorem 1 asserts the Möbius bound for the consecutive pair.

## References and input versions

- **[L]** Jared Duker Lichtman, *Improved bounds for the binary Chowla conjecture*, arXiv:2611.28392v1, 20 November 2026. This version supplies §§3--11, in particular (3.1), Lemmas 4.1 and 5.4, Propositions 5.2, 5.5, 7.1, 7.3, 8.1, 8.2 and 9.1, Lemmas 9.2--9.5, Proposition 10.2, and the transition bounds (11.8)--(11.18). [Versioned text](https://arxiv.org/html/2611.28392v1).
- **[LWW]** Guangshi Lü, Zhiwei Wang and Jie Wu, *On the Hardy--Littlewood--Chowla conjecture*, arXiv:2610.20242v1, 14 October 2026. Used at Proposition 2.2 and (2.11), §4.4 (4.42)--(4.46), §5 (5.2), (5.13)--(5.16), and Appendix A, Lemma A.1 (A.1). [Versioned text](https://arxiv.org/html/2610.20242v1).
- **[O]** OpenAI, *The Poisson--Dirichlet law for prime predecessors*, release dated 24 September 2026, the preprint identified as [L, reference 19]. Used at Lemma 2.2, (2.3), and §§3--4, especially §4.8 (4.44)--(4.55). The pinned PDF has 74 pages and SHA-256 `4b54d35506a1928022ac21e6d270d30f6533423ddc5990975270a1e39a87bce7`. [Fixed-commit release PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf).
- **[MV]** M. Ram Murty and Akshaa Vatwani, *A remark on a conjecture of Chowla*, J. Ramanujan Math. Soc. **33** (2018), 111--123, Proposition 3. [Published edition](https://www.mathjournals.org/jrms/2018-033-002/2018-033-002-001.html).
- **[AR]** Juan Arias de Reyna, *Explicit van der Corput's \(d\)-th derivative estimate*, arXiv:2407.02094v1, 2 July 2024, (2) and Theorem 11. [Versioned text](https://arxiv.org/html/2407.02094v1).
- **[Tr]** Joel A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*, arXiv:1004.4389v7, 15 June 2011, Theorem 1.6 and Remark 6.3. [Versioned PDF](https://arxiv.org/pdf/1004.4389v7).
- **[FI]** John Friedlander and Henryk Iwaniec, *Opera de Cribro*, American Mathematical Society Colloquium Publications **57**, 2010, Theorem 6.9, the fundamental-lemma input in [L, Lemma 4.1].


## Appendix A. Verified Lean certificate

The finite certificate and its independently compiled audit were checked with Lean 4.36.0. The module `lean/FareyGoldbach/SubexponentialChowlaBV.lean` has 866 lines, 49 explicitly authored public top-level declarations, 35 public theorems, and 174 owned constants. It is included in `lean/FareyGoldbach.lean`, which imports 81 modules. The independent audit `lean/tests/RouteP28Audit.lean` has 250 lines.

| Certificate artifact | SHA-256 |
| --- | --- |
| `lean/FareyGoldbach/SubexponentialChowlaBV.lean` | `58c57753097607fc754aa25a670baf4f5c5d1b3d6d0b4e9ddc8e10719e2c76b8` |
| `lean/tests/RouteP28Audit.lean` | `ab0fc2b11f95665f9eb604bc896469d45cc8e25b3b52f46d86d04624792689f7` |
| Ordered list of the 49 audit `#check` lines | `e48902caa99b97f66b64e2c6e0b646a26aaccf2e9da178ac401c5be70e8273fb` |

To reproduce the signature-list digest, extract all 49 `#check` lines from `lean/tests/RouteP28Audit.lean` in source order, retain their original indentation and punctuation, join them with LF, and encode the result in UTF-8 without a terminal newline before hashing.

The recorded verification commands, run from `lean/`, all exited with code 0.

| Verification command | Recorded result |
| --- | --- |
| `lake --log-level=error build +FareyGoldbach:olean` | 81 modules; 19,388 jobs |
| `lake env lean -DwarningAsError=true --trust=0 -R tests -o .lake/build/lib/lean/RouteP28Audit.olean tests/RouteP28Audit.lean` | `P28_LOCKED 49 declarations, 35 theorems, 174 owned constants` |
| `lake env leanchecker FareyGoldbach.SubexponentialChowlaBV` | Core certificate replayed |
| `lake env leanchecker RouteP28Audit` | Independent audit replayed |

The audited transitive dependencies lie in the kernel axiom whitelist `{propext, Classical.choice, Quot.sound}`. The source scan recorded zero occurrences of the forbidden constructs `sorry`, `axiom`, `admit`, `unsafe`, `native_decide`, and `partial`.

| Block | Formalized content | Lines in the core module |
| --- | --- | --- |
| 1 | Pareto parameters and dyadic prefix aggregation | 18–216 |
| 2 | Finite-field shear orbits and doubly unit-projected marks `cStar` | 219–387 |
| 3 | Nondegenerate residue classes and same-prime diagonal algebra | 389–429 |
| 4 | Random bipartition exact \(1/4\) off-diagonal identity | 432–499 |
| 5 | Finite matrix Schur and Gram/variance bounds | 502–577 |
| 6 | Separated-band collision count, fourth-power expansion, and \(\tau_5\) divisor grouping | 580–704 |
| 7 | Conditioned end-to-end assembly (`subexponential_prime_chowla_bv_of_inputs`, `sqrt_log_prime_chowla_bv_of_inputs`) | 707–864 |

The left endpoint convention of Lemma 2.1 supplies exactly \(X/(\log X)^2\leq x\), the cutoff hypothesis of `dyadic_cutoff_rescale` on core source lines 93–96. Its condition \(16\leq\log X\) holds for the sufficiently large cutoffs in the proof.

Blocks 1–6 certify finite algebraic, combinatorial, matrix, and parameter results without assuming external analytic estimates. Block 7 explicitly takes the analytic-input structure `SubexpChowlaBVAnalyticInputs`. The estimates supplied to that structure are addressed by Core Lemmas 1–6 in the main text. The kernel certificate verifies the implications from those inputs to the final bounds.

## Appendix B. Exact finite diagnostics

The calculations below use rational arithmetic. The parameter grid is a check of (6)--(7). The algebraic proof covers the full real parameter interval. The Haar test uses fixed determinant \(1\) and every nonzero target. The unprojected columns omit the doubly unit projection and use the parenthesized convention in (19), including its unit condition on the principal subtraction. The resulting means are given in (21). The values \(3/40\) and \(-1/120\) occur at \(p=11\). The tests also check the exact projected absolute means and the directed color identity before summing over all ordered pairs.

The parameter test covered 500 values and had overall minimum margin \(1/168000\). The following rows are the printed samples, with margins in the order of (7).

| \(\theta\) | \(b\) | \(\delta\) | First | Second | Third | Fourth |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(1/2\) | \(19/20\) | \(1/168\) | \(1/336\) | \(5/336\) | \(1/168\) | \(1/40\) |
| \(3/4\) | \(19/40\) | \(1/336\) | \(1/672\) | \(341/672\) | \(1/336\) | \(1/80\) |
| \(9/10\) | \(19/100\) | \(1/840\) | \(1/1680\) | \(1349/1680\) | \(1/840\) | \(1/200\) |
| \(999/1000\) | \(19/10000\) | \(1/84000\) | \(1/168000\) | \(167669/168000\) | \(1/84000\) | \(1/20000\) |

| \(p\) | Matrices | Raw mean, resonant | Raw mean, nonresonant | Projected mean | Projected absolute mean |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 120 | \(1/8\) | \(-1/24\) | \(0\) | \(1/5\) |
| 7 | 336 | \(5/48\) | \(-1/48\) | \(0\) | \(5/28\) |
| 11 | 1320 | \(3/40\) | \(-1/120\) | \(0\) | \(3/22\) |

| Colorings | Ordered pairs | Full directed sum | Mean colored sum | Ratio |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 12 | \(163/385\) | \(163/1540\) | \(1/4\) |

The following standalone script produced the tables and terminated with `All assertions passed.`

```python
from fractions import Fraction as F
from itertools import product

gaps_min = None
parameter_rows = []
for i in range(500, 1000):
    theta = F(i, 1000)
    h = 1 - theta
    b = F(19, 10) * h
    delta = min(h / F(21, 10), (2*h - b) / F(42, 10)) / 2
    rho, beta, j, alpha = h-delta, h-2*delta, delta/2, delta/10
    zeta = (1 + max(theta, beta)) / 2
    gaps = (rho-beta-j, 1-rho-beta-j, 1-rho-theta, 2*(beta-alpha)-b)
    assert gaps == (delta/2, 2*theta-1+5*delta/2, delta,
                    2*h-21*delta/5-b)
    assert all(g > 0 for g in gaps)
    assert 0 < alpha < beta < F(1, 2) and beta < zeta < 1 and theta < zeta
    assert j > 0
    gaps_min = min(gaps) if gaps_min is None else min(gaps_min, *gaps)
    if i in (500, 750, 900, 999):
        parameter_rows.append((theta, b, delta, *gaps))
print("Parameter grid size:", 500, "minimum gap:", gaps_min)
for row in parameter_rows:
    print(*(str(v) for v in row))

for p in (5, 7, 11):
    group = [v for v in product(range(p), repeat=4)
             if (v[0]*v[3]-v[1]*v[2]) % p == 1]
    assert len(group) == p*(p*p-1)
    rows = {}
    for k in range(1, p):
        raw, projected = [], []
        for x, xp, y, yp in group:
            u = x*yp % p
            hit = (u == k)
            # The unprojected centering subtracts 1/(p-1) on u != 0.
            value = F(hit) - F(u != 0, p-1)
            raw.append(value)
            projected.append(value if x*xp % p else F(0))
        raw_mean = sum(raw) / len(group)
        abs_mean = sum(map(abs, projected)) / len(group)
        assert sum(projected) == 0
        assert raw_mean == F(p-2 if k == 1 else -1, p*p-1)
        assert abs_mean == F(2*(p-2), p*(p+1))
        rows[k] = (raw_mean, F(0), abs_mean)
    print("SL2:", p, len(group), str(rows[1][0]), str(rows[2][0]),
          str(rows[1][1]), str(rows[1][2]))

primes = (5, 7, 11, 13)
left = (F(3, 5), -F(2, 7), F(5, 11), F(1, 13))
right = (-F(1, 5), F(3, 7), -F(7, 11), F(4, 13))
pairs = tuple((i, j) for i in range(len(primes))
              for j in range(len(primes)) if i != j)
full = sum(left[i]*right[j] for i, j in pairs)
colors = tuple(product((0, 1), repeat=len(primes)))
assert all(sum(c[i] == 0 and c[j] == 1 for c in colors)*4 == len(colors)
           for i, j in pairs)
mean = sum(sum(left[i]*right[j] for i, j in pairs
               if c[i] == 0 and c[j] == 1) for c in colors) / len(colors)
assert mean * 4 == full
print("Bipartition:", len(colors), len(pairs), full, mean, mean/full)
print("All assertions passed.")
```
