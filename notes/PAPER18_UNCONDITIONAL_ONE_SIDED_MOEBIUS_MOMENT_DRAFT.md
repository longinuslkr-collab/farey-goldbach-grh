# An unconditional one-sided Möbius moment at vanishing height

## Abstract

We evaluate a one-sided Möbius twist of the full second moment of primitive Dirichlet \(L\)-functions of odd prime conductor \(q\). The Möbius polynomial has a hard cutoff at \(q(\log q)^k\), and the smooth height average has width \((\log q)^{-b}\). For \(1/2<b<1\) and \(0\le k<2(1-b)\), the main term is \(1\). The off-diagonal proof uses Shiu's estimate to discard outer blocks and a Möbius estimate for centered Siegel transforms on rectangular lattice orbits in the remaining blocks. The height average makes the aspect ratios summable with a cost of \((\log q)^b\). A finite Dirichlet polynomial on the shifted diagonal contour suffices to extract the main term. We also give a zero-height estimate for shorter cutoffs and an unconditional finite moment with a fixed positive displacement in the twist.

## 1. Statements and notation

Let \(q\) be an odd prime, \(\ell=\log q\), and \(\zeta_q(u)=(1-q^{-u})\zeta(u)\). Characters are extended by zero on multiples of \(q\). The star on a sum denotes primitive characters. Let \(\mathcal X_\epsilon(q)\) be the primitive characters with \(\chi(-1)=(-1)^\epsilon\), where \(\epsilon\in\{0,1\}\). Their numbers are \(N_0=(q-3)/2\) and \(N_1=(q-1)/2\).

For a real \(X\ge1\) define
$$
P_X(s,\chi)=\sum_{d\le X}\frac{\mu(d)\chi(d)}{d^s}.
$$
All intervals in the twist are sharp, including the endpoint \(d=X\) when \(X\) is an integer. For even \(w\in C_c^\infty(\mathbb R)\) with \(\int_{\mathbb R}w(u)\,du=1\), write \(w_\tau(t)=\tau^{-1}w(t/\tau)\) and
$$
\mathcal M(q,X;w_\tau)=
\frac1{q-1}\sum_{\chi\bmod q}^{*}P_X(1/2,\chi)
  \int_{\mathbb R}w_\tau(t)|L(1/2+it,\chi)|^2\,dt .
$$

**Theorem 1.** Fix \(1/2<b<1\) and \(0\le k<2(1-b)\). With \(\tau=\ell^{-b}\) and \(X=q\ell^k\), as \(q\) tends to infinity through odd primes,
$$
\mathcal M(q,X;w_\tau)
=1+O_{w,b,k}\!\left(\ell^{1-2b}+\ell^{\,b+k/2-1}\log\ell\right)
$$
unconditionally. For \(b=2/3,\ k=1/3\) the cutoff is \(q\ell^{1/3}\) and the error is \(O_w(\ell^{-1/6}\log\ell)\).

**Proposition 2.** The following estimates are unconditional.

1. At \(t=0\), for \(X=q\ell^{-A}\) with \(A>4\),
   $$
   \frac1{q-1}\sum_{\chi\bmod q}^{*}P_X(1/2,\chi)|L(1/2,\chi)|^2
   =1+O_A\!\left(\sqrt{X/q}\,\ell^2\right).
   $$
2. Fix \(0<\eta<1/2\). For \(\Re a=\Re c=1/2\), \(\Re s=1/2+\eta\), and independent heights bounded by \(C\log q\), the parity-\(j\) average of \(P_X(s,\chi)L(a,\chi)L(c,\bar\chi)\), normalized by \(q-1\), has the two-term main expression
   $$
   \frac{N_j}{q-1}
   \left[
     \frac{\zeta_q(a+c)}{\zeta_q(s+c)}+
     X_{q,j}(a)X_{q,j}(c)\frac{\zeta_q(2-a-c)}{\zeta_q(s+1-a)}
   \right],
   \qquad
   X_{q,j}(u)=\left(\frac q\pi\right)^{1/2-u}
   \frac{\Gamma((1-u+j)/2)}{\Gamma((u+j)/2)}.
   $$
   The bracket is continued through \(a+c=1\). For \(1\le X\le q^K\) with \(C,K\) fixed, the error is
   $$
   O_{\eta,C,K,\varepsilon}\!\left(
   q^\varepsilon[X^{-\eta}+q^{-1/2}X^{1/2-\eta}+q^{-\eta}]\right)
   \qquad(\varepsilon>0).
   $$
   In particular, \(X=q^{1+\delta}\) has a power-saving error for \(0\le\delta<2\eta/(1-2\eta)\) and sufficiently small \(\varepsilon\).

The choice of the \(2/1\) kernel and the gamma multipliers follows Paper 10. Paper 11 studies a mollifier on each side. Theorem 1.1 of Bui–Pratt–Robles–Zaharescu uses \(\lvert A(\chi)\rvert^2\). The expansion has two summation indices with the same cutoff \(q^\kappa\). For the centered lattice sums we use the congruence-cover and sieve method of Paper 17 and establish its uniformity in the rectangle, the scale and the number of periods. [Bui–Pratt–Robles–Zaharescu, Theorem 1.1](https://arxiv.org/html/1808.10803v1#S1)

Throughout, powers of positive reals use the real logarithm. The symbol \(\ll\) allows constants depending on fixed parameters. Statements with arbitrary logarithmic savings are for each fixed savings exponent, with the auxiliary parameters chosen accordingly.

## 2. The product functional equation and height weights

For \(\chi\in\mathcal X_\epsilon(q)\) let
$$
\Lambda(u,\chi)= (q/\pi)^{(u+\epsilon)/2}
  \Gamma((u+\epsilon)/2)L(u,\chi).
$$
This completed function is entire and satisfies
\(\Lambda(u,\chi)=\omega_\chi\Lambda(1-u,\bar\chi)\), with
\(\omega_\chi=i^{-\epsilon}\mathfrak g(\chi)/\sqrt q\) for the Gauss sum \(\mathfrak g(\chi)\). Its product with the root number of \(\bar\chi\) is \(i^{-2\epsilon}\chi(-1)=1\) by \(\mathfrak g(\chi)\mathfrak g(\bar\chi)=\chi(-1)q\). Thus the normalized product
$$
\mathcal L_\epsilon(s,t)=
\frac{\Lambda(1/2+it+s,\chi)\Lambda(1/2-it+s,\bar\chi)}
     {(q/\pi)^{1/2+\epsilon}\prod_{\pm}\Gamma((1/2+\epsilon\pm it)/2)}
$$
is even in \(s\). The conductor exponent after normalization is \(s\) and is independent of \(t\). Set
$$
G(s)=e^{s^2},\qquad
\gamma_\epsilon(s,t)=
\prod_{\pm}\frac{\Gamma((1/2+\epsilon\pm it+s)/2)}
                  {\Gamma((1/2+\epsilon\pm it)/2)},\qquad
V_\epsilon(x,t)=\frac1{2\pi i}\int_{(2)}
  G(s)\gamma_\epsilon(s,t)(\pi x)^{-s}\,\frac{ds}{s}.
$$
Move the integral of \(G(s)\mathcal L_\epsilon(s,t)/s\) from \(2\) to \(-2\). The residue is \(|L(1/2+it,\chi)|^2\). On the horizontal segments one may reflect completed \(L\)-factors with real part below \(1/2\), whereupon Stirling's formula and polynomial vertical-strip bounds give at most exponential growth in \(|\Im s|\). The Gaussian makes those segments vanish. Evenness makes the integral on \(-2\) the negative of the one on \(2\), so the residue equals twice the integral on \(2\). Absolute convergence there gives
$$
|L(1/2+it,\chi)|^2=
2\sum_{m,n\ge1}\frac{\chi(m)\bar\chi(n)}{\sqrt{mn}}
  e^{it\log(n/m)}V_\epsilon(mn/q,t). \tag{2.1}
$$

Put
$$
K_\epsilon(m,n)=\int_{\mathbb R} w(u)
 e^{i\tau u\log(n/m)}V_\epsilon(mn/q,\tau u)\,du .
$$
Let \(u\) range over a compact interval containing the support of \(w\). On each fixed Mellin line \(\Re s=a\) with \(a>0\) or \(a=-1/8\), all gamma arguments in the quotients have positive real part. Uniform Stirling estimates in these half-strips, or Cauchy estimates in a fixed small complex neighborhood of the bounded real \(t=\tau u\), bound every fixed \(t\)-derivative of \(\gamma_\epsilon(a+iv,t)\) by a polynomial in \(1+|v|\) times at most \(e^{C|v|}\). Multiplication by \(G(a+iv)\) absorbs both factors, including the powers of \(s\) produced by logarithmic \(x\)-derivatives. The identity \(\partial_u^j=\tau^j\partial_t^j\) on the gamma-dependent term incurs no \(\log q\) loss. In moving the weight integral to \(-1/8\), its residue at \(s=0\) is \(1\) for every \(u\), and all positive-order \(u\)- or \(x\partial_x\)-derivatives of that residue vanish. Hence for \(x\le1\) the weight is \(1+O(x^{1/8})\) and each positive-order mixed derivative is \(O(x^{1/8})\). For \(x\ge1\) the line \(a=A_0\) gives \(O(x^{-A_0})\) for the weight and these derivatives.

On a dyadic rectangle \(m\asymp M,\ n\asymp N\), integration by parts in \(u\) now gives the bound
$$
 W_{M,N}=(1+MN/q)^{-A_0}
           (1+\tau|\log(N/M)|)^{-B_0} \tag{2.2}
$$
up to constants depending on \(w,A_0,B_0\). It also bounds any fixed Euler derivatives in \(m,n\). Differentiating the phase in either variable produces powers of \(\tau u\), and the \(u\)-derivatives of these factors are bounded. The logarithms \(\log(n/m)\) and \(\log(N/M)\) differ by a bounded amount on the rectangle. These estimates remain valid at any fixed derivative order and justify the dyadic localization below.

For units \(dm,n\bmod q\), the exact coefficient after the factor \(2\) in (2.1) is
$$
\frac{2}{q-1}\sum_{\chi\in\mathcal X_\epsilon(q)}
   \chi(dm)\bar\chi(n)
=\mathbf1_{dm\equiv n}
   +(-1)^\epsilon\mathbf1_{dm\equiv -n}
   -\frac{2\mathbf1_{\epsilon=0}}{q-1}. \tag{2.3}
$$
Indeed one inserts \((1+(-1)^\epsilon\chi(-1))/2\) into the full character sum and subtracts the principal character in even parity. Terms with \(q\mid dmn\) vanish before using this identity. We take \(dm=n\) from the positive congruence term as the true diagonal and keep the principal subtraction with the other terms.

Use a smooth dyadic partition of unity on the positive \(m,n\) axes with fixed scaled derivative bounds. Take \(M,N=2^j\) with \(j\ge0\) for the positive integers, allowing a modified first cutoff. Denote the rescaled cutoffs by \(\psi_M,\psi_N\), each supported in \([1/2,2]\). Restrict \(d\) to disjoint intervals \([D,2D)\) intersected with \(d\le X\). On a block define the normalized profile
$$
\phi(x,y)=\psi_M(x)\psi_N(y)(xy)^{-1/2}
  K_\epsilon(Mx,Ny)/W_{M,N}. \tag{2.4}
$$
The profile is extended by zero, and all its fixed-order derivative bounds are uniform by (2.2). The weight of a pair \(m,n\) is exactly \(W_{M,N}\phi(m/M,n/N)/\sqrt{MN}\). Fixed support constants in the dyadic scales only affect the implied constants, and the lattice argument permits a complex-valued profile.

## 3. Dyadic estimates for the off-diagonal

Remove \(dm=n\) from the positive congruence of Section 2, and keep the whole principal subtraction. Use dyadic scales \(D,M,N\), with \(d\in[D,2D)\) and with the smooth profiles of \(m,n\) supported in \([M/2,2M]\), \([N/2,2N]\), respectively. The cutoff \(d\le X\) stays in the interval for \(d\). Write \(U=DM\), \(z=MN/q\), and \(h=\log(N/M)\). The absolute size of a term on the block, before its congruence or principal coefficient, is
$$
      \ll \frac{W_{M,N}}{\sqrt{DMN}},
      \qquad W_{M,N}=(1+z)^{-A_0}(1+\tau|h|)^{-B_0}.
      \tag{3.1}
$$
With \(\tau=0\) we use the point value at \(t=0\) and set the second factor to one. All absolute counts below allow the support to straddle the integral endpoints. The coprimality restrictions can be dropped in an upper bound except where an application of Shiu requires a unit residue class.

### 3.1. A power-saving reduction

Fix \(\xi=1/100\). The blocks with \(MN>q^{1+\xi}\) contribute \(O_C(q^{-C})\) for any fixed \(C>0\), by taking \(A_0\) sufficiently large. Indeed, trivial counts give \(O(W_{M,N}\sqrt{DMN})\), the dyadic \(D\)-sum is \(O(\sqrt X)\), and at \(MN=2^j\) there are at most \(j+1\) scale pairs. The remaining geometric tail is
$$
 \ll_{A_0}\sqrt X\,\ell\, q^{A_0+(1+\xi)(1/2-A_0)}
 \qquad(A_0>1/2).
$$
Here and below \(X\le q\ell^k\) for some fixed \(k\ge0\).

For \(MN\le q^{1+\xi}\), an off-diagonal congruence implies \(\max(U,N)\ge q/8\). In fact \(a=dm\) lies in \([U/2,4U]\), and \(|a-n|\ge q\) on the positive off-diagonal while \(a+n\ge q\) on the negative congruence. Fixing an integer in the shorter of the \(a,n\) ranges and counting the other integer in a prescribed residue class gives \(O(UN/q)\) eligible ordered pairs \((a,n)\). Each \(a\) has at most \(\tau_2(a)\ll_{\varepsilon}a^\varepsilon\) representations \(dm\), where \(\tau_2\) is the ordinary divisor function. The scale bound \(a\ll q^{2+\xi}\ell^k\) lets us write the resulting triple count as \(O_\varepsilon(q^\varepsilon DMN/q)\) with the exponent \(\varepsilon\) relabelled. The principal term has at most \(O(DMN)\) triples and coefficient \(O(q^{-1})\). Both bounds give the normalized block estimate
$$
      \ll_\varepsilon q^\varepsilon W_{M,N}\frac{\sqrt{DMN}}{q}.
      \tag{3.2}
$$
For \(D\le q^{9/10}\), the last factor is at most \(q^{-1/20+\xi/2}\). For \(MN\le q^{3/5}\), it is at most \(q^{-1/5}\ell^{k/2}\). These ranges together cost \(O(q^{-c})\) for a fixed \(c>0\), since there are \(O(\ell^3)\) blocks and \(\varepsilon\) can be chosen smaller than \(1/20-\xi/2\).

### 3.2. The Shiu estimate in the remaining blocks

We use the following specialization of Shiu's theorem. For fixed \(0<\alpha,\beta<1\), if \(x^\beta\le y\le x\), \(2\le h_0\le y^{1-\alpha}\), \(0<a_0<h_0\), and \((a_0,h_0)=1\), then
$$
 \sum_{\substack{x-y<n\le x\\ n\equiv a_0\bmod h_0}}
       \tau_2(n)\ll_{\alpha,\beta}\frac{y\log(2x)}{\varphi(h_0)} .
       \tag{3.3}
$$
The function \(\tau_2\) is nonnegative and multiplicative, satisfies \(\tau_2(p^j)=j+1\le 2^j\), and has the divisor bound \(\tau_2(n)\ll_\varepsilon n^\varepsilon\). Since \(\tau_2(p)=2\), the prime factor in Shiu's upper bound is \(O((\log(2x))^2)\) by Mertens' estimate. We apply (3.3) with \(h_0=q\), using the positive representatives of unit classes. [Shiu, Theorem 1](https://www.degruyterbrill.com/document/doi/10.1515/crll.1980.313.161/html)

Assume \(D>q^{9/10}\) and \(MN>q^{3/5}\). If \(M\ge q^{1/5}\), then \(U\ge q^{11/10}\). For each \(n\) coprime to \(q\), the possible \(a\)'s lie in the interval \(x-y<a\le x\) with \(x=4U+1\) and \(y=x-U/4\), in one unit class modulo \(q\) for each sign. In (3.3) take \(\alpha=1/20\) and \(\beta=3/10\). We have \(x^{3/10}\le y\le x\) and \(q\le y^{19/20}\) for large \(q\). The count with multiplicity is \(O(U\ell/q)\) per \(n\).

Suppose \(M<q^{1/5}\), so that \(N>q^{2/5}\). If \(N\ge q/8\), each \((d,m)\) contributes \(O(1+N/q)=O(N/q)\) choices of \(n\) for each sign. If \(N<q/8\), then \(0<n<q/4\) and the remaining possibilities have \(a=jq\pm n\), with \(j\ge1\). For the positive congruence, \(j=0\) is the removed equality and a negative \(j\) gives \(a<0\). For the negative congruence, positivity forces \(j\ge1\). In either case \(jq\asymp U\), because \(a\asymp U\) and \(n\le jq/4\). Thus there are \(O(U/q)\) eligible integers \(j\), with an empty contribution when no such \(j\) exists. For each \(j\), sign and fixed \(m\in[M/2,2M]\), the multiples \(a=dm\) in \(jq\pm[N/2,2N]\) number \(O(1+N/m)=O(N/m)\), since \(N>q^{2/5}\) and \(m\le2q^{1/5}\). Each such multiple determines \(d\) and \(n\). Summing over \(m\) uses \(\sum_{M/2\le m\le2M}m^{-1}=O(1)\), for a total of \(O(N)\) triples per \(j\) and \(O(UN/q)\) over \(j\). All cases give \(O(DMN\ell/q)\) for the congruence triples. Including the principal subtraction as in (3.2), their normalized absolute contribution is
$$
           \ll W_{M,N}\frac{\sqrt{DMN}}q\,\ell .
           \tag{3.4}
$$

### 3.3. The inner range

Fix \(\delta\in(0,1-b)\). For any fixed \(J>0\), we may restrict all the remaining blocks to
$$
 D\ge q\ell^{-K},\qquad
 \ell^{-K}\le z\le\ell^K,\qquad
 |h|\le\ell^{b+\delta},
 \tag{3.5}
$$
at cost \(O_J(\ell^{-J})\), by choosing \(K,A_0,B_0\) sufficiently large. To see this, write (3.4) as \(\ell\sqrt{D/q}\sqrt z\,W_{M,N}\). For each dyadic product \(MN\) there are \(O(\ell)\) aspect choices, and \(\sum_D\sqrt{D/q}\ll\ell^{k/2}\). With the height factor bounded by one, the cost of \(D<q\ell^{-K}\) is \(O(\ell^{2-K/2})\), because the full sum of \(\sqrt z(1+z)^{-A_0}\) over dyadic \(z\) is bounded. The small- and large-\(z\) tails cost \(O(\ell^{2+k/2-K/2})\) and \(O(\ell^{2+k/2-K(A_0-1/2)})\), respectively. The excluded aspect range has \(\tau |h|>\ell^\delta\) and costs \(O(\ell^{2+k/2-\delta B_0})\). These estimates give (3.5). Throughout (3.5) we have \(dm>n\), since \(n/m\ll \exp(\ell^{b+\delta})=q^{o(1)}\) and \(d\ge q\ell^{-K}\).

## 4. Rectangular lattices, cusp truncation and orbit sampling

Write \(G=\mathrm{SL}_2(\mathbb R)\), \(\Gamma=\mathrm{SL}_2(\mathbb Z)\) and \(\mathscr X=G/\Gamma\), with Haar probability \(m_{\mathscr X}\). A point \(g\Gamma\) is identified with the lattice \(g\mathbb Z^2\). Given \(M,N>0\), put
$$
z=\frac{MN}{q},\qquad r=\sqrt z,\qquad
A=\operatorname{diag}\big(\sqrt{N/M},\sqrt{M/N}\big),\qquad
g_{d,q}=\begin{pmatrix}q^{-1/2}&0\\dq^{-1/2}&q^{1/2}\end{pmatrix},
\qquad y_d=A g_{d,q}\Gamma .
$$
Fix \(K>0\) and \(0<\delta<1-b\). In this section and the next assume
$$
q\ell^{-K}\le D\le q\ell^k,\qquad
\ell^{-K}\le z\le\ell^K,\qquad
|\log(N/M)|\le\ell^{b+\delta}.
\tag{4.1}
$$
The estimates hold uniformly for every subinterval \(I\subset[D,2D]\), with either convention at either endpoint. The profiles \(\phi\) may be complex and vary with the parameters in a bounded subset of \(C_c^\infty((0,\infty)^2)\) with a common compact support. The corresponding reflected profiles \(\phi(x,-y)\) are also allowed. Write
$$
F_z(\mathcal L)=\sum_{v\in\mathcal L\setminus\{0\}}\phi(v/r),
\qquad
m_z=z\int_{\mathbb R^2}\phi,\qquad U_z=F_z-m_z.
$$

**Lemma 4.1 (centered rectangular estimate).** For every \(J>0\), under (4.1),
$$
\left|\sum_{\substack{d\in I\cap\mathbb Z\\q\nmid d}}\mu(d)U_z(y_d)\right|
\ll D z\frac{\log\ell}{\ell}+O_J(D\ell^{-J}).
\tag{4.2}
$$
The constants depend on the fixed parameters and on finitely many uniform profile seminorms. The proof of the lemma is completed in Section 5.

### 4.1. Balancing the rectangle

The determinant of \(A\) is one, and direct multiplication gives
$$
Aq^{-1/2}\binom{m}{n}
=r\binom{m/M}{n/N}.
$$
The vectors of \(g_{d,q}\mathbb Z^2\) are \(q^{-1/2}(m,n)\) with \(n\equiv dm\bmod q\). Thus \(F_z(y_d)\) is the weighted congruence sum with profile \(\phi(m/M,n/N)\). Reflection in the second coordinate of the profile gives the sum for \(dm\equiv -n\bmod q\) with the original positive-coordinate weight. The Haar integrals of a profile and its reflection are equal.

By Siegel's mean-value theorem,
$$
\int_{\mathscr X}F_z\,dm_{\mathscr X}=m_z,\qquad
\int_{\mathscr X}|F_z|\,dm_{\mathscr X}\le z\int_{\mathbb R^2}|\phi|\ll z .
\tag{4.3}
$$
Let \(\lambda(\mathcal L)\) be the length of a shortest nonzero vector. Choose a smooth nonnegative radial test \(\phi_0\) of compact support that equals one on the unit ball. The smooth height
$$
\mathcal H(\mathcal L)=1+\sum_{v\in\mathcal L\setminus\{0\}}\phi_0(v)
$$
satisfies \(\mathcal H\asymp1+\lambda^{-1}\). For the lower bound count multiples of a shortest vector. For the upper bound, extend a shortest primitive vector to a basis. Parallel lattice lines along the vector have spacing \(\lambda^{-1}\) and the points on each line have spacing \(\lambda\). A ball of radius \(R\) therefore contains \(O((1+R\lambda)(1+R/\lambda))\) lattice points. A nonzero point in the support of \(\phi(\cdot/r)\) requires \(\lambda\ll r\). On that event the constant term in the ball bound is \(O(r/\lambda)\), and \(\lambda\ll1\) follows from unimodularity. It follows that
$$
\left|\partial^j F_z(\mathcal L)\right|\ll_j z+\sqrt z\,\mathcal H(\mathcal L)
\tag{4.4}
$$
for every fixed order of Lie derivatives. Here \(\partial_Z f(x)=\left.\frac{d}{dt}f(\exp(tZ)x)\right|_{t=0}\) for a fixed Lie algebra basis. Differentiating inside the sum replaces \(\phi\) by bounded smooth profiles on the same compact support, since the derivatives insert linear vector fields in the scaled variable. This also proves smoothness by local finiteness. The same argument with \(\phi_0\) shows that its transform has derivatives \(O_j(\mathcal H)\). The height has compact sublevel sets by Mahler's criterion. Siegel's theorem applied to a ball of radius \(u\) gives \(m_{\mathscr X}\{\lambda\le u\}\ll u^2\).

### 4.2. The discrete cusp and a centered cutoff

For a shortest vector of \(y_d\) of length at most \(u\le1\), the integer coordinates before balancing satisfy
$$
|m|\le u\sqrt{qM/N},\qquad |n|\le u\sqrt{qN/M}.
$$
Both bounds are \(q^{1/2+o(1)}<q\), by (4.1). If \(q\nmid d\), both coordinates are nonzero since \(n\equiv dm\bmod q\). Each pair then determines one residue \(d\bmod q\), and the product of the two coordinate bounds is \(qu^2\). Counting nonzero integers by the corresponding floors gives
$$
\#\{d\bmod q:q\nmid d,\ \lambda(y_d)\le u\}\le4qu^2 .
\tag{4.5}
$$
The restriction to nonzero residues is necessary for this argument. The orbit is \(q\)-periodic because \(g_{d+q,q}=g_{d,q}\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)\).

Take a fixed smooth \(\chi\) between zero and one, equal to one on \([0,1]\) and zero on \([2,\infty)\). Take a fixed nonnegative \(\psi\in C_c^\infty(\mathscr X)\) with integral one. For \(T\) larger than a fixed constant put
$$
\chi_T=\chi(\mathcal H/T),\qquad
c_T=\int_{\mathscr X}\chi_T U_z\,dm_{\mathscr X},\qquad
G_T=\chi_T U_z-c_T\psi .
$$
The function \(G_T\) is compactly supported and has mean zero. From \(\int U_z=0\), the Haar cusp bound and (4.4),
$$
|c_T|\le \int_{\mathcal H>T}|U_z|\,dm_{\mathscr X}
\ll z/T^2+\sqrt z/T .
$$
We also have \(|c_T|\le \|U_z\|_1\ll z\) by (4.3), hence \(\|G_T\|_1\ll z\). For each fixed derivative order the sup norm of \(G_T\) is polynomial in \(T\), \(z\) and \(\sqrt z\). The derivatives of \(\chi_T\) of positive order occur only on \(\mathcal H\asymp T\), where the derivative bounds for \(\mathcal H\) apply.

By (4.5) and periodicity the number of nonzero-residue samples in \(I\) with height \(>v\) is \(O((q+D)v^{-2})\) for \(v\) above a fixed constant. Integrating this tail bounds the sum of \(\mathcal H\) over heights \(>T\) by \(O((q+D)/T)\). Including the centering term gives
$$
\sum_{\substack{d\in I\cap\mathbb Z\\q\nmid d}}|U_z(y_d)-G_T(y_d)|
\ll(q+D)\big(z/T^2+\sqrt z/T\big).
\tag{4.6}
$$
In view of \(q+D\ll D\ell^K\), one can choose \(T=\ell^t\), with \(t\) depending on \(K,J\), so that (4.6) is \(O_J(D\ell^{-J})\). All fixed-order derivative norms of \(G_T\) are then bounded by powers of \(\ell\).

The zero residue occurs at most once per segment of at most \(q\) consecutive integers. At \(y_0\) the vector \(q^{-1/2}A(1,0)^{\mathsf t}\) has length \(q^{-1/2+o(1)}\), so \(\mathcal H(y_0)\gg q^{1/2-o(1)}\). For large \(q\) this gives \(G_T(y_0)=0\). For the uncut transform \(F_z(y_0)=0\), since \(n\) is a multiple of \(q\) and the compact profile requires \(0<|n|\ll N<q\). The bound (4.6) was taken after excluding this residue. If a smooth sum requires its deletion, the cost is at most \(O((1+D/q)\|G_T\|_\infty)\), and for the chosen cutoff that cost vanishes.

### 4.3. Sampling sharp intervals and divisibility classes

Write \(a(v)=\operatorname{diag}(\sqrt v,1/\sqrt v)\) and \(u_x=\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)\). Conjugation by \(\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\) sends \(g_{d,q}\) to \(a(q)u_{d/q}\). We use the dimension-one case of Khalil–Luethi, Proposition 7.1. On its projective principal congruence cover of level \(L_0\), there are absolute \(\sigma>0,c\ge1\) and an integer \(j_0\) such that
$$
\frac{1}{L}\sum_{j=0}^{L-1}\Phi(a(L)u_{j/L}x)
=\int\Phi\,dm_x
+O\!\left([\Gamma(1):\Gamma(L_0)]^{1/2}\|\Phi\|_{C^{j_0}}
\max\{1,\operatorname{inj}(x)^{-c}\}L^{-\sigma}\right).
\tag{4.7}
$$
Here \(m_x\) is Haar probability on the component of \(x\), and \(C^{j_0}\) denotes a sum of sup norms of Lie derivatives. The proposition permits arbitrary positive integer \(L\) via its parameters \(p=L,m=1\). In particular we can pull tests back from the base quotient or, after the upper-unipotent conjugation, from \(\Gamma_0(L_0)\). At the squarefree odd levels \(L_0=pp'\) used below, projective principal congruence imposes reduction to a scalar at each prime. The positive component thus covers the \(\Gamma_0(L_0)\) quotient, and the index factor is \(O(L_0^{3/2})\) by reduction into the two finite projective groups. Haar probability and the derivative sup norms are preserved by pullback. Extend a test pulled back to the positive component by zero on every other component of the cover. [Khalil–Luethi, Proposition 7.1 and their equation (3.6)](https://arxiv.org/pdf/2101.05797v4#page=35)

For a segment of at most \(q\) consecutive integers, the members divisible by \(h\) have the form \(h(k_0+j)\), \(0\le j<L\), with \(hL\le q+h\). The elementary identity
$$
a(h)a(L)u_{j/L}\,a(q/(hL))u_{hk_0/q}
=a(q)u_{h(k_0+j)/q}
\tag{4.8}
$$
holds for \(L>0\). Reduce \(hk_0/q\) modulo one when lifting the identity for a test descending to the base quotient. The change alters only the orbit representative. For \(h=1\) this reduction is also allowed for a test descending to the \(\Gamma_0(L_0)\) quotient because \(u_1\in\Gamma_0(L_0)\).

Let \(B=a(q/(hL))u_{hk_0/q}\) with its unipotent parameter reduced as above. If \(1\le h\le q^{1/2}\) and \(L\ge q^{1-\nu}/h\), then \(1/2\le q/(hL)\le q^\nu\) and \(\|B\|\|B^{-1}\|\ll q^\nu\). A nonidentity projective stabilizer element has an integral determinant-one representative whose distances from \(I\) and \(-I\) are bounded below by a positive constant. Conjugating by \(B\) thus places it at distance \(\gg q^{-\nu}\) from the identity in the projective group. Local comparison of the metric with matrix norms gives \(\operatorname{inj}(B\Gamma(L_0))\gg q^{-\nu}\), uniformly for the covers under consideration. Applying (4.7), the additive error in the \(L\)-point average is bounded by
$$
O\!\left(L_0^{3/2} q^{-\sigma+\nu(c+\sigma)} h^{\sigma+j_0}
\|\Phi\|_{C^{j_0}}\right).
$$
The factor \(h^{j_0}\) comes from left translating the test by \(a(h)\) and its adjoint action on the Lie derivatives. The Haar mean is unchanged. Choose \(0<\nu<\sigma/(2(1+c+\sigma))\). If \(L<q^{1-\nu}/h\), the error for the sum is at most \(2L\|\Phi\|_\infty\), even for \(L=0\). Combining both cases gives an absolute \(\kappa>0\) and a fixed \(C\ge0\) such that the sum differs from \(L\int\Phi\) by \(O(q^{1-\kappa} h^C \|\Phi\|_{C^{j_0}})\) at level one, and with the factor \(L_0^{3/2}\) at level \(L_0\) when \(h=1\). Replacing the integer count by the real segment length divided by \(h\) adds at most \(O(\|\Phi\|_\infty)\).

For the rectangular test, left translation by \(A\) preserves every Haar \(L^p\) norm and the mean. In the \(C^{j_0}\) norm it costs at most a fixed power of \(\max(N/M,M/N)\), which is \(q^{o(1)}\) uniformly by \(b+\delta<1\). Splitting \(I\) into \(O(1+D/q)\) segments with at most \(q\) consecutive integers therefore gives the following level-one statement. If a compactly supported smooth test \(H\) has the indicated derivative norms bounded by powers of \(\ell\), then
$$
\sum_{\substack{d\in I\cap\mathbb Z\\h\mid d}} H(y_d)
=\frac{|I|}{h}\int_{\mathscr X}H\,dm_{\mathscr X}
+O\!\left((1+D/q)q^{1-\kappa+o(1)}h^C\right)
\quad(1\le h\le q^{1/2}).
\tag{4.9}
$$
The interval length \(|I|\) is real. The implied constants can depend on the chosen seminorm bounds. Divisibility and endpoints in (4.9) refer to the original integers throughout.

### 4.4. The two-prime Haar pairing

Let \(f=G_T\circ L_A\), where \(L_A\) denotes left translation by \(A\), and set \(D_a=\operatorname{diag}(a^{-1/2},a^{1/2})\) for \(a>0\). For distinct odd primes \(p,p'\),
$$
D_p g_{m,q}D_p^{-1}=g_{pm,q}.
$$
On \(G/\Lambda\), where \(\Lambda=\Gamma^0(pp')=\{\gamma\in\Gamma:pp'\mid\gamma_{12}\}\), the test
$$
\mathcal F_{p,p'}(x\Lambda)
=f(D_pxD_p^{-1}\Gamma)\,
\overline{f(D_{p'}xD_{p'}^{-1}\Gamma)}
$$
is well defined. This follows because the upper-right entry of \(D_a\gamma D_a^{-1}\) is \(\gamma_{12}/a\) and its lower-left entry is \(a\gamma_{21}\). Its value at \(g_{m,q}\Lambda\) is \(G_T(y_{pm})\overline{G_T(y_{p'm})}\), which is \(q\)-periodic also on this cover. The test is compactly supported because each conjugated cover projects by a finite covering map to \(\mathscr X\). Its \(C^{j_0}\) bound is \(q^{o(1)}(pp')^{C'}\) for a fixed \(C'\), since each conjugation costs a fixed power of \(p\) or \(p'\).

Put \(a_0=D_pD_{p'}^{-1}=(pp')^{-1/2}\operatorname{diag}(p',p)\) and conjugate the cover by \(D_p\). The resulting subgroup is \(\Lambda'=\Gamma\cap a_0\Gamma a_0^{-1}\). Its conditions are \(p'\mid\gamma_{12}\) and \(p\mid\gamma_{21}\). The fibers of \(G/\Lambda'\to \mathscr X\) consist of \(x\gamma\Lambda'\), \(\gamma\Lambda'\in\Gamma/\Lambda'\). They have cardinality \((p+1)(p'+1)\), by reduction at each prime and counting lines. Disintegrating the probability Haar measure over these fibers yields
$$
\int_{G/\Lambda}\mathcal F_{p,p'}
=\int_{\mathscr X} f(x\Gamma)\,
\overline{T_{pp'}(f\circ L_{a_0^{-1}})(x\Gamma)}\,dm_{\mathscr X}(x\Gamma),
\qquad
T_{pp'}g(x\Gamma)=\frac{1}{[\Gamma:\Lambda']}
\sum_{\gamma\Lambda'\in\Gamma/\Lambda'}g(x\gamma a_0\Gamma).
\tag{4.10}
$$
The integer representative \(\operatorname{diag}(p',p)\) has Smith invariants \(1,pp'\). Consequently the last correspondence is the product of the primitive determinant-\(p\) and determinant-\(p'\) averaging Hecke operators. At a prime \(p\) the eigenvalue is \(\sqrt p(\alpha_p+\beta_p)/(p+1)\) for normalized Satake parameters \(\alpha_p,\beta_p\). Kim–Sarnak gives \(|\alpha_p|,|\beta_p|\le p^{7/64}\) on the cusp spectrum. The parameters have modulus one on the continuous spectrum, and the constant spectrum is removed by the mean-zero condition. These finite-place eigenvalues apply to all real \(K\)-types. On \(L^2_0(\mathscr X)\) this gives \(\|T_{pp'}\|\ll(pp')^{-1/2+7/64}\ll(pp')^{-1/4}\). Left translation preserves the mean and the \(L^2\) norm, so
$$
\left|\int_{G/\Lambda}\mathcal F_{p,p'}\right|
\ll (pp')^{-1/4}\|G_T\|_2^2 .
\tag{4.11}
$$
This is the averaging normalization of the pairing used in Paper 17. [Kim–Sarnak, Appendix 2, Proposition 2](https://doi.org/10.1090/S0894-0347-02-00410-1)

For \(p,p'\asymp R\) and \(I'=I/p\cap I/p'\), apply the sharp-interval consequence of (4.7) proved after (4.8), with \(h=1\) and \(L_0=pp'\), to each segment of the true integer variable \(m\) of length at most \(q\). The error per segment is \(O(q^{1-\kappa}L_0^{3/2}\|\mathcal F_{p,p'}\|_{C^{j_0}})\). Reduce only the starting orbit parameter modulo \(q\). There are \(O(1+D/(Rq))\) segments, at most \(O(1+D/q)\). Using (4.11) for the mean and absorbing \(L_0^{3/2}\) and the prime factors in the derivative norm into \(R^{C_0}\) gives
$$
\left|\sum_{m\in I'\cap\mathbb Z}G_T(y_{pm})\overline{G_T(y_{p'm})}\right|
\ll \frac{D}{R}R^{-1/2}\|G_T\|_2^2+
(1+D/q)q^{1-\kappa+o(1)}R^{C_0}
\tag{4.12}
$$
for \(R\le q^\beta\) and any fixed \(\beta<1/2\). In its use here \(D/R\to\infty\). The zero residue \(q\mid m\) contributes zero by the cutoff when \(p,p'<q\). Each summation over a segment still has its original endpoints, so the splitting does not alter the arithmetic weights used in Section 5.

## 5. Möbius cancellation with a positive sieve weight

Set \(P=q^\beta\) and \(Z=\ell^H\), where the positive constants \(\beta,H\) will be chosen below. Let \(\mathscr P=\{p: p\ \text{prime},\ Z\le p\le P\}\), \(\Pi=\prod_{p\in\mathscr P}p\), and write \(\omega_{\mathscr P}(n)\) for the number of \(\mathscr P\)-prime divisors of \(n\). Let \(E=\{d\in I\cap\mathbb Z:(d,\Pi)=1\}\). Write \(f_d=G_T(y_d)\), with \(f_d=0\) on the zero residue as in Section 4.2. For the fixed \(T\) chosen there, fix a power \(U\) of \(\ell\) bounding \(\|G_T\|_\infty\) and \(\|G_T\|_2\).

### 5.1. Integers divisible by a prime in the sieve range

For \(d\notin E\), insert \(\sum_{p\in\mathscr P,\ p\mid d}\omega_{\mathscr P}(d)^{-1}=1\). For \(d=pm\) and \(p\nmid m\), multiplicativity gives \(\mu(pm)=-\mu(m)\) and \(\omega_{\mathscr P}(pm)=1+\omega_{\mathscr P}(m)\). On \(p\mid m\) the original Möbius term vanishes. Extending the new coefficient to that set costs \(O(DU/Z)\), since for each \(p\) at most \(2D/p^2\) positive multiples of \(p^2\) are at most \(2D\). Thus
$$
\sum_{d\in I\cap\mathbb Z}\mu(d)f_d
=\sum_{d\in E}\mu(d)f_d
-\sum_{p\in\mathscr P}\sum_{m:\,pm\in I}
\frac{\mu(m)}{1+\omega_{\mathscr P}(m)} f_{pm}
+O(DU/Z).
\tag{5.1}
$$
The integer \(m\) in this coefficient remains \(d/p\) even when the sampling estimate uses a representative modulo \(q\).

For a block \(R\le p<2R\), Cauchy–Schwarz in \(m\) bounds the squared block by \(O(D/R)\) times
$$
\sum_m\left|\sum_{\substack{p\in\mathscr P,\ R\le p<2R\\pm\in I}}f_{pm}\right|^2.
$$
The diagonal is \(O(DU^2)\) by counting \(O(R)\) primes and \(O(D/R)\) possible \(m\) per prime. Off the diagonal apply (4.12) to the interval \(I/p\cap I/p'\). The sum of the Haar bounds over prime pairs is \(O(DU^2R^{1/2})\). The total sampling error is \(O((1+D/q)q^{1-\kappa+o(1)}R^{C_0+2})\). Taking square roots after the outer Cauchy factor and using \((1+D/q)q\ll D\ell^K\), the block divided by \(D\) is
$$
\ll U(R^{-1/2}+R^{-1/4})+q^{-\kappa/2+o(1)}R^{(C_0+1)/2}.
\tag{5.2}
$$
Choose \(\beta>0\) sufficiently small that \(\beta(C_0+1)<\kappa/2\). Dyadic summation of (5.2) is bounded by \(O(UZ^{-1/4}+q^{-\kappa/4+o(1)})\), by geometric summation at \(Z\) and \(P\), respectively. Once \(T\) and \(U\) are fixed, choosing \(H\) sufficiently large makes this and the prime-square term in (5.1), divided by \(D\), \(O_J(\ell^{-J})\).

### 5.2. A weighted upper-bound sieve

Define a smooth positive envelope by
$$
H_T=\chi(\mathcal H/(2T))\sqrt{z^2+|G_T|^2}.
$$
The prefactor equals one on the support of \(G_T\) for large \(T\). Thus \(H_T\ge|G_T|\), it is compactly supported, and \(\int H_T\,dm_{\mathscr X}\ll z\) by (4.3) and the \(L^1\) bound for \(G_T\). The derivatives of the square root cost at most fixed powers of \(z^{-1}\) and the sup norms of the derivatives of \(G_T\). As \(z\ge\ell^{-K}\), all fixed-order derivative norms of \(H_T\) are again bounded by powers of \(\ell\). In particular (4.9) applies to \(H_T\). The scale \(z\) inside the square root is used to keep the bound for the integral uniform as \(z\) tends to zero.

For \(Q=q^\rho\) let \(\mathcal A=\{u\le Q:u\mid\Pi\}\) and set
$$
\mathfrak G=\sum_{u\in\mathcal A}\frac1{\varphi(u)},\qquad
y_u=\frac{\mu(u)}{\varphi(u)\mathfrak G},\qquad
\lambda_v=v\sum_{\substack{u\in\mathcal A\\v\mid u}}\mu(u/v)y_u
\quad(v\in\mathcal A).
$$
Take \(\lambda_v=0\) otherwise. Finite Möbius inversion gives \(y_u=\sum_{v:u\mid v}\lambda_v/v\) for \(u\in\mathcal A\), and \(\lambda_1=1\). Using \((v,w)=\sum_{u\mid v,\ u\mid w}\varphi(u)\) yields
$$
\sum_{v,w}\frac{\lambda_v\lambda_w}{[v,w]}
=\sum_u\varphi(u)y_u^2=\frac1{\mathfrak G}.
\tag{5.3}
$$
The coefficients have \(|\lambda_v|\le1\). Indeed,
$$
|\lambda_v|\mathfrak G
=\frac{v}{\varphi(v)}
\sum_{\substack{j\le Q/v,\ j\mid\Pi\\(j,v)=1}}\frac1{\varphi(j)}.
$$
For each summand, the elements \(je\), \(e\mid v\), lie in \(\mathcal A\) without duplication across these pairs \((j,e)\). Their \(1/\varphi\) weights sum to \(v/(\varphi(v)\varphi(j))\). The resulting weight is at most \(\mathfrak G\).

On all divisors of \(\Pi\), the weights \(1/\varphi(u)\) sum to \(\prod_{p\in\mathscr P}(1-1/p)^{-1}\). After normalization to a probability measure, each prime is included independently with probability \(1/p\). The expectation of \(\log u\) is \(\sum_{p\in\mathscr P}(\log p)/p\ll\log P\). If \(\beta\) is sufficiently small relative to \(\rho\), Markov's inequality at \(\log Q\) places at least half the mass on \(u\le Q\). Mertens' product theorem then gives
$$
\mathfrak G\gg\log P/\log Z.
\tag{5.4}
$$

For every positive integer \(d\), \(\mathbf1_{(d,\Pi)=1}\le(\sum_{v\mid d}\lambda_v)^2\). Multiply by \(H_T(y_d)\) and expand the square. Each pair \((v,w)\) requires the divisibility class \([v,w]\mid d\) on the original integer interval. Choose \(2\rho<1/2\) and \(2\rho(C+1)<\kappa/2\), where \(C\) is the exponent in (4.9). Take \(\beta\) small enough for both (5.2) and (5.4). Since \([v,w]\le Q^2\) and the number of pairs is \(O(Q^2)\), (4.9) and (5.3) give
$$
\begin{aligned}
\sum_{d\in E}|f_d|
&\le \frac{|I|}{\mathfrak G}\int_{\mathscr X}H_T\,dm_{\mathscr X}
+O\!\left((1+D/q)q^{1-\kappa+o(1)}Q^{2(C+1)}\right)\\
&\ll Dz\frac{\log\ell}{\ell}+O_J(D\ell^{-J}).
\end{aligned}
\tag{5.5}
$$
The zero residue adds zero here because \(H_T(y_0)=0\) for large \(q\), by the same height bound used for \(G_T\). The main term includes the factor \(z\) for all rectangles in (4.1).

Combining (4.6), (5.1), (5.2) and (5.5) proves (4.2). The construction applies with the same parameters to every subinterval of \([D,2D]\). Abel summation therefore gives
$$
\left|\sum_{\substack{d\in I\cap\mathbb Z\\q\nmid d}}
\frac{\mu(d)}{\sqrt d}U_z(y_d)\right|
\ll \sqrt D\left(z\frac{\log\ell}{\ell}+O_J(\ell^{-J})\right).
\tag{5.6}
$$
Indeed the endpoint contribution costs \(O(D^{-1/2})\) times the bound in (4.2), and the integral of the absolute derivative of \(x^{-1/2}\) over \([D,2D]\) is also \(O(D^{-1/2})\).

## 6. Completion of Theorem 1

### 6.1. Recombining the local off-diagonal estimates

In the inner range of Section 3 we have \(M,N=q^{1/2+o(1)}\) and \(D\ge q\ell^{-K}\). Thus \(q\nmid mn\) on the support of the profile and \(dm=n\) is impossible. Apply the weighted form of the centered estimate in Sections 4–5 to each sign. The negative sign is implemented by reflecting the second coordinate of the profile, so its Haar mean is identical to that of the positive sign, \(m_z=z\int\phi\). For odd parity the two mean terms cancel. For even parity compare their sum \(2m_z\) with the principal term in (2.3). Two applications of one-dimensional Euler summation give
$$
\sum_{m,n}\phi(m/M,n/N)
  =MN\left[\int_{\mathbb R^2}\phi+
      O(M^{-1}+N^{-1})\right].
$$
For instance, after division by \(M\), the \(m\)-sum differs from its integral by \(O(M^{-1})\) times the uniform \(L^1\) norm of the first derivative in its first coordinate. There are \(O(N)\) eligible \(n\). The \(n\)-sum of the resulting integrals has the corresponding \(O(N^{-1})\) error after division by \(N\). Consequently the principal term differs from \(2m_z\) by \(O(z(M^{-1}+N^{-1}+q^{-1}))\). The remaining \(\mu(d)/\sqrt d\) sum has absolute bound \(O(\sqrt D)\), so this error is negligible even after adding all inner blocks.

The block estimate, including the factor \(W_{M,N}/\sqrt{MN}\), is therefore
$$
\ll W_{M,N}\sqrt{D/q}\left[
  \sqrt z\,\frac{\log\ell}{\ell}+
  z^{-1/2}\ell^{-J}+
  \sqrt z\, (M^{-1}+N^{-1}+q^{-1})\right] . \tag{6.1}
$$
Choose \(J\) arbitrarily large after fixing \(K\). There are \(O(\ell^3)\) inner blocks, \(z^{-1/2}\le\ell^{K/2}\), and \(\sqrt{D/q}\le\ell^{k/2}\). Thus the \(\ell^{-J}\) term can be made smaller than any fixed inverse power of \(\ell\). The discretization term has a power saving in \(q\).

For the leading error, group the logarithms of the \(M,N\) scales by their sum and difference. For each product index the aspect indices have bounded multiplicity at each step of fixed positive size. The aspect sum is \(O_{B_0}(\tau^{-1})\) by summation of \((1+\tau|v|)^{-B_0}\) for \(B_0>1\). The product sum \(\sum_z\sqrt z(1+z)^{-A_0}\) is bounded for \(A_0>1/2\) by two geometric series. Finally \(\sum_{D\le X}\sqrt{D/q}\ll\sqrt{X/q}=\ell^{k/2}\) on the dyadic scales. Together with the outer estimates this gives the total off-diagonal bound
$$
O_{w,b,k}\!\left(\ell^{\,b+k/2-1}\log\ell\right). \tag{6.2}
$$

### 6.2. The diagonal with its finite polynomial

Let
$$
B_{q,X}(u)=\sum_{\substack{d\le X\\q\nmid d}}\frac{\mu(d)}{d^u},
\qquad B_q(u)=\frac1{\zeta_q(u)} .
$$
We first record the uniform summatory bound
$$
\sum_{\substack{d\le y\\q\nmid d}}\mu(d)\ll_J
y(\log(2y))^{-J}. \tag{6.3}
$$
The classical bound \(M(y)=\sum_{d\le y}\mu(d)\ll y\exp(-c\sqrt{\log y})\) for \(y\ge2\) implies \(M(y)\ll_J y(\log(2y))^{-J}\). For example, Lee–Leong's bound in their equation (10) has an extra factor \(\log y\), which is absorbed by decreasing \(c\). By the local Euler-factor identity the left side of (6.3) is \(\sum_{h\ge0}M(y/q^h)\), with the terms at \(y/q^h<1\) equal to zero. For \(q^h\le\sqrt y\) the logarithms are comparable and the sum of \(q^{-h}\) is bounded. For \(q^h>\sqrt y\) the trivial bound costs \(O(\sqrt y)\). This proves (6.3) with constants independent of the prime. [Lee–Leong v5, Theorem 1.1, equation (10)](https://arxiv.org/html/2208.06141v5#Thmtheorem1)

On the diagonal \(n=dm\), the phase is \(d^{it}\), the weight argument is \(dm^2/q\), and the parity coefficient is \(1\). Before integrating in \(t\), write the total diagonal as \(\frac12\sum_{\epsilon=0}^1\mathscr D_\epsilon(t)\), where
$$
\mathscr D_\epsilon(t)=
\frac{2}{2\pi i}\int_{(2)}
 G(s)\gamma_\epsilon(s,t)(q/\pi)^s
 \zeta_q(1+2s)B_{q,X}(1-it+s)\,\frac{ds}{s}. \tag{6.4}
$$
The initial expansion is absolutely convergent. Keep \(B_{q,X}\) finite throughout the contour shift to \(\Re s=-1/8\). There are no gamma poles in this strip. The Gaussian controls the horizontal segments, since \(\zeta_q(1+2s)\) has polynomial vertical growth away from its pole and the finite polynomial satisfies the bound obtained by absolute summation. On the new line Abel summation with (6.3) gives, for \(|t|\) bounded and any \(J>0\),
$$
|B_{q,X}(7/8+i(v-t))|
\ll_J (1+|v|)X^{1/8}(\log(2X))^{-J}.
$$
Indeed the boundary term and the integral of \(y^{-7/8}(\log(2y))^{-J}\) up to \(X\) satisfy this bound, by splitting at \(\sqrt X\) if needed. The contribution on the new line is
$$
O_J\!\left(q^{-1/8}X^{1/8}\ell^{-J}\right) \tag{6.5}
$$
for \(X=q\ell^k\), and also for \(X=q\ell^{-A}\) with \(A\) fixed. The implied constant is uniform for \(t\) on the relevant compact interval.

Write \(a_q=1-q^{-1}\), and let \(\gamma_{\rm E}\) denote Euler's constant. Near zero
$$
\zeta_q(1+2s)=\frac{a_q}{2s}+a_q\gamma_{\rm E}+\frac{\ell}{q}+O_q(s).
$$
The simple pole of the zeta factor and \(1/s\) give a double pole in (6.4). Since \(G(0)=1,\ G'(0)=0,\ \gamma_\epsilon(0,t)=1\), its contribution, including the factor \(2\), is
$$
a_q\left[(\ell+c_\epsilon(t,q))B_{q,X}(1-it)
             + B'_{q,X}(1-it)\right],
\qquad
c_\epsilon(t,q)=-\log\pi+\partial_s\gamma_\epsilon(0,t)
+2\gamma_{\rm E}+\frac{2\ell}{q-1}. \tag{6.6}
$$
In particular \(c_\epsilon(t,q)\) is uniformly bounded for bounded real \(t\), and it is even in \(t\).

On \(\Re u=1\), (6.3) and Abel summation bound the cutoff tails of the series and its first derivative by \(O_J((1+|t|)(\log(2X))^{-J})\) at \(u=1-it\). The derivative adds a factor \(1+\log y\) in the summation integral, which is absorbed by taking (6.3) with a larger exponent. The boundary values of both series agree with \(B_q\) and \(B_q'\), by their Euler product identities for \(\Re u>1\) followed by dominated convergence in the partial summation integrals. We make this replacement in (6.6), using an extra logarithmic saving to absorb the coefficient \(\ell\).

The Laurent expansion of \(\zeta\) at one yields
$$
B_q(1-it)=\frac{-it}{a_q}+O(t^2),\qquad
a_q B'_q(1)=1,\qquad B'_q(1-it)=B'_q(1)+O(|t|),
$$
uniformly for small \(t\). For uniformity, the regular factor \((u-1)\zeta(u)\) has a nonzero value at \(1\) and is bounded away from zero on a fixed small disk, while \(1-q^{-u}\) and its inverse have uniform bounds there. The term \(-it(\ell+c_\epsilon(t,q))\) integrates to zero because \(w_\tau\) and \(c_\epsilon\) are even. Integrating the other terms and using \(\int w_\tau=1\) gives for each twice-normalized parity contribution
$$
1+O_w(\ell\tau^2+\tau)+O_{w,J}(\ell^{-J})
=1+O_{w,b}(\ell^{1-2b}).
$$
Averaging the two contributions and adding (6.2) proves Theorem 1.

## 7. Endpoint and displaced finite moments

### 7.1. The point \(t=0\)

Set \(t=0\) throughout the exact approximate functional equation and the parity calculation. The weight bound is then \(W_{M,N}=(1+MN/q)^{-A_0}\). The power-saving reduction and (3.4) still apply. For each product \(MN=2^j\le q^{1+\xi}\) there are \(j+1=O(\ell)\) pairs of dyadic scales, while \(\sum_z\sqrt z(1+z)^{-A_0}\ll_{A_0}1\) and \(\sum_{D\le X}\sqrt{D/q}\ll \sqrt{X/q}\). Consequently the full off-diagonal, including the principal subtraction, is
$$
        O\!\left(\sqrt{X/q}\,\ell^2+q^{-c}\right).
$$
For \(X=q\ell^{-A}\) with fixed \(A>4\), the finite-polynomial diagonal contour and its residue at \(t=0\) give \(1+O_J(\ell^{-J})\) for every fixed \(J\). Indeed \(\log X\asymp\ell\), the residue has \(B_q(1)=0\) and \((1-q^{-1})B'_q(1)=1\), and \(q^{-1/8} X^{1/8}\le1\). Taking \(J>A/2\) therefore gives
$$
 \frac1{q-1}\sum_{\chi\bmod q}^{*}
       \left(\sum_{d\le X}\frac{\mu(d)\chi(d)}{\sqrt d}\right)
       |L(1/2,\chi)|^2
     =1+O_A\!\left(\sqrt{X/q}\,\ell^2\right)=1+o(1).
$$

At \(X=q\), a product level \(MN\asymp q\) has \(\asymp\ell\) dyadic aspect choices. A direct sum of the centered orbit bound \(O(\ell^{-1}\log\ell)\) per aspect at this product scale would therefore give \(O(\log\ell)\) even if that bound held on every aspect. This count describes the summation loss, and the rectangular orbit argument here applies on the aspect range in (3.5). Height averaging supplies \((1+\tau|\log(N/M)|)^{-B_0}\), which both removes the far aspects and bounds the sum of the remaining weights by \(O_{B_0}(\tau^{-1})\) when \(B_0>1\). Thus the corresponding factor at \(X=q\) in the averaged moment is \(O(\ell^{b-1}\log\ell)\).

### 7.2. A fixed positive displacement

Let \(0<\eta<1/2\), let \(\Re a=\Re c=1/2\) and \(\Re s=1/2+\eta\), and allow their imaginary parts to vary independently in \([-C\ell,C\ell]\) for fixed \(C\). For \(j\in\{0,1\}\), write \(\mathcal X_j(q)=\{\chi\bmod q:\chi\ \text{primitive},\ \chi(-1)=(-1)^j\}\) and \(N_j=|\mathcal X_j(q)|\). Thus \(N_0=(q-3)/2\) and \(N_1=(q-1)/2\). Define
$$
\begin{aligned}
R^{(X)}_j(a,c;s)
 &=\frac1{q-1}\sum_{\chi\in\mathcal X_j(q)}
 L(a,\chi)L(c,\bar\chi)\sum_{d\le X}\frac{\mu(d)\chi(d)}{d^s},\\
X_{q,j}(u)
 &=(q/\pi)^{1/2-u}\frac{\Gamma((1-u+j)/2)}{\Gamma((u+j)/2)},\\
Z_q(a,c;s)
 &=\frac{\zeta_q(a+c)}{\zeta_q(s+c)},\qquad
 \zeta_q(u)=(1-q^{-u})\zeta(u).
\end{aligned}
$$
The second assertion of Proposition 2 is the parity-resolved formula
$$
R^{(X)}_j(a,c;s)
=\frac{N_j}{q-1}\big[
 Z_q(a,c;s)+X_{q,j}(a)X_{q,j}(c)Z_q(1-c,1-a;s)\big]
+O_{\eta,C,\varepsilon}\!\left(q^\varepsilon
 [X^{-\eta}+q^{-1/2}X^{1/2-\eta}+q^{-\eta}]\right).
$$
The bracket is evaluated by continuation when \(a+c=1\). The stated constants apply for \(1\le X\le q^{1/(1-2\eta)}\), and the proof works on any fixed range \(1\le X\le q^{K_*}\) with the constant also depending on \(K_*\). Summing over \(j\) gives the formula with parity unrestricted. The two terms are those of Paper 10 with the present normalization.

#### Finite moment and the diagonal contour

With \(G(v)=e^{v^2}\), put
$$
\begin{aligned}
H_j(a,c;v)
 &=(q/\pi)^v\frac{\Gamma((a+j+v)/2)\Gamma((c+j+v)/2)}
                         {\Gamma((a+j)/2)\Gamma((c+j)/2)},\\
V_j(a,c;y)
 &=\frac{1}{2\pi i}\int_{(2)}G(v)H_j(a,c;v)y^{-v}\frac{dv}{v}.
\end{aligned}
$$
The completed-product argument of Section 2 now gives
$$
\begin{aligned}
L(a,\chi)L(c,\bar\chi)
={}&\sum_{m,n\ge1}\frac{\chi(m)\bar\chi(n)}{m^a n^c}V_j(a,c;mn)\\
&+X_{q,j}(a)X_{q,j}(c)\sum_{m,n\ge1}
 \frac{\chi(m)\bar\chi(n)}{m^{1-c}n^{1-a}}V_j(1-c,1-a;mn).
\end{aligned}
$$
In each branch, Stirling's formula on fixed vertical lines and the Gaussian bound give
$$
|V_j(a,c;y)|\ll_{C,R}(1+y/\mathcal Q)^{-R},\qquad
\mathcal Q=(q/\pi)\sqrt{(1+|\Im a|)(1+|\Im c|)}\ll_C q\ell.
$$
Indeed, the gamma quotient on such a line \(\Re v=r>-1/2\) is bounded by \((\mathcal Q/(q/\pi))^r\) times a fixed power of \(1+|\Im v|\) and \(e^{\pi|\Im v|/2}\). Moving \(v\) left across zero to any fixed line in \((-1/2,0)\) gives the bound for \(y\le\mathcal Q\). Using \(r=R\) gives the remaining range. Also \(|X_{q,j}(a)X_{q,j}(c)|=1\).

The parity projection of Section 2 assigns coefficient \(1/2\) to \(dm\equiv n\pmod q\), coefficient \((-1)^j/2\) to \(dm\equiv -n\pmod q\), and a constant subtraction \(-\mathbf 1_{j=0}/(q-1)\). All three variables are units modulo \(q\). Remove the equality \(dm=n\) from the first congruence. As in Section 3, on a block \(d\asymp D,m\asymp M,n\asymp N\), the remaining congruences require \(\max(DM,N)\gg q\). Counting pairs \(u=dm,n\) gives \(O(DMN/q)\), because one can fix the integer from the shorter range and count the residue class in the longer range. The divisor bound for \(u\) lifts this to \(O_\varepsilon(q^\varepsilon DMN/q)\) triples after trimming to \(mn\le q^3\). This trim costs an arbitrarily large power saving by the bound for \(V_j\), the divisor bound for \(mn\), and \(X\le q^{K_*}\). The constant subtraction has \(O(DMN)\) triples and a coefficient of order \(q^{-1}\). The size per block, with a small exponent \(\varepsilon'>0\) in the lifting step, is therefore
$$
\ll_{C,R,\varepsilon',K_*}
q^{-1+\varepsilon'}D^{1/2-\eta}(MN)^{1/2}
(1+MN/\mathcal Q)^{-R}.
$$
Summing the powers of \(D\) up to \(X\), then the powers of \(MN\) with its dyadic multiplicity, gives \(O_{\eta,C,\varepsilon,K_*}(q^{\varepsilon-1/2}X^{1/2-\eta})\). The logarithmic factors fit into \(q^\varepsilon\) by taking \(\varepsilon'\) smaller than \(\varepsilon\).

For the equality \(n=dm\), the absolute weight in the first branch is \(d^{-1-\eta}m^{-1}|V_j(a,c;dm^2)|\). For every \(d\ge1\) the sum over \(m\) of \(m^{-1}|V_j(a,c;dm^2)|\) is \(O_C(1+\log(2\mathcal Q))\). The reflected equality has the same bound. Replacing \(d\le X\) by \(d\ge1\) in these equality sums thus costs \(O_{\eta,C}(X^{-\eta}\ell)\). For the resulting first equality contribution before its factor \(1/2\), Mellin inversion on \(\Re v=2\) gives
$$
I_j(a,c;s)=
\frac{1}{2\pi i}\int_{(2)}G(v)H_j(a,c;v)
\frac{\zeta_q(a+c+2v)}{\zeta_q(s+c+v)}\,\frac{dv}{v}.
$$
The \(m\)-series comes from \(m^{-(a+c+2v)}\), and the \(d\)-series from \(\mu(d)d^{-(s+c+v)}\), with \(q\)-multiples omitted in both. The reflected integral is \(X_{q,j}(a)X_{q,j}(c)I_j(1-c,1-a;s)\).

Fix a small \(\nu\) with \(0<\nu<\min(\eta,\varepsilon/4)\), and move both integrals to \(\Re v=-\eta+\nu\). On and to the right of that line the reciprocal zeta arguments have real part at least \(1+\nu\), so their absolutely convergent series are uniformly bounded. The gamma arguments have positive real part. The numerator zeta after removal of its pole has polynomial growth on the strip in question. For example, this follows in \(\Re z>0\) from \(\zeta(z)=z/(z-1)-z\int_1^\infty\{x\}x^{-z-1}\,dx\). The new line lies a fixed positive distance from the numerator pole, and the Gaussian makes the horizontal segments tend to zero. The moved lines contribute \(O_{\eta,C,\varepsilon}(q^{-\eta+\varepsilon})\) by Stirling and the conductor factor \(q^{-\eta+\nu}\).

For \(a+c\ne1\), the residues at \(v=0\) give the two stated terms. The first integral also has a zeta pole at \(v_0=(1-a-c)/2\), and the reflected integral has one at \(-v_0\). Their shifted numerator pairs agree there, since
$$
(1-c-v_0,\,1-a-v_0)=(a+v_0,\,c+v_0).
$$
Consequently the reciprocal arguments in the residues agree and
$$
X_{q,j}(a)X_{q,j}(c)H_j(1-c,1-a;-v_0)=H_j(a,c;v_0).
$$
In this identity the gamma factors cancel in pairs and \(1-a-c-v_0=v_0\) gives equality of the conductor powers. The zeta residue in \(v\) is \((1-q^{-1})/2\) in each branch, while \(G(v)/v\) is odd. The two residues cancel.

At \(a+c=1\) the sum of the two model terms is regular. For the exact value set \(c_0=1-a\), \(A_q=1-q^{-1}\), \(C_q=A_q\gamma_{\mathrm E}+q^{-1}\ell\), and \(B_q(u)=1/\zeta_q(u)\), where \(\gamma_{\mathrm E}\) is Euler's constant. The expansion \(\zeta_q(1+h)=A_q/h+C_q+O_q(h)\) with \(h=c-c_0\), and \(X_{q,j}(a)X_{q,j}(c_0)=1\), give the value
$$
A_q\!\left[B_q'(s+c_0)-\frac{X_{q,j}'(c_0)}{X_{q,j}(c_0)}B_q(s+c_0)\right]
 +2C_q B_q(s+c_0).
$$
The residue formula through coalescence also follows by continuity on the initial and moved contours, using the same Gaussian domination. The combined bracket is \(O_{\eta,C,\varepsilon}(q^\varepsilon)\), uniformly even at coalescence. For \(|a+c-1|\) bounded below by a small fixed positive constant, this follows from the integral expression for \(\zeta\) on \(\Re z=1\) and absolute convergence of the reciprocal. For small \(|a+c-1|\), the divided difference of the reciprocal factors and \(X_{q,j}\) is \(O_{\eta,C}(1+\ell)\). Indeed the segment \(c_0\) to \(c\) is on the critical line, where \(|X_{q,j}|=1\) and logarithmic differentiation gives \(X_{q,j}'/X_{q,j}=O_C(1+\ell)\) by Stirling. One can now replace the equality coefficient \(1/2\) by \(N_j/(q-1)=1/2-\mathbf 1_{j=0}/(q-1)\) at a cost \(O(q^{-1+\varepsilon})\). This completes the finite-moment estimate.

#### Length and the reciprocal \(L\)-function

For \(X=q^{1+\delta}\), \(0\le\delta<2\eta/(1-2\eta)\), the off-diagonal error has size \(q^{-\eta+\delta(1/2-\eta)+\varepsilon}\). All three error terms give a power saving for
$$
0<\varepsilon<
\min\{\eta(1+\delta),\,\eta-\delta(1/2-\eta),\,\eta\}.
$$
Passing to the infinite \(2/1\) ratio requires a separate approximation to \(1/L(s,\chi)\).

Paper 10 states its ratios result for \(0<\eta<1/16\). The single-reciprocal Mellin argument of its Section 2.1 applies also for \(0<\eta<1/2\). Take \(W\) smooth on \([0,\infty)\), equal to one on \([0,1]\) and supported in \([0,2]\). On \(\Re v=2\), Mellin inversion and the absolutely convergent inverse series give the smoothed polynomial as the integral with integrand \(\widehat W(v)X^v/L(s+v,\chi)\). The identity \(\widehat W(v)=-v^{-1}\int W'(x)x^v\,dx\) gives a simple pole of residue \(1\) at zero and rapid vertical decay. Under Dirichlet GRH, shift to \(\Re v=-\eta+\nu\), where \(0<\nu<\eta\) and \(\Re(s+v)=1/2+\nu\). The residue is \(1/L(s,\chi)\). The fixed-strip reciprocal bounds under GRH and the decay of \(\widehat W\) give \(O(q^{\varepsilon/2}X^{-\eta+\nu})\) for the new line, allowing a smaller conductor exponent if the numerator \(L\)-values are included. For \(X\le q^K\) with fixed \(K\), choose \(\nu\) small enough that \(X^\nu\le q^{\varepsilon/2}\). This yields the \(O(q^\varepsilon X^{-\eta})\) truncation error for the smooth cutoff throughout the stated range. [Paper 10, Section 2.1](PAPER10_DIRICHLET_RATIOS_HYPERBOLIC_DRAFT.md)

The same finite moment estimate for \(W(d/X)\) follows from the absolute block counts and the diagonal tail estimate above, since \(W(d/X)=1\) for \(d\le X\) and vanishes past \(2X\). With this cutoff and the reciprocal bound, the exponents for the reciprocal truncation and the off-diagonal are \(-\eta-\eta\delta\) and \(-\eta+(1/2-\eta)\delta\), respectively. They balance at \(\delta=0\), giving \(X=q\) and error \(q^{-\eta+\varepsilon}\). The unconditional finite moment uses the reciprocal of \(\zeta_q\) at real parts greater than one.

## Appendix A. Lean 4.36.0 finite certificate blueprint

The certificate module is [FareyGoldbach/OneSidedMoebiusMoment.lean](../lean/FareyGoldbach/OneSidedMoebiusMoment.lean). The repository pins Lean and Mathlib to 4.36.0. The code blocks give declaration contracts in Lean-style notation. Named special functions, lattice quotients and norms are specified by their mathematical definitions in the indicated sections. Their analytic properties enter through separate propositions in A.3. A.4 gives the theorem conclusions to derive from those inputs. [Lean 4.36.0](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/)

Shared notation uses natural-number indices for sums and real scales for their cutoffs. In particular the endpoint predicate is applied to the real cast of each integer. Use `OddPrime q := Nat.Prime q ∧ q % 2 = 1`, `ell q := Real.log (q : ℝ)`, `rp x a := Real.rpow x a` and `Profile := ℝ × ℝ → ℂ`. In a real expression, a natural parameter such as `q` is cast to \(\mathbb R\). All powers with real exponents have positive bases in their applications. A.1 defines `RealInterval` and `I.points`.

```lean
open scoped ContDiff
```

The predicate `ProfileBounds (S : Set (ℝ × ℝ)) (B : ℕ → ℝ) (φ : Profile)` requires `IsCompact S`, `ContDiff ℝ ∞ φ`, `Function.support φ ⊆ S`, and, for every \(i,j\in\mathbb N\), \(\sup_x\lVert\partial_1^i\partial_2^j\phi(x)\rVert\le B(i+j)\) with \(B\ge0\). For the positive profile \(S\subset(0,\infty)^2\), transfer this predicate to the reflected support via \((x,y)\mapsto(x,-y)\) with the same bounds. The proofs only use a fixed finite number of entries of \(B\) after the parameters have been chosen. For normalized weights use compactly supported smooth even functions `w : ℝ → ℂ` of integral \(1\), with the real-valued case obtained by scalar inclusion.

Write `MainRange b k` for \(1/2<b<1\) and \(0\le k<2(1-b)\). The common predicate
`InnerBox (q : ℕ) (b k δ K D M N : ℝ) (I : RealInterval) : Prop`
requires `OddPrime q`, `MainRange b k`, \(0<\delta<1-b\), \(K>0\), \(D,M,N>0\), and
$$
q\ell^{-K}\le D\le q\ell^k,\qquad
\ell^{-K}\le MN/q\le\ell^K,\qquad
|\log(N/M)|\le\ell^{b+\delta},\qquad D\le I.\mathrm{lo}\le I.\mathrm{hi}\le2D.
$$
Here \(I\) has its own open or closed endpoint flags. When a block intersects a hard cutoff, use the additional predicate \((d:\mathbb R)\le X\); equivalently, intersect \(I\) with \((-\infty,X]\).

### A.1. Finite declarations

The signatures below use Lean notation with local classical decidability, open big operators and the ordinary coercions from naturals to reals and complexes. All displayed declarations are specifications. The real interval length is independent of the endpoint flags.

```lean
structure RealInterval where
  lo : ℝ
  hi : ℝ
  leftClosed : Bool
  rightClosed : Bool
  ordered : lo ≤ hi

def RealInterval.Mem (I : RealInterval) (x : ℝ) : Prop :=
  (if I.leftClosed then I.lo ≤ x else I.lo < x) ∧
  (if I.rightClosed then x ≤ I.hi else x < I.hi)

def RealInterval.length (I : RealInterval) : ℝ := I.hi - I.lo

noncomputable def hardSupport (X : ℝ) : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
noncomputable def RealInterval.points (I : RealInterval) : Finset ℕ :=
  (hardSupport I.hi).filter fun d => I.Mem (d : ℝ)
noncomputable def dyadicSupport (D X : ℝ) : Finset ℕ :=
  (hardSupport X).filter fun d => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D

def μR (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)
def μC (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℂ)

theorem hardSupport_mem (X : ℝ) (d : ℕ) :
  d ∈ hardSupport X ↔ 1 ≤ d ∧ (d : ℝ) ≤ X

theorem interval_points_mem (I : RealInterval) (d : ℕ) :
  d ∈ I.points ↔ 1 ≤ d ∧ I.Mem (d : ℝ)

theorem dyadicSupport_mem (D X : ℝ) (d : ℕ) :
  d ∈ dyadicSupport D X ↔ 1 ≤ d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℝ) ≤ X
```

The hard support includes \(d=X\) at integral \(X\). For sharp sampling, the segment additionally satisfies \(1\le S.\mathrm{lo}\). With \(h\in\mathbb N_{>0}\), the actual sample count \(L=(S.\mathrm{points}.\mathrm{filter}(h\mid\cdot)).\mathrm{card}\) differs from \(S.\mathrm{length}/h\) by at most \(1\), for every choice of endpoint flags. The positive lower endpoint ensures the positive-natural support contains every grid point in the segment. In the moment inputs use \(P_X(s,\chi)=\sum_{d\in\texttt{hardSupport}(X)}\mu_{\mathbb C}(d)\chi(d\bmod q)d^{-s}\), with positive bases via \(\exp(-s\log d)\). The diagonal has the additional filter \(q\nmid d\).

**Parity projection.** Reuse `FareyGoldbach.DirichletRatios.primitiveParity`. For a natural prime \(q\) and \(u,v:(\mathrm{ZMod}\ q)^\times\), write \(\bar u,\bar v\) for their coercions to \(\mathrm{ZMod}\ q\), and write \([P]_{\mathbb C}\) for the complex indicator of a decidable proposition. The following closed field gives precisely (2.3) after taking \(\bar u=dm\bmod q,\ \bar v=n\bmod q\).

```lean
theorem primitiveParityOrthogonality
  (q : ℕ) (hq : q.Prime) (hodd : Odd q)
  (j : Fin 2) (u v : (ZMod q)ˣ) :
  (2 : ℂ) / ((q - 1 : ℕ) : ℂ) *
    (∑ χ ∈ primitiveParity q j, χ (u : ZMod q) * star (χ (v : ZMod q))) =
    (if (u : ZMod q) = (v : ZMod q) then 1 else 0) +
    (-1 : ℂ) ^ j.val * (if (u : ZMod q) = -(v : ZMod q) then 1 else 0) -
    (2 : ℂ) * (if j = 0 then 1 else 0) / ((q - 1 : ℕ) : ℂ)

theorem primitiveParityCard (q : ℕ) (hq : q.Prime) (hodd : Odd q) :
  (primitiveParity q 0).card = (q - 3) / 2 ∧
  (primitiveParity q 1).card = (q - 1) / 2

theorem evenPrimitiveEmptyThree : primitiveParity 3 0 = ∅
```

Apply the repository lemmas `parity_orthogonality`, `parity_count` and `even_primitive_empty_three`. The only normalization step divides by the nonzero \(q-1\), after proving \(3\le q\).

**Rectangles and sampling.** Use \(\texttt{Mat2}=\texttt{Matrix (Fin 2) (Fin 2) ℝ}\) and vectors of type `Fin 2 → ℝ`. Define \(\texttt{balance}(M,N)=\operatorname{diag}(\sqrt{N/M},\sqrt{M/N})\), \(a(v)=\operatorname{diag}(\sqrt v,1/\sqrt v)\), \(u_x=\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)\), and \(g(d,q)=\left(\begin{smallmatrix}(\sqrt q)^{-1}&0\\d(\sqrt q)^{-1}&\sqrt q\end{smallmatrix}\right)\) as real matrices. Set \(J_0=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\).

```lean
theorem balanceRectDet (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
  (balance M N).det = 1

theorem balanceRectScale (q M N m n : ℝ) (hq : 0 < q) (hM : 0 < M) (hN : 0 < N) :
  Matrix.mulVec (balance M N) ((Real.sqrt q)⁻¹ • ![m, n]) =
    Real.sqrt (M * N / q) • ![m / M, n / N]

theorem orbitPeriodMatrix (q d : ℝ) (hq : 0 < q) :
  g (d + q) q = g d q * !![1, 0; 1, 1]

theorem orbitConjugation (q d p : ℝ) (hq : 0 < q) (hp : 0 < p) :
  J0 * g d q * J0 = a q * u (d / q) ∧
  a (1 / p) * g d q * a p = g (p * d) q

theorem reflectCongruence (q : ℕ) (d : (ZMod q)ˣ) (m n : ZMod q) :
  (-(n : ZMod q) = (d : ZMod q) * m) ↔ ((d : ZMod q) * m = -n)

theorem progressionMatrix (q h L k0 j : ℕ)
  (hq : 0 < q) (hh : 0 < h) (hL : 0 < L) (hj : j < L) :
  a (h : ℝ) * a (L : ℝ) * u ((j : ℝ) / L) *
    a ((q : ℝ) / ((h * L : ℕ) : ℝ)) * u (((h * k0 : ℕ) : ℝ) / q) =
  a (q : ℝ) * u (((h * (k0 + j) : ℕ) : ℝ) / q)
```

In the last declaration read the product \(hL\) in the denominator after natural multiplication and a real cast. The vector equality shows how the normalized ratio arises, and the congruence for the reflected profile follows from \((-n\bmod q)=-(n\bmod q)\) in `ZMod q`.

For exact segmentation, start from the following finite declarations. The lengths and divisions in `segmentCount` and `divisibleSubrun` are all natural.

```lean
def run (a S : ℕ) : Finset ℕ := (Finset.range S).image fun j => a + j

def segmentCount (S q : ℕ) : ℕ := (S + q - 1) / q

def segment (a S q j : ℕ) : Finset ℕ :=
  run (a + j * q) (min q (S - j * q))

theorem interval_points_run (I : RealInterval) :
  ∃ a S : ℕ, 1 ≤ a ∧ (S : ℝ) ≤ I.length + 1 ∧ I.points = run a S

theorem window_run (I : RealInterval) (D X : ℝ) :
  ∃ a S : ℕ, 1 ≤ a ∧ (S : ℝ) ≤ I.length + 1 ∧
    I.points ∩ dyadicSupport D X = run a S

theorem splitRun (a S q : ℕ) (hq : 0 < q) :
  let B := segmentCount S q
  run a S = (Finset.range B).biUnion (segment a S q) ∧
  (∀ i j : ℕ, i < B → j < B → i ≠ j → Disjoint (segment a S q i) (segment a S q j)) ∧
  (∀ j : ℕ, j < B → 1 ≤ (segment a S q j).card ∧ (segment a S q j).card ≤ q ∧
    ∀ r : ZMod q, ((segment a S q j).filter (fun d => (d : ZMod q) = r)).card ≤ 1) ∧
  (B : ℝ) ≤ 1 + (S : ℝ) / q

theorem divisibleSubrun (a S h : ℕ) (hh : 0 < h) :
  let k0 := (a + h - 1) / h
  let L := if S = 0 then 0 else (a + S - 1) / h + 1 - k0
  ((run a S).filter fun d => h ∣ d) =
    (Finset.range L).image (fun j => h * (k0 + j)) ∧ h * L ≤ S + h

theorem runResidueBound (a S q : ℕ) (hq : 0 < q) (r : ZMod q) :
  ((run a S).filter (fun d => (d : ZMod q) = r)).card ≤ segmentCount S q
```

Each residue occurs at most \(B\le1+(S:\mathbb R)/q\) times in the original run. The empty progression uses the empty sum. The nonempty progression invokes `progressionMatrix`. Reduction of \(hk_0\bmod q\) changes the orbit coordinates, while \(\mu(d)\), \(h\mid d\) and the interval endpoints are evaluated on the elements of the original finset.

For the finite bound underlying (4.5), use the following contracts.

```lean
noncomputable def shortResidues (q : ℕ) [NeZero q] (B1 B2 : ℝ) :
    Finset ((ZMod q)ˣ) :=
  Finset.univ.filter fun d =>
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ |(m : ℝ)| ≤ B1 ∧ |(n : ℝ)| ≤ B2 ∧
      (n : ZMod q) = (d : ZMod q) * (m : ZMod q)

theorem shortResidueBound (q : ℕ) (hq : q.Prime) (M N u : ℝ)
  (hM : 0 < M) (hN : 0 < N) (hu : 0 < u) (hu1 : u ≤ 1)
  (h1 : u * Real.sqrt ((q : ℝ) * M / N) < (q : ℝ))
  (h2 : u * Real.sqrt ((q : ℝ) * N / M) < (q : ℝ)) :
  letI : NeZero q := ⟨hq.ne_zero⟩
  let B1 := u * Real.sqrt ((q : ℝ) * M / N)
  let B2 := u * Real.sqrt ((q : ℝ) * N / M)
  let count := (shortResidues q B1 B2).card
  count ≤ 4 * ⌊B1⌋₊ * ⌊B2⌋₊  ∧  (count : ℝ) ≤ 4 * (q : ℝ) * u ^ 2
```

The strict upper bounds on both coordinates imply each is nonzero modulo \(q\) whenever it is nonzero in \(\mathbb Z\). The congruence and \(d\) a unit then exclude either zero coordinate. Map each permitted nonzero pair to the unit given by \(n/m\bmod q\), and apply the finite image cardinal bound. The analytic lattice interface identifies a short nonzero vector with a witness to this predicate.

**Ramaré splitting.** Let \(D,Z:\mathbb R\), \(D>0,\ Z\ge2\), \(S,\mathscr P:\texttt{Finset}\ \mathbb N\), and \(f:\mathbb N\to\mathbb C\). Assume \(S\subseteq\texttt{hardSupport}(2D)\) and each \(p\in\mathscr P\) is prime with \((p:\mathbb R)\ge Z\). Set \(\omega(m)=(\mathscr P.\texttt{filter}(p\mapsto p\mid m)).\texttt{card}\), \(E=S.\texttt{filter}(d\mapsto\omega(d)=0)\), and \(M_p=\texttt{hardSupport}(2D).\texttt{filter}(m\mapsto pm\in S)\). Define \(A_m=\mu_{\mathbb C}(m)/(1+(\omega(m):\mathbb C))\) and
$$
\mathrm{Corr}(S,\mathscr P,f)=\sum_{p\in\mathscr P}\sum_{\substack{m\in M_p\\p\mid m}} A_m f(pm).
$$
The finite contracts use exactly these natural-index sets.

```lean
def primeCount (primes : Finset ℕ) (m : ℕ) : ℕ :=
  (primes.filter fun p => p ∣ m).card

def ramareCoeff (primes : Finset ℕ) (m : ℕ) : ℂ :=
  μC m / (1 + (primeCount primes m : ℂ))

noncomputable def ramareSifted (S primes : Finset ℕ) : Finset ℕ :=
  S.filter fun d => primeCount primes d = 0

noncomputable def ramareFactors (D : ℝ) (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (hardSupport (2 * D)).filter fun m => p * m ∈ S

noncomputable def ramareCorrection (D : ℝ) (S primes : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ p ∈ primes, ∑ m ∈ (ramareFactors D S p).filter (fun m => p ∣ m),
    ramareCoeff primes m * f (p * m)

theorem ramarePrimeSplit (D Z : ℝ) (S primes : Finset ℕ) (f : ℕ → ℂ)
  (hD : 0 < D) (hZ : 2 ≤ Z) (hS : S ⊆ hardSupport (2 * D))
  (hp : ∀ p ∈ primes, p.Prime ∧ Z ≤ (p : ℝ)) :
  (∑ d ∈ S, μC d * f d) =
    (∑ d ∈ ramareSifted S primes, μC d * f d) -
    (∑ p ∈ primes, ∑ m ∈ ramareFactors D S p, ramareCoeff primes m * f (p * m)) +
    ramareCorrection D S primes f

theorem ramareSquareCorrectionBound
  (D Z F : ℝ) (S primes : Finset ℕ) (f : ℕ → ℂ)
  (hD : 0 < D) (hZ : 2 ≤ Z) (hS : S ⊆ hardSupport (2 * D))
  (hp : ∀ p ∈ primes, p.Prime ∧ Z ≤ (p : ℝ))
  (hF : 0 ≤ F) (hf : ∀ d ∈ S, ‖f d‖ ≤ F) :
  ‖ramareCorrection D S primes f‖ ≤ 2 * D * F * ∑ p ∈ primes, ((p : ℝ) ^ 2)⁻¹

theorem ramareSquareCorrectionPrimeTail
  (D Z F : ℝ) (S primes : Finset ℕ) (f : ℕ → ℂ)
  (hD : 0 < D) (hZ : 2 ≤ Z) (hS : S ⊆ hardSupport (2 * D))
  (hp : ∀ p ∈ primes, p.Prime ∧ Z ≤ (p : ℝ))
  (hF : 0 ≤ F) (hf : ∀ d ∈ S, ‖f d‖ ≤ F) :
  ‖ramareCorrection D S primes f‖ ≤
    2 * D * F * (∑' p : ℕ,
      if p.Prime ∧ Z ≤ (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0)
```

The correction counts the positive multiples of \(p^2\) in the support. Taking \(F=\|f\|_{\infty,S}\) (zero when \(S\) is empty) and extending the nonnegative prime sum to all primes \(p\ge Z\) yields the correction bound used in (5.1).

**Selberg square.** For \(Q:\mathbb R\), \(1\le Q\), and \(\mathscr P:\texttt{Finset}\ \mathbb N\) consisting of primes, put \(\Pi=\prod_{p\in\mathscr P}p:\mathbb N\), \(\mathcal A=(\texttt{hardSupport}\ Q).\texttt{filter}(u\mapsto u\mid\Pi)\), and \(\mathfrak G=\sum_{u\in\mathcal A}1/(\operatorname{Nat.totient}(u):\mathbb R)\). Define \(y_u=\mu_{\mathbb R}(u)/((\operatorname{Nat.totient}(u):\mathbb R)\mathfrak G)\) on \(\mathcal A\), with zero elsewhere. Define \(\lambda:\mathbb N\to\mathbb R\) by
$$
\lambda_v=
\begin{cases}
(v:\mathbb R)\displaystyle\sum_{u\in\mathcal A,\ v\mid u}\mu_{\mathbb R}(u/v)y_u,&v\in\mathcal A,\\
0,&v\notin\mathcal A .
\end{cases}
$$
The contract `selbergSquare (Q : ℝ) (primes : Finset ℕ) (hQ : 1 ≤ Q) (hp : ∀ p ∈ primes, p.Prime)` concludes \(\mathfrak G>0,\ \lambda_1=1,\ \forall v:\mathbb N,\ |\lambda_v|\le1\) and the following equalities and inequality.
$$
\begin{aligned}
&\forall u\in\mathcal A,\quad
y_u=\sum_{\substack{v\in\mathcal A\\u\mid v}}\frac{\lambda_v}{(v:\mathbb R)},\\
&\sum_{v,w\in\mathcal A}\frac{\lambda_v\lambda_w}{(\operatorname{Nat.lcm}(v,w):\mathbb R)}
=\sum_{u\in\mathcal A}(\operatorname{Nat.totient}(u):\mathbb R)y_u^2
=\mathfrak G^{-1},\\
&\forall d:\mathbb N,\quad d>0\ \Longrightarrow\
\mathbf1_{\operatorname{Nat.Coprime}(d,\Pi)}
\le\left(\sum_{\substack{v\in\mathcal A\\v\mid d}}\lambda_v\right)^2 .
\end{aligned}
$$
Here the indicator is real, and the denominator is the real cast of the natural least common multiple. The finite square expansion in `FareyGoldbach.finite_square_sieve` supplies a pattern for the last step. Multiplication by a nonnegative orbit weight and summation are finite operations.

**Residues.** The finite operation is extraction of a coefficient from a polynomial over \(\mathbb C\). In these declarations `C` and `X` on the right denote `Polynomial.C` and `Polynomial.X`.

```lean
theorem diagonalDoublePoleCoeff (A c L B0 B1 : ℂ) :
  (((C A + C (2 * c) * X) * (1 + C L * X) * (C B0 + C B1 * X)) :
    Polynomial ℂ).coeff 1 = A * B1 + (A * L + 2 * c) * B0

def coalescedPolynomial (A c x1 B0 B1 : ℂ) : Polynomial ℂ :=
  (C A + C c * X) * (C B0 + C B1 * X) +
  (C (-A) + C c * X) * (1 + C x1 * X) * C B0

theorem coalescedPoleCoeff (A c x1 B0 B1 : ℂ) :
  (coalescedPolynomial A c x1 B0 B1).coeff 0 = 0 ∧
  (coalescedPolynomial A c x1 B0 B1).coeff 1 =
    A * (B1 - x1 * B0) + 2 * c * B0
```

For (6.6), instantiate \(A=a_q\), \(c=a_q\gamma_{\mathrm E}+\ell/q\), \(L=\ell-\log\pi+\partial_s\gamma_\epsilon(0,t)\), \(B_0=B_{q,X}(1-it)\) and \(B_1=B'_{q,X}(1-it)\). The first polynomial represents multiplication of the integrand by \(s^2\), including its factor \(2\). The exterior parity average \(\frac12\sum_\epsilon\mathscr D_\epsilon\) appears in the sentence introducing (6.4). For the coalesced pole in Section 7.2 use \(h=c_{\mathrm{num}}-(1-a)\), \(B_0=B_q(s+1-a)\), \(B_1=B_q'(s+1-a)\), and \(x_1=X'_{q,j}(1-a)/X_{q,j}(1-a)\), where \(c_{\mathrm{num}}\) denotes the second numerator argument. The polynomial comes from multiplying the combined model by \(h\) and keeping terms of degree at most one. The constant vanishes, and the linear coefficient supplies its value at \(h=0\). Apply `FareyGoldbach.DirichletRatios.coalesced_pole_division` to the holomorphic numerator via the analytic interface.

The distinct-pole contract takes \(a,c:\mathbb C\), \(v_0=(1-a-c)/2\), \(v_0\ne0\), and equal residue numerators \(f_+=f_-\). It concludes
$$
1-c-v_0=a+v_0,\quad 1-a-v_0=c+v_0,\quad
1-a-c-v_0=v_0,\quad f_+/v_0+f_-/(-v_0)=0 .
$$
Use `FareyGoldbach.DirichletRatios.reflected_pole_arguments` and `distinct_pole_residue_sum`. The analytic interface supplies equality of the residue numerators by matching the reflected factors and using the evenness of \(G\).

The even-weight algebra takes \(w,c:\mathbb R\to\mathbb C\), \(\ell,t:\mathbb R\), \(\texttt{Function.Even}\ w\), and \(\texttt{Function.Even}\ c\). With \(L(t)=-i(t:\mathbb C)((\ell:\mathbb C)+c(t))\), the declaration `diagonalEvenWeightPair` concludes \(w(t)L(t)+w(-t)L(-t)=0\) for every \(t\). The analytic change of variables \(t\mapsto-t\) then kills the integral of that term. The constant contribution is \(1\) by \(a_q B'_q(1)=1\) and the weight's normalized mass.

### A.2. Exponents and choices of parameters

The finite exponent ledger has the following declaration contracts. All letters standing for exponents and all constants in this block are real.

```lean
theorem mainExponents (b k L : ℝ) (h : MainRange b k) (hL : 1 < L) :
    0 < 2*b - 1 ∧ 0 < 1 - b - k/2 ∧
    L * (rp L (-b))^2 = rp L (1 - 2*b) ∧
    rp L (k/2) * (rp L (-b))⁻¹ * L⁻¹ = rp L (b + k/2 - 1)

theorem benchmarkExponents :
    MainRange (2/3 : ℝ) (1/3 : ℝ) ∧
    2*(2/3 : ℝ) - 1 = 1/3 ∧
    1 - (2/3 : ℝ) - (1/3 : ℝ)/2 = 1/6

theorem zeroHeightPower (q L A : ℝ) (hq : 0 < q) (hL : 1 < L) (hA : 4 < A) :
    L^2 * Real.sqrt ((q * rp L (-A))/q) = rp L (2 - A/2) ∧ 2 - A/2 < 0

theorem shiuPartitionExponents :
    ((9/10 : ℝ) + 1 + 1/100)/2 - 1 = -9/200 ∧
    (1 + (3/5 : ℝ))/2 - 1 = -1/5 ∧
    (9/10 : ℝ) + 1/5 = 11/10 ∧
    1 < (11/10 : ℝ) * (19/20) ∧ (3/5 : ℝ) - 1/5 = 2/5

theorem fixedShiftPowers (η δ : ℝ) (hη : 0 < η ∧ η < 1/2) :
    -(1/2 : ℝ) + (1+δ)*(1/2-η) = -η + δ*(1/2-η) ∧
    -η*(1+δ) = -η - η*δ ∧
    (-η + δ*(1/2-η) < 0 ↔ δ < 2*η/(1-2*η)) ∧
    (-η - η*δ = -η + δ*(1/2-η) ↔ δ = 0)
```

The short-\(M\) count uses \(N/q^{1/5}>q^{1/5}\), so every \(m\le2M\) has \(N/m\gg1\). The cutoff \(N<q/8\) forces the translation index in Section 3.2 to satisfy \(j\ge1\) and \(jq\asymp DM\). The ratio bound there supplies the harmonic sum over \(m\). The short-time decay of the main term uses the additional analytic limit \(\log L=o(L^\alpha)\) for each \(\alpha>0\).

```lean
def CutoffPowers (k δ J K A₀ B₀ t : ℝ) : Prop :=
  1/2 < A₀ ∧ 1 < B₀ ∧ 0 < t ∧
  2-K/2 < -J ∧ 2+k/2-K/2 < -J ∧
  2+k/2-K*(A₀-1/2) < -J ∧ 2+k/2-δ*B₀ < -J ∧
  2*K-2*t < -J ∧ 3*K/2-t < -J

theorem existsCutoffPowers (k δ J : ℝ) (hk : 0 ≤ k) (hδ : 0 < δ) (hJ : 0 < J) :
    ∃ K A₀ B₀ t : ℝ, 0 < K ∧ CutoffPowers k δ J K A₀ B₀ t

def SieveMargins (κ C C₀ Cprime ρ β : ℝ) : Prop :=
  0 < ρ ∧ 0 < β ∧ β < 1/2 ∧
  2*ρ < 1/2 ∧ 2*ρ*(C+1) < κ/2 ∧
  β*(C₀+1) < κ/2 ∧ Cprime*β ≤ ρ/2

theorem existsSieveMargins (κ C C₀ Cprime : ℝ)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hp : 0 ≤ Cprime) :
    ∃ ρ β : ℝ, SieveMargins κ C C₀ Cprime ρ β
```

In `CutoffPowers` the four outer inequalities come from (3.5), and the last two come from (4.6) after division by \(D\), using \((q+D)/D\ll\ell^K\). If \(K\) is already fixed, choose \(t>\max(K+J/2,3K/2+J)\) for the tail. For (6.1) the input logarithmic saving may be chosen as \(J_{\mathrm{loc}}>J+(k+K)/2+3\) to obtain total error \(O(\ell^{-J})\) on summing its \(\ell^{-J_{\mathrm{loc}}}\) term.

For sharp-interval sampling choose \(0<\nu<\sigma/(2(1+c+\sigma))\), so \(-\sigma+\nu(c+\sigma)<-\sigma/2\). After this choice \(\kappa>0\) and \(C,C_0\ge0\) are the exponents in (4.9) and (4.12). Take \(Q=q^\rho\), \(P=q^\beta\). The square-sieve conditions in `SieveMargins` are those of Section 5.2. The prime-block condition is the strict margin of (5.2). The names \(C_h\) and \(C_{\rm sum}\) in A.3 denote the inputs \(C\) and \(C_{\rm prime}\) to `SieveMargins`. Use for \(C_{\rm prime}\) a uniform constant in \(\sum_{p\le y}(\log p)/p\le C_{\rm prime}\log y\) for \(y\ge2\). Then on the full divisor distribution of (5.4), \(\mathbb E\log u\le C_{\rm prime}\beta\ell\le\frac12\rho\ell=\frac12\log Q\). Markov's inequality leaves at least half the mass on \(u\le Q\). The strict power margins absorb the Sobolev factor \(q^{o(1)}\).

Fix the target \(J\), the input \(K\), and the common profile support and seminorm bounds before choosing the orbit cutoff and sieve parameters. Choose \(t\) for the tail, fix the resulting derivative-norm powers, take \(\rho,\beta\) as above, and then choose the exponent \(H\) in \(Z=\ell^H\) to absorb \(UZ^{-1/4}\) and \(U/Z\) in (5.1)–(5.2). All these choices precede \(q\), the particular profile, and the admissible \(D,M,N,I\). Only the corresponding lower threshold for \(q\) is needed to ensure \(2<Z\le P\) and the uniform bounds in A.3. In proving the main theorem, first fix the outer savings and choose the outer parameters. The resulting \(K\) is then an input to this inner selection.

### A.3. Analytic interfaces

The following are typed contract schemas. A quantified error is written as a norm inequality with its bounding constant outside the variables on which it is uniform. Constants in bounds are positive reals and thresholds \(q_0\) are natural numbers. Each contract defines a \(\texttt{Prop}\) on the analytic objects specified below. The optional wrapper collects the interfaces for a later implementation. The declarations in A.4 identify the fields that each result uses.

~~~lean
structure AnalyticInputs : Prop where
  heightAFE : HeightAFESpec
  outerCount : OuterCountSpec
  lattice : LatticeSpec
  orbitSampling : OrbitSamplingSpec
  hecke : HeckeSpec
  sieveMass : SieveMassSpec
  finiteDiagonal : FiniteDiagonalSpec
  displacedDiagonal : DisplacedDiagonalSpec
  summation : SummationSpec
~~~

Use \(\texttt{rp}\) for real powers and \(x^s=\exp(s\log x)\in\mathbb C\) for \(x>0,\ s\in\mathbb C\). Natural indices in real or complex formulas are coerced to the indicated type. For compact support \(S\subseteq(0,\infty)\times(\mathbb R\setminus\{0\})\) and bounds \(B:\mathbb N\to\mathbb R\), an admissible profile is \(\phi:\texttt{Profile}\) with \(\texttt{ProfileBounds}\ S\ B\ \phi\). When using the reflected profile take the corresponding reflected \(S\) and the same seminorm bounds. Smooth height weights are functions \(w:\mathbb R\to\mathbb C\) integrated against Lebesgue measure. Haar measures on the lattice space and on congruence covers are probability Haar on the specified components. Norms of complex values are complex norms. Derivative sup norms of a compact smooth test include the order-zero term.

**\(\texttt{HeightAFESpec : Prop}\).** The inputs are \(q:\mathbb N\) with \(\texttt{OddPrime}(q)\), \(\epsilon:\mathrm{Fin}\ 2\), a primitive \(\chi\) of parity \(\epsilon\), and \(t:\mathbb R\). The exact equality is (2.1), with absolutely summable series over positive natural \(m,n\), and with \(V_\epsilon:(0,\infty)\times\mathbb R\to\mathbb C\) the Mellin integral of Section 2. The completed product has root-number product one, and its normalized conductor is \((q/\pi)^s\). The analytic bounds have the following quantifiers:

- For every \(H,A>0\) and \(j,r:\mathbb N\), there is \(C\) such that for \(0<\tau\le1\), \(|u|\le H\) and either parity, the norm of \((x\partial_x)^r\partial_u^j(V_\epsilon(x,\tau u)-1)\) is at most \(Cx^{1/8}\) for \(0<x\le1\). The norm of \((x\partial_x)^r\partial_u^jV_\epsilon(x,\tau u)\) is at most \(Cx^{-A}\) for \(x\ge1\). The Mellin shift used for the first bound has residue \(1\).
- For every fixed compact smooth \(w\), \(A_0,B_0>0\) and \(r,s:\mathbb N\), there is \(C\) such that for all odd primes \(q\), \(0<\tau\le1\), \(M,N\ge1\) and \(m/M,n/N\in[1/2,2]\), the norm of \((m\partial_m)^r(n\partial_n)^s K_\epsilon(m,n)\) is bounded by \(C W_{M,N}\) with \(W_{M,N}\) from (2.2). The point-height version replaces the kernel by \(V_\epsilon(mn/q,0)\) and uses \(W_{M,N}=(1+MN/q)^{-A_0}\). These fields give common support and seminorm data \(S,B\) for the normalized profiles (2.4).

**\(\texttt{OuterCountSpec : Prop}\).** Its two analytic fields are the ordinary divisor estimate and Shiu on prime moduli. For every \(\varepsilon>0\) there is \(C_\varepsilon\) with \(\tau_2(n)\le C_\varepsilon n^\varepsilon\) for every \(n:\mathbb N\) with \(n\ge1\). For every \(0<\alpha,\beta<1\), there are \(C,x_0>0\) such that for every real \(x\ge x_0\), real \(y\) with \(x^\beta\le y\le x\), odd prime \(q\le y^{1-\alpha}\), and \(a:\texttt{(ZMod q)ˣ}\),
$$
\sum_{\substack{n\in\mathbb N,\ x-y<n\le x\\(n:\mathbb Z/q\mathbb Z)=(a:\mathbb Z/q\mathbb Z)}}\tau_2(n)
\le C\,y\log(2x)/(q-1).
$$
The sum is a \(\texttt{Finset}\) sum over the indicated interval. The short-\(M\) branch uses the finite translated-interval count of Section 3, giving \(C DMN/q\) when \(M<q^{1/5}\), \(MN>q^{3/5}\) and \(N<q/8\). The matching finite count for \(N\ge q/8\) and the principal coefficient are proved within the outer estimate. Thus the uniform remaining-block bound (3.4) depends only on the two stated analytic fields and finite counting.

~~~lean
noncomputable def shiuSupport (q : ℕ) (x y : ℝ) (a : (ZMod q)ˣ) : Finset ℕ :=
  (hardSupport x).filter fun n => x-y < (n : ℝ) ∧ (n : ZMod q) = (a : ZMod q)

def PrimeShiuSpec (τ₂ : ℕ → ℕ) : Prop :=
  ∀ (α β : ℝ), 0 < α → α < 1 → 0 < β → β < 1 →
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ (x y : ℝ) (q : ℕ) (a : (ZMod q)ˣ),
        x₀ ≤ x → rp x β ≤ y → y ≤ x → OddPrime q →
        (q : ℝ) ≤ rp y (1-α) →
        (∑ n ∈ shiuSupport q x y a, (τ₂ n : ℝ)) ≤
          C * y * Real.log (2*x) / ((q : ℝ)-1)
~~~

**\(\texttt{LatticeSpec : Prop}\).** Use the lattice type \(\mathscr X= \mathrm{SL}_2(\mathbb R)/\mathrm{SL}_2(\mathbb Z)\), with \(\lambda,\mathcal H:\mathscr X\to\mathbb R\) and \(\lambda>0\). For \(z>0\), \(\phi:\mathbb R\times\mathbb R\to\mathbb C\) as above, define \(F_z,U_z,G_T:\mathscr X\to\mathbb C\), \(m_z,c_T:\mathbb C\), and \(H_T:\mathscr X\to\mathbb R\) by Sections 4.1–4.2 and 5.2. The tests \(G_T,H_T\) depend on the fixed smooth height cutoff and centering test \(\psi\) of Section 4.2. The fields are:

- For every \(S,B\) there is \(C_{S,B}\) such that for every admissible \(\phi\) and every \(z>0\),
  \(\int F_z=m_z=z\int_{\mathbb R^2}\phi\) and \(\int\|F_z\|\le z\int_{\mathbb R^2}\|\phi\|\le C_{S,B} z\).
  For every fixed derivative order \(j\) there is \(C_{S,B,j}\) with \(\|\partial^j F_z(\mathcal L)\|\le C_{S,B,j}(z+\sqrt z\,\mathcal H(\mathcal L))\) for every lattice \(\mathcal L\). The height has compact sublevel sets and is uniformly comparable to \(1+\lambda^{-1}\). There is an absolute \(C\) with \(m_{\mathscr X}(\{\lambda\le u\})\le Cu^2\) for \(0<u\le1\).
- For each fixed \(S,B\), there are \(C,T_0>0\) such that for every \(z>0\), every admissible \(\phi\), and \(T\ge T_0\), \(G_T,H_T\) are compact and smooth, \(\int G_T=0\), \(\int\|G_T\|\le Cz\), \(|c_T|\le C(z/T^2+\sqrt z/T)\), \(H_T\ge\|G_T\|\) pointwise, and \(\int H_T\le Cz\). For every fixed order \(j\) their \(C^j\) norms are at most a fixed constant times a fixed power of \(1+T+z+z^{-1}\). The constants for derivative order \(j\) may depend on \(j,S,B\) and the fixed smooth cutoffs.
- The Euler summation field takes \(S,B\) and returns \(C_{S,B}\) such that, for all admissible positive-quadrant profiles and \(M,N\ge1\), the sum \(\sum_{m,n}\phi(m/M,n/N)\) over positive natural \(m,n\) differs from \(MN\int\phi\) by at most \(C_{S,B} MN(M^{-1}+N^{-1})\).

The discrete bounds used with these fields are derived in Section 4.2. Fix \(b,k,\delta,K,S,B\) as in the main theorem and (4.1). There are \(C,q_0\) such that for every \(q:\mathbb N\) with \(q\ge q_0\), \(D,M,N:\mathbb R\), and \(I:\texttt{RealInterval}\) satisfying \(\texttt{InnerBox}\ q\ b\ k\ \delta\ K\ D\ M\ N\ I\), for every admissible \(\phi\), and for every \(T\ge T_0\), the sum in (4.6) is at most \(C(q+D)(z/T^2+\sqrt z/T)\). This follows by integrating the discrete count in A.1 with the preceding height bounds. If \(T=\ell(q)^t\) with fixed \(t>0\), the zero-residue equalities \(G_T(y_0)=H_T(y_0)=0\) hold uniformly for \(q\ge q_0(t)\).

**\(\texttt{OrbitSamplingSpec : Prop}\).** The raw field quantifies \(\exists \sigma>0,\ c\ge1,\ j_0:\mathbb N,\ C>0\) followed by every level \(L_0:\mathbb N_{>0}\), sample length \(L:\mathbb N_{>0}\), basepoint \(x\) on the projective principal cover, and compact smooth \(\Phi\) on that cover. The norm of the difference between the \(L\)-point average in (4.7) and \(\int\Phi\,dm_x\) is at most \(C[\Gamma(1):\Gamma(L_0)]^{1/2}\|\Phi\|_{C^{j_0}}\max(1,\mathrm{inj}(x)^{-c}) L^{-\sigma}\). The Haar measure \(m_x\) is on the component of \(x\). A test pulled back to the positive component from a \(\Gamma_0(L_0)\) quotient is extended by zero on the other component. For squarefree odd \(L_0=pp'\) with distinct primes this gives the bound \(C L_0^{3/2}\) on the index factor.

The sharp sampling fields follow from this estimate and A.1's interval identities. Fix a segment \(S:\texttt{RealInterval}\) with \(1\le S.\mathrm{lo}\), at most \(q\) consecutive integer points, and real length at most \(q\). On the base quotient take \(h:\mathbb N\) with \(1\le h\le q^{1/2}\) and let \(L\) be the actual number of \(h\)-divisible elements of \(S.\mathrm{points}\). There are absolute \(\kappa>0,C_h\ge0,C>0\) such that the sum differs from \(L\int\Phi\) by at most \(Cq^{1-\kappa} h^{C_h}\|\Phi\|_{C^{j_0}}\). On the \(\Gamma_0(L_0)\) quotient also require \(1\le S.\mathrm{lo}\), take \(h=1\), and use the actual count \(L=(S.\mathrm{points}).\mathrm{card}\). The error about \(L\int\Phi\) is at most \(Cq^{1-\kappa} L_0^{3/2}\|\Phi\|_{C^{j_0}}\) at levels \(L_0=pp'\). In each version, first center by the actual count. The positive-interval estimate \(|L-S.\mathrm{length}/h|\le1\) then permits centering by \((S.\mathrm{length}/h)\int\Phi\), at an additional cost of at most \(\|\Phi\|_\infty\). The basepoint injectivity field for a long segment is \(\mathrm{inj}(a(q/(hL))u_{hk_0/q}\Gamma(L_0))\ge c_{\rm inj}q^{-\nu}\) for \(L\ge q^{1-\nu}/h,\ hL\le2q\), after reduction of the unipotent parameter. Here \(c_{\rm inj}>0\) is absolute and \(\nu\) is fixed with the margin in A.2. Left translation by \(A\) preserves Haar integrals and \(L^p\) norms, and costs a fixed power of \(\max(M/N,N/M)\) on \(C^{j_0}\) norms.

For the rectangular divisibility estimate, the precise form of the sampling error in (4.9) is as follows. Fix \(b,k,\delta,K\), the derivative-norm bounds by powers of \(\ell(q)\) for the test family, and \(\omega>0\). Then there are \(C_\omega,q_0\) such that for every qualifying \(\texttt{InnerBox}\) with \(q\ge q_0\), every \(1\le h\le q^{1/2}\), and every test in that family, the norm of the error in (4.9) is bounded by \(C_\omega(1+D/q)q^{1-\kappa+\omega}h^{C_h}\). This follows from the sharp segment fields, the left translation estimate and \(b+\delta<1\), with the integer divisibility tested on \(I.\mathrm{points}\).

**\(\texttt{HeckeSpec : Prop}\).** For every pair of distinct odd primes \(p,p'\) and every smooth compact \(f:\mathscr X\to\mathbb C\) with \(\int f=0\), the probability-Haar pairing of Section 4.4 equals the normalized Hecke pairing (4.10), with fiber of size \((p+1)(p'+1)\). There is an absolute \(C\) such that for every such pair and every \(g\in L^2_0(\mathscr X)\), \(\|T_{pp'}g\|_2\le C(pp')^{-1/2+7/64}\|g\|_2\). The proof uses the weaker Haar bound with exponent \(-1/4\) in (4.11). Together with the cover sampling field this gives (4.12). Fix \(b,k,\delta,K,S,B,t\), \(0<\beta<1/2\) and \(\omega>0\). There are \(C_\omega,q_0\) such that for every \(\texttt{InnerBox}\) tuple with \(q\ge q_0\), \(G_T\) with \(T=\ell^t\) from an admissible profile, \(R\le q^\beta\), and distinct \(p,p'\in[R,2R)\) in the sieve range, the norm of the correlation over \(I/p\cap I/p'\) is at most
$$
C_\omega\left(\frac{D}{R^{3/2}}\|G_T\|_2^2+
       (1+D/q)q^{1-\kappa+\omega}R^{C_0}\right).
$$
The modulus-loss exponent \(C_0\) is fixed by the derivative order and level factor before \(\beta,\omega\) are chosen.

**\(\texttt{SieveMassSpec : Prop}\).** There are absolute \(C_{\rm sum},c_{\rm prod}>0\) such that for all real \(2\le Z\le P\),
$$
\sum_{\substack{Z\le p\le P\\p\ {\rm prime}}}\frac{\log p}{p}
 \le C_{\rm sum}\log P,\qquad
\prod_{\substack{Z\le p\le P\\p\ {\rm prime}}}(1-1/p)^{-1}
\ge c_{\rm prod}\frac{\log P}{\log Z}.
$$
The inputs are finite prime sets in \(\mathbb N\), including their real endpoints. With \(Q=q^\rho\), \(P=q^\beta\), the hypothesis \(C_{\rm sum}\beta\le \rho/2\) gives at least half the product mass on the admissible finite divisors \(u\le Q\), by Markov applied to \(\log u\). The resulting lower bound is \(\mathfrak G\ge (c_{\rm prod}/2)(\log P/\log Z)\).

~~~lean
noncomputable def primeWindow (Z P : ℝ) : Finset ℕ :=
  (hardSupport P).filter fun p => p.Prime ∧ Z ≤ (p : ℝ)

def SieveMassSpec : Prop :=
  ∃ Csum cprod : ℝ, 0 < Csum ∧ 0 < cprod ∧
    ∀ (Z P : ℝ), 2 ≤ Z → Z ≤ P →
      (∑ p ∈ primeWindow Z P, Real.log (p : ℝ)/(p : ℝ)) ≤ Csum * Real.log P ∧
      cprod * Real.log P / Real.log Z ≤
        ∏ p ∈ primeWindow Z P, (1 - (p : ℝ)⁻¹)⁻¹
~~~

**\(\texttt{FiniteDiagonalSpec : Prop}\).** The inputs are \(q:\mathbb N\) an odd prime, \(X:\mathbb R\) with \(X\ge1\), \(t:\mathbb R\), \(v:\mathbb R\), and \(\epsilon:\mathrm{Fin}\ 2\). Define \(B_{q,X}:\mathbb C\to\mathbb C\) by the \(\texttt{hardSupport}\ X\) sum in Section 6.2 filtered by \(q\nmid d\). Let \(B_q\) denote the holomorphic reciprocal of \(\zeta_q\) at the points used, including its extension at \(1\). Write \(a_q=1-q^{-1}\).

- For every \(J>0\) there is \(C_J\) with \(\left|\sum_{n\in\texttt{hardSupport}\ y}\mu(n)\right|\le C_J y(\log(2y))^{-J}\) for \(y\ge1\). The coprime variant (6.3) follows by the exact identity \(\sum_{h\ge0}M(y/q^h)\); the constant is uniform in \(q\).
- For every fixed \(J,H>0\) there is \(C_{J,H}\) such that for all \(q,X,v\) and \(|t|\le H\),
  \(\|B_{q,X}(7/8+i(v-t))\|\le C_{J,H}(1+|v|) X^{1/8}(\log(2X))^{-J}\). On the residue line the differences of the value and its complex derivative from \(B_q(1-it)\) and \(B'_q(1-it)\) sum in norm to at most \(C_{J,H}(\log(2X))^{-J}\). Both fields follow by Abel summation with the coprime bound, including convergence of the differentiated boundary values.
- For every fixed \(J,H>0\) there is \(C_{J,H}\) so that the move of (6.4) to \(\Re s=-1/8\) has error at most \(C_{J,H}q^{-1/8}X^{1/8}(\log(2X))^{-J}\), uniformly for \(|t|\le H\) and either parity. Its integrand on that line uses \(B_{q,X}\). The local zeta germ supplies the coefficients \(a_q/(2s)+a_q\gamma_{\rm E}+\ell(q)/q+O_q(s)\). The gamma germ and \(G(0),G'(0)\) give the other inputs of A.1's coefficient identity. The residue coefficient \(c_\epsilon(t,q)\) is even in \(t\) and uniformly bounded for \(|t|\le H\).
- There are absolute \(c_*>0,C>0\) such that for all odd primes \(q\) and \(|t|\le c_*\), \(B_q(1)=0\), \(a_q B_q'(1)=1\),
  \(\|B_q(1-it)+it/a_q\|\le C t^2\), and \(\|B_q'(1-it)-B_q'(1)\|\le C|t|\). The substitution \(B_{q,X}\mapsto B_q\) in the diagonal uses the residue-line field only. For a fixed normalized even compact weight and \(\tau>0\), the integral of \(t\mapsto it(\ell(q)+c_\epsilon(t,q))\) against \(w_\tau\) is zero by change of variable.

The last field can be represented as follows, with \(\texttt{B}\) the analytic extension of the reciprocal and \(\texttt{deriv}\) taken over \(\mathbb C\).

~~~lean
def TaylorAtOneSpec (B : ℕ → ℂ → ℂ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ (q : ℕ), OddPrime q →
      let A : ℂ := 1 - (q : ℂ)⁻¹
      B q 1 = 0 ∧ A * deriv (B q) 1 = 1 ∧
      ∀ (t : ℝ), |t| ≤ r →
        let u : ℂ := 1 - (t : ℂ) * Complex.I
        ‖B q u + (t : ℂ)*Complex.I/A‖ ≤ C*t^2 ∧
        ‖deriv (B q) u - deriv (B q) 1‖ ≤ C*|t|
~~~

**\(\texttt{DisplacedDiagonalSpec : Prop}\).** Fix \(0<\eta<1/2,\ C,K_*>0\) and \(\varepsilon>0\), and choose \(0<\nu<\min(\eta,\varepsilon/4)\) before choosing constants \(C',q_0\). The uniform inputs are odd primes \(q\ge q_0\), \(a,c,s:\mathbb C\) with real parts \(1/2,1/2,1/2+\eta\) respectively and imaginary parts bounded in absolute value by \(C\ell(q)\), \(1\le X\le q^{K_*}\), and \(j:\mathrm{Fin}\ 2\). The fields are the two absolutely convergent approximate-functional-equation branches of Section 7.2, their envelope \((1+mn/\mathcal Q)^{-R}\) for each fixed \(R>0\) with \(\mathcal Q\ll_C q\ell(q)\), and the diagonal operations below. The multiplier \(X_{q,j}(a)X_{q,j}(c)\) has modulus one.

- The hard-support diagonal extends to all \(d\ge1\) at cost bounded by \(C'X^{-\eta}\ell(q)\) in both branches combined. The integrals on \(\Re v=2\) are the specified direct integrand with \(\zeta_q(a+c+2v)/\zeta_q(s+c+v)\) and the reflected integrand. The reciprocal zeta arguments have real part at least \(1+\nu\) on the contour strip up to the moved line \(\Re v=-\eta+\nu\). The sum of the norms of the moved integrals is at most \(C' q^{-\eta+\varepsilon}\).
- For \(a+c\ne1\), the factors of the residues at \(v=\pm(1-a-c)/2\) obey the exact reflection identity of Section 7.2. The pole cancellation is certified by A.1. For \(c=c_0=1-a\), the sum of the two model terms extends holomorphically in a neighborhood of coalescence and its value is \(A(B_1-x_1B_0)+2CB_0\) with the germ data in A.1. This bracket, before multiplication by the parity coefficient, has norm at most \(C'q^\varepsilon\) throughout the height box, including coalescence. Use this bound to change the equality coefficient \(1/2\) into the parity normalization \(\#\mathcal X_j(q)/(q-1)\).

The optional \(\texttt{SmoothReciprocalTailSpec}\) for the infinite-ratio comparison has an additional assumption of the zero-free and reciprocal bounds under Dirichlet GRH. For a fixed smooth reciprocal cutoff equal to one on \([0,1]\), a fixed polynomial length range, and positive \(\eta,\varepsilon\) in the range of Section 7.2, its tail is at most \(Cq^\varepsilon X^{-\eta}\) in the bounded height box. This field is used exclusively for the infinite-ratio comparison.

**\(\texttt{SummationSpec : Prop}\).** These fields can be proved separately using real-variable inequalities. One field takes \(D\ge1\), an interval \(I\subseteq[D,2D]\), \(a:\mathbb N\to\mathbb C\) and \(B\ge0\) such that every prefix \(I.\mathrm{points}\cap[1,x]\), \(x:\mathbb R\), has \(\left\|\sum a_d\right\|\le B\). It gives \(\left\|\sum_{d\in I.\mathrm{points}}a_d/\sqrt d\right\|\le2BD^{-1/2}\).

- For \(X\ge1\), \(q\ge3\), the sum of \(\sqrt{D/q}\) over \(D=2^j\le X,\ j:\mathbb N\), is at most \(C\sqrt{X/q}\) with \(C\) absolute. For every \(0<\eta<1/2\) there is \(C_\eta\) such that the sum of \(D^{1/2-\eta}\) over those \(D\) is at most \(C_\eta X^{1/2-\eta}\).
- For each fixed \(A_0>1/2\), there is \(C_{A_0}\) such that the product-scale series of \(\sqrt z(1+z)^{-A_0}\) over \(z=2^j/q,\ j\in\mathbb Z\), is at most \(C_{A_0}\) for all \(q\ge3\). For each \(R>1/2\) there is \(C_R\) so that for all \(\mathcal Q\ge1\), the sum of \(\sqrt{MN}(1+MN/\mathcal Q)^{-R}\) over \(M=2^m,N=2^n,\ m,n:\mathbb N\), is at most \(C_R\sqrt{\mathcal Q}\log(2\mathcal Q)\). Its finite multiplicity at \(MN=2^j\) is \(j+1\) for \(j:\mathbb N\), which also gives the zero-height aspect bound.
- For each \(B_0>1\) there is \(C_{B_0}\) such that the aspect series \(\sum_{h\in\mathbb Z}(1+\tau |h|\log 2)^{-B_0}\) is at most \(C_{B_0}/\tau\) for \(0<\tau\le1\). For each \(a>0\), \(\log u/u^a\to0\) as \(u\to+\infty\).

### A.4. Conclusions and their dependencies

Fix the common support `S : Set (ℝ × ℝ)` and derivative bounds `B : ℕ → ℝ` before the large-prime threshold. A profile for support `S` reflects to one for `reflectSupport S` with the same sequence `B`.

```lean
def MainRange (b k : ℝ) : Prop :=
  1/2 < b ∧ b < 1 ∧ 0 ≤ k ∧ k < 2*(1-b)

noncomputable def RealInterval.units (I : RealInterval) (q : ℕ) : Finset ℕ :=
  I.points.filter fun d => ¬ q ∣ d

def AdmissibleSupport (S : Set (ℝ × ℝ)) : Prop :=
  IsCompact S ∧ S ⊆ {p | 0 < p.1 ∧ p.2 ≠ 0}

def reflectSupport (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, -p.2)) '' S
```

#### The centered estimates and the complete block

For an input satisfying `InnerBox q b k δ K D M N I`, set \(z=MN/q\). Define three complex quantities by the following finite sums.
$$
\begin{aligned}
\operatorname{CenterSum}(q,M,N,I,\phi)
 &=\sum_{d\in I.\mathrm{units}\ q}\mu(d)\,[F_z(y_d)-m_z],\\
\operatorname{AbelSum}(q,M,N,I,\phi)
 &=\sum_{d\in I.\mathrm{units}\ q}\frac{\mu(d)}{\sqrt d}\,[F_z(y_d)-m_z],\\
\operatorname{OffDiagBlock}(q,D,M,N,I,\phi,\epsilon,W)
 &=\frac{W}{\sqrt{MN}}\sum_{d\in I.\mathrm{units}\ q}\frac{\mu(d)}{\sqrt d}
   \sum_{\substack{m,n\ge1\\q\nmid mn}}\phi(m/M,n/N)\,C_\epsilon(d,m,n),\\
C_\epsilon(d,m,n)
 &=\mathbf1_{dm\equiv n\ (q),\,dm\ne n}
   +(-1)^\epsilon\mathbf1_{dm\equiv -n\ (q)}
   -\frac{2\mathbf1_{\epsilon=0}}{q-1}.
\end{aligned}
$$
The two inner ranges of `OffDiagBlock` are the closed intervals `[M/2,2M]` and `[N/2,2N]`, converted to positive-natural finsets by `RealInterval.points`. The congruences are equalities in `ZMod q`, the exact equality test `dm ≠ n` is over `ℕ`, and `ε : Fin 2`. The predicate `DyadicProfile φ` says that \(\phi\) vanishes outside `[1/2,2] × [1/2,2]`. The sign reflection in `CenterSum` and `AbelSum` uses the corresponding reflected support bounds. The scalar `W : ℝ` in `OffDiagBlock` is instantiated in (6.1) by \(W_{M,N}\) from (2.2) for fixed \(A_0,B_0\) and \(\tau=\ell^{-b}\).

The estimate constants are positive reals, the threshold `q₀` is a natural number, and `I` may use either convention independently at each endpoint. The same constants apply to every prefix used for Abel summation.

```lean
noncomputable def CenterError (q : ℕ) (z J C₀ C₁ : ℝ) : ℝ :=
  C₀ * z * Real.log (ell q) / ell q + C₁ * rp (ell q) (-J)

def InnerUniform (b k δ K : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ)
    (P : ℕ → ℝ → ℝ → ℝ → RealInterval → Profile → ℝ → ℝ → Prop) : Prop :=
  ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∃ q₀ : ℕ,
    ∀ (q : ℕ), q₀ ≤ q → OddPrime q →
      ∀ (D M N : ℝ) (I : RealInterval) (φ : Profile),
        InnerBox q b k δ K D M N I → ProfileBounds S B φ →
        P q D M N I φ C₀ C₁

def CenteredRect (b k δ K J : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ) : Prop :=
  InnerUniform b k δ K S B (fun q D M N I φ C₀ C₁ =>
    ‖CenterSum q M N I φ‖ ≤
      D * CenterError q (M*N/(q : ℝ)) J C₀ C₁)

def AbelRect (b k δ K J : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ) : Prop :=
  InnerUniform b k δ K S B (fun q D M N I φ C₀ C₁ =>
    ‖AbelSum q M N I φ‖ ≤
      Real.sqrt D * CenterError q (M*N/(q : ℝ)) J C₀ C₁)

def RectBlock (b k δ K J : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ) : Prop :=
  InnerUniform b k δ K S B (fun q D M N I φ C₀ C₁ =>
    ∀ (ε : Fin 2) (W : ℝ), DyadicProfile φ → 0 ≤ W →
      let z := M*N/(q : ℝ)
      ‖OffDiagBlock q D M N I φ ε W‖ ≤ W * Real.sqrt (D/(q : ℝ)) *
        (C₀ * Real.sqrt z * Real.log (ell q) / ell q
          + C₁ / Real.sqrt z * rp (ell q) (-J)
          + C₀ * Real.sqrt z * (M⁻¹ + N⁻¹ + (q : ℝ)⁻¹)))
```

Here are the corresponding theorem signatures. The finite contracts of A.1 and the parameter ledger of A.2 enter as previously proved lemmas. `AdmissibleSupport S` requires \(S\) to be compact and contained in \((0,\infty)\times(\mathbb R\setminus\{0\})\). `RectParameters` records the inequalities for the rectangular lemma.

```lean
def RectParameters (b k δ K J : ℝ) : Prop :=
  MainRange b k ∧ 0 < δ ∧ δ < 1-b ∧ 0 < K ∧ 0 < J

theorem centeredRect
    (lat : LatticeSpec) (sample : OrbitSamplingSpec)
    (hecke : HeckeSpec) (mass : SieveMassSpec)
    (b k δ K J : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ)
    (hpar : RectParameters b k δ K J)
    (hs : AdmissibleSupport S) :
    CenteredRect b k δ K J S B

theorem abelRect
    (sum : SummationSpec)
    (b k δ K J : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ)
    (hpar : RectParameters b k δ K J)
    (hc : CenteredRect b k δ K J S B) :
    AbelRect b k δ K J S B

theorem rectBlock
    (lat : LatticeSpec)
    (b k δ K J : ℝ) (S : Set (ℝ × ℝ)) (B : ℕ → ℝ)
    (hpar : RectParameters b k δ K J)
    (ha : AbelRect b k δ K J S B)
    (hr : AbelRect b k δ K J (reflectSupport S) B) :
    RectBlock b k δ K J S B
```

The four analytic inputs to `centeredRect` yield the cusp tail, sharp sampling, prime correlations, and weighted sieve mass. The theorem `abelRect` uses the Abel field of `SummationSpec`, raising the threshold until \(q\ell^{-K}\ge1\). The theorem `rectBlock` invokes orbit reflection and parity from A.1 and rectangular Euler summation from `LatticeSpec`. Its threshold is large enough for the inner range to exclude \(dm=n\) and \(q\mid mn\) on the profile support. The proof takes common error constants and a common threshold for the two profile signs before taking the block sum.

#### Theorem 1 and Proposition 2

Use `MomentAverage q X w τ` for \(\mathcal M(q,X;w_\tau)\) of Section 1. The predicate `NormalizedEvenTest w` for `w : ℝ → ℂ` requires smoothness, compact support, evenness, and integral \(1\) with respect to Lebesgue measure. The function `MomentZero q X` denotes the sum of Proposition 2(i) with the same primitive-character normalization. The function `ShiftMoment q X j a c s` denotes \(R_j^{(X)}(a,c;s)\) of Section 7.2. All three take `X : ℝ`, summing the twist \(P_X\) over `hardSupport X`. The average uses \(1/((q:\mathbb R)-1)\). In `ShiftModel q j a c s`, multiply the two terms of Proposition 2(ii) by \(N_j/((q:\mathbb R)-1)\) and use the coalesced-pole value in Section 7.2 when \(a+c=1\).

```lean
def NormalizedEvenTest (w : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.Even w ∧
    (∫ t, w t) = 1

def MainMomentConclusion (w : ℝ → ℂ) (b k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (q : ℕ), q₀ ≤ q → OddPrime q →
      let l := ell q
      let X := (q : ℝ) * rp l k
      let τ := rp l (-b)
      1 ≤ X ∧ ‖MomentAverage q X w τ - 1‖ ≤
        C * (rp l (1 - 2*b) + rp l (b + k/2 - 1) * Real.log l)

def ZeroMomentConclusion (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (q : ℕ), q₀ ≤ q → OddPrime q →
      let l := ell q
      let X := (q : ℝ) * rp l (-A)
      1 ≤ X ∧ ‖MomentZero q X - 1‖ ≤ C * Real.sqrt (X/(q : ℝ)) * l^2

def ShiftWindow (q : ℕ) (η Cht : ℝ) (a c s : ℂ) : Prop :=
  a.re = 1/2 ∧ c.re = 1/2 ∧ s.re = 1/2 + η ∧
  |a.im| ≤ Cht * ell q ∧ |c.im| ≤ Cht * ell q ∧ |s.im| ≤ Cht * ell q

def ShiftMomentConclusion (η Cht K eps : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (q : ℕ), q₀ ≤ q → OddPrime q →
      ∀ (X : ℝ) (j : Fin 2) (a c s : ℂ),
        1 ≤ X → X ≤ rp (q : ℝ) K → ShiftWindow q η Cht a c s →
        ‖ShiftMoment q X j a c s - ShiftModel q j a c s‖ ≤
          C * rp (q : ℝ) eps *
            (rp X (-η) + rp (q : ℝ) (-1/2) * rp X (1/2 - η)
              + rp (q : ℝ) (-η))

theorem oneSidedMoebiusMoment
    (afe : HeightAFESpec) (outer : OuterCountSpec)
    (lat : LatticeSpec) (sample : OrbitSamplingSpec)
    (hecke : HeckeSpec) (mass : SieveMassSpec)
    (diag : FiniteDiagonalSpec) (sum : SummationSpec)
    (w : ℝ → ℂ) (b k : ℝ)
    (hw : NormalizedEvenTest w) (hb : MainRange b k) :
    MainMomentConclusion w b k

theorem zeroHeightMoment
    (afe : HeightAFESpec) (outer : OuterCountSpec)
    (diag : FiniteDiagonalSpec) (sum : SummationSpec)
    (A : ℝ) (hA : 4 < A) :
    ZeroMomentConclusion A

theorem positiveDisplacementMoment
    (outer : OuterCountSpec) (diag : DisplacedDiagonalSpec) (sum : SummationSpec)
    (η Cht K eps : ℝ) (hη : 0 < η ∧ η < 1/2)
    (hCht : 0 ≤ Cht) (hK : 0 ≤ K) (heps : 0 < eps) :
    ShiftMomentConclusion η Cht K eps
```

The public target `oneSidedMoebiusMoment` fixes `w b k` and takes `NormalizedEvenTest w` and `MainRange b k` before returning `MainMomentConclusion w b k`. Its proof uses `HeightAFESpec`, `OuterCountSpec`, `rectBlock`, `FiniteDiagonalSpec`, and `SummationSpec`. The proof fixes \(w,b,k\), chooses \(\delta,K,A_0,B_0\) for the outer trim, takes normalized profile bounds from (2.4), and chooses `J` sufficiently large for summing the inner error. The cutoff and sieve parameters from A.2 precede `q₀`. The logarithmic limit in `SummationSpec` turns the two strict exponent inequalities of A.2 into decay.

The target `zeroHeightMoment` fixes `A : ℝ` and takes `4 < A` before returning `ZeroMomentConclusion A`. It uses the zero-height weight in `HeightAFESpec`, the absolute off-diagonal bound in `OuterCountSpec`, the finite contour and Taylor data in `FiniteDiagonalSpec`, and the pointwise dyadic sums in `SummationSpec`. Its threshold includes `1 ≤ X`.

The target `positiveDisplacementMoment` uses the elementary divisor bound and congruence count in `OuterCountSpec`, the two-branch AFE and residue data in `DisplacedDiagonalSpec`, and the displaced dyadic sums in `SummationSpec`. A zero height or length cap can be enlarged to a positive cap when invoking the analytic fields. For the length range, instantiate `X` by `rp (q : ℝ) (1 + δ)` and `K` by `1 + δ`, with \(0\le\delta<2\eta/(1-2\eta)\), and choose `eps` below the minimum of the three positive savings in Section 7.2. The comparison to an infinite reciprocal belongs to a separate result with an additional analytic premise.

The implementation can place the theorem signatures over the listed analytic interfaces in a certificate namespace and then discharge those interfaces to recover the public targets. Every constant and threshold can depend only on parameters fixed before it in the displayed conclusion and on the constants of the identified interfaces.

## References

- H. M. Bui, K. Pratt, N. Robles and A. Zaharescu, *Breaking the \(1/2\)-barrier for the twisted second moment of Dirichlet \(L\)-functions*. [Theorem 1.1](https://arxiv.org/html/1808.10803v1#S1).
- O. Khalil and M. Luethi, *Random walks, spectral gaps, and Khintchine's theorem on fractals*, Invent. Math. **232** (2023), Proposition 7.1. [Published paper](https://doi.org/10.1007/s00222-022-01171-4) · [Proposition 7.1 in the authors' preprint](https://arxiv.org/pdf/2101.05797v4#page=35).
- H. H. Kim and P. Sarnak, *Refined estimates towards the Ramanujan and Selberg conjectures*, Appendix 2, Proposition 2, in H. H. Kim, *Functoriality for the exterior square of \(\mathrm{GL}_4\) and the symmetric fourth of \(\mathrm{GL}_2\)*, J. Amer. Math. Soc. **16** (2003), 139–183. [Journal article](https://doi.org/10.1090/S0894-0347-02-00410-1).
- E. S. Lee and N. Leong, *New explicit bounds for Mertens function and the reciprocal of the Riemann zeta function*. [arXiv:2208.06141v5, Theorem 1.1, equation (10)](https://arxiv.org/html/2208.06141v5#Thmtheorem1).
- P. Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*, J. Reine Angew. Math. **313** (1980), 161–170. [Journal article](https://www.degruyterbrill.com/document/doi/10.1515/crll.1980.313.161/html).
- C. L. Siegel, *A mean value theorem in geometry of numbers*, Ann. of Math. (2) **46** (1945), 340–347. [Journal archive](https://www.jstor.org/stable/1969027).
- Paper 10, *Hyperbolic Truncation and Parity-Resolved Ratios of Dirichlet \(L\)-Functions at Prime Conductors under GRH*. [Repository draft](PAPER10_DIRICHLET_RATIOS_HYPERBOLIC_DRAFT.md).
- Paper 11, *Twisted Second Moments of Dirichlet \(L\)-Functions Modulo a Prime with a Single-Piece Möbius Mollifier Beyond \(51/101\)*. [Repository draft](PAPER11_MOEBIUS_TWISTED_MOMENT_DRAFT.md).
- Paper 17, *Fixed-twist Möbius cancellation and bilinear estimates for a balanced exponential kernel*. [Repository draft](PAPER17_HOROCYCLE_MOEBIUS_BALANCED_DRAFT.md).
