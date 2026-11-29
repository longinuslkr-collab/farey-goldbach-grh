# One-Sided Prime Marking for Binary Goldbach: Sharp Averaged Variance, Rough-Slope Benchmarks, One-Sided Vaughan Reductions, and Countermodel Boundaries

## Abstract

We prove an unconditional sharp second-moment theorem for almost all even integers in a common interior box and an unconditional fixed-integer variance theorem for correctly normalized rough slopes. A one-sided Vaughan decomposition isolates the fixed-integer main term with coefficient one under a stated progression-distribution hypothesis. Ordinary Elliott–Halberstam controls a specified balanced block. Bettin–Chandee gives a power saving for the nonzero frequencies of a smooth replacement model. Row-sign perturbations are invisible to fixed-exponent Elliott–Halberstam tests at each target \(N\) when \(2P<y\), and they are detectable at fixed-power slope scales under Elliott–Halberstam. Other subpower scales with \(2P\ge y\) require a separate argument. A separate rough-semiprime identity identifies the level obstruction in a proposed linear-sieve lower bound.

## 1. Notation and analytic inputs

All slope pairs are ordered. For an even integer \(N\) write \(L=\log N\), \(y=\exp(L^{2/3})\), and \(p\sim P\) for a prime \(P<p\le 2P\). Write \(k\sim P\) with \(k\) an integer for \(P<k\le 2P\), and \(\pi_P=\#\{p\sim P\}\). The row interval is \(M<m\le 2M\) and the interior box satisfies \(cN\le PM\le(1-c)N/4\), with \(c>0\) fixed. Thus \(cN\le N-pm\le N\), and \(M\asymp N/P\). On a common box the inequalities hold for every \(N\) under consideration. We use \(P^-(1)=+\infty\), and \(\Lambda_1(n)=\mathbf1_{n\text{ prime}}\log n\). Unqualified power and exponential subpower regimes below are \(P=N^\theta\) with fixed \(0<\theta<1\), or \(P=\exp(L^\beta)\) with fixed \(0<\beta<1\), respectively. The arguments explicitly called out for \(P=N^{o(1)}\) also use \(\pi_P\gg_A L^A\) for all fixed \(A\) whenever they invoke the first moment or discard exceptional slopes. The probabilistic discrepancy estimate itself needs neither growth condition.

$$
\begin{gathered}
R_y(m)=\mathbf1_{P^-(m)>y,\ (m,N)=1},\qquad
V(w)=\prod_{\ell\le w}(1-\ell^{-1}),\qquad
V_0=\prod_{\ell\le y\ \mathrm{or}\ \ell\mid N}(1-\ell^{-1}),\\
\sigma_N=2C_2\prod_{\ell\mid N,\ \ell>2}\frac{\ell-1}{\ell-2},
\qquad C_2=\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right),\\
n_p=N-pm,\quad A_m=\sum_{p\sim P}\Lambda(n_p),\quad
\nu=\pi_P\sigma_N,\quad T=MV_0\nu^2,\quad
W_N=\sum_m R_y(m),\quad F_N=\sum_m R_y(m)A_m,\\
\mathcal S=\sum_{p\ne q}\sum_m R_y(m)\Lambda(n_p)\Lambda(n_q).
\end{gathered}
$$

All products indexed by \(\ell\) are over primes. Uniformly for \(B_0\ge 2\),
\(\sum_{\ell\mid N,\,\ell>B_0}1/\ell\le L/(B_0\log B_0)\). Consequently \(V_0=(1+o(1))V(y)\asymp L^{-2/3}\), \(\sigma_N\gg1\), and \(\sigma_N\ll L^{O(1)}\), by Mertens' product theorem. In our slope regimes \(\pi_P\sim P/\log P\), \(M=N^{\Omega(1)}\), and \(\nu/L\to\infty\) uniformly. The exact row identity is

$$
\mathcal S=W_N\nu^2+2\nu(F_N-W_N\nu)
+\sum_mR_y(m)(A_m-\nu)^2-D_N,\qquad
D_N=\sum_mR_y(m)\sum_p\Lambda(n_p)^2\le LF_N.
\tag{1}
$$

Indeed the ordered off-diagonal row sum is \(A_m^2-\sum_p\Lambda(n_p)^2\), and expanding the centered square gives (1).

**AP input.** For a size parameter \(Y\), define
\(E_Y(k)=\max_{(a,k)=1}\max_{0\le x\le C Y}|\psi(x;k,a)-x/\varphi(k)|\), where \(C\) is any fixed constant needed for the endpoints. An exponent \(\lambda_{\rm AP}\) means that for each fixed \(b<\lambda_{\rm AP}\) and \(A>0\),
\(\sum_{k\le Y^b}E_Y(k)\ll_{A,b,C}Y(\log Y)^{-A}\).
An interval in one reduced class therefore has error at most \(2E_Y(k)\). Bombieri–Vinogradov gives \(\lambda_{\rm AP}=1/2\) unconditionally. The usual GRH pointwise estimate also gives this exponent by summation. Ordinary Elliott–Halberstam (EH) gives this input for every fixed exponent below one. To see maximality from the endpoint version of EH, use a grid of mesh \(O(Y(\log Y)^{-D})\) on \([0,CY]\), with positive grid points \(\gg Y(\log Y)^{-D}\). Apply endpoint EH at these points with an exponent strictly larger than \(b\), then use monotonicity between them and bound the resulting interpolation error by \(O(Y(\log Y)^{-D}\sum_{k\le Y^b}1/\varphi(k))\). The same one-sided argument covers the first grid interval. Taking \(D\) and the endpoint savings sufficiently large gives the asserted estimates. [Vaughan, *The Bombieri–Vinogradov Theorem*](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

We also use the weighted consequence
$$
\sum_{k\le Y^b}\tau(k)^C E_Y(k)\ll_{A,b,C}Y(\log Y)^{-A}.
\tag{2}
$$
Here \(E_Y(k)\ll Y\log Y/\varphi(k)\) follows by counting terms in a progression. Cauchy–Schwarz then gives (2) from the unweighted assertion and \(\sum_{k\le Y}\tau(k)^{2C}/\varphi(k)\ll_C(\log Y)^{O_C(1)}\). For the latter, use \(k/\varphi(k)\le 2^{\omega(k)}\le\tau(k)\) and dominate the resulting integer power of \(\tau(k)\) by a fixed higher divisor function. Changing the notation \(C\) for the endpoint bound or divisor exponent only changes constants.

**Sieve inputs.** We use the fundamental lemma in dimension at most one in its two-weight form. For a nonnegative sequence with divisor densities \(g(r)\) multiplicative on squarefree \(r\), sifting primes up to \(w\) with level \(D\) produces a main product \(\prod_{\ell\le w}(1-g(\ell))\) with relative error \(O(\exp(-c_1\log D/\log w))\) for \(\log D/\log w\) sufficiently large, and absolute error at most \(\sum_{r\le D}|r_r|\), the sum of the absolute divisor remainders. The weights have absolute value at most one and squarefree support. We use it when \(0\le g(\ell)<1\) and \(g(\ell)\le 1/(\ell-1)\) for \(\ell>2\), with the possible nonzero factor at \(2\) equal to \(1/2\). Omitting primes preserves the dimension bound \(\prod_{w_1\le\ell\le w_2}(1-g(\ell))^{-1}\le(\log w_2/\log w_1)(1+O(1/\log w_1))\) in these applications by Mertens and the absolutely convergent comparison with \(1-1/\ell\). Below we also use Selberg's dimension-two upper sieve and, at bounded \(s=\log D/\log w\), the linear sieve with \(F(s)=2e^\gamma/s\) for \(1\le s\le3\) and \(f(s)=0\) for \(0<s\le2\). Here \(\gamma\) is Euler's constant. Fixed low-prime factors are permitted in the dimension constants. An exact zero factor is dealt with directly. [Iwaniec, *Rosser's sieve*](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=)

We use the strong prime number theorem in the forms
\(\sum_{n\le x}\Lambda_1(n)=x+O(xe^{-c_2\sqrt{\log x}})\),
\(\sum_{n\le x}\mu(n)\ll xe^{-c_2\sqrt{\log x}}\), with a possibly smaller \(c_2>0\), and equidistribution of primes in fixed reduced classes. Standard divisor bounds \(\tau(n)^C=n^{o(1)}\) for fixed \(C\) will only be used where a power saving is available.

**One-leg estimate.** Suppose \(P N^\rho\) lies below \(N^{\lambda_{\rm AP}}\) by a fixed power, where \(\rho>0\) is fixed. Under that AP input,
$$
W_N=(1+o(1))MV_0,\qquad F_N=(1+o(1))MV_0\nu .
\tag{3}
$$
For \(W_N\), choose a fixed small positive power of \(N\) below \(M\) as the fundamental-lemma level for the integers \(m\), with density \(1/\ell\) and remainder \(O(1)\) per divisor. There are at most \(2M\sum_{\ell\mid N,\,\ell>y}1/\ell=o(MV(y))\) excluded rows from the remaining primes dividing \(N\). For \(F_N\), first replace \(\Lambda\) by \(\Lambda_1\). There are \(O(N^{1/2}\log N)\) nonprime prime powers \(\le N\). For each power \(n\) in the box the slope divides \(N-n>0\) and determines \(m\), so the lost weight is \(O(N^{1/2+o(1)})\). This is \(o(MV_0\nu)\). On prime support \(n_p\gg N\), while \(m=o(N)\) and \(p=o(N)\); hence \((m,N)=1\) is automatic and \(p\mid N\) gives no prime. For \(p\nmid N\), a sieve divisor \(e\mid m\) corresponds to \(n_p\equiv N\bmod pe\) on an interval of length \(pM\). Primes \(\ell\mid N\) can be omitted from the sieve since they exclude no supported rows. Relative to \(p/\varphi(p)\), the divisor density at \(\ell\le y,\ \ell\nmid N\) is \(1/\ell\) for \(\ell=p\) and \(1/(\ell-1)\) otherwise. The moduli \(pe\) have multiplicity at most \(\tau(pe)\). Applying the fundamental lemma with \(e\le N^\rho\) and (2) yields total progression error \(\ll_A NL^{-A}\). In transferring the progression evaluation from \(\Lambda\) to \(\Lambda_1\), each power \(n=N-pm\) occurs at most \(\tau(N-n)\tau(m)=N^{o(1)}\) times across \(p,e\), so the extra aggregate error has the same savings. For the main product, at \(\ell\mid N\) division by \(V_0\) gives \(\ell/(\ell-1)\), and at ordinary \(\ell\le y,\ \ell\nmid N\) it gives \(1-(\ell-1)^{-2}\). At \(p\) the ratio to the standard factor is \(1+O(1/P)\), whether or not it is among the sieving primes. The unramified omitted tail is \(1+O(1/y)\). These facts give (3) uniformly after omitting the \(O(L/\log P)\) slopes dividing \(N\). The sieve relative error is \(O_A(L^{-A})\) for every fixed \(A\), since \(\log(N^\rho)/\log y=\rho L^{1/3}\).

## 2. Theorem 1. Unconditional common-box theorem for almost every even integer

Fix \(A_0>0\) and either \(P=\exp((\log X)^\beta)\), \(0<\beta<1\), or \(P=X^\theta\), \(0<\theta<1/2\). Let \(X/(\log X)^{A_0}\le H\le X\), and use a common interior box \((M,2M]\). For all but \(o(H)\) even integers in \(X<N\le X+H\),
$$
\mathcal S_N=(1+o(1))T_N .
\tag{4}
$$
The error and the exceptional-count estimate are uniform in allowable \(H\) and the common box.

**Step 1. A lower bound for every even \(N\).** Choose \(\rho>0\) and a fixed margin to \(1/2\) so that \(PX^\rho\) is below \(X^{1/2}\) by that margin. Apply (3) with Bombieri–Vinogradov. Cauchy–Schwarz on the rows gives \(\sum R_y A_m^2\ge F_N^2/W_N\). As \(D_N\le LF_N\) and \(L/\nu=o(1)\), this proves \(\mathcal S_N\ge(1-o(1))T_N\) uniformly.

**Step 2. Shift interchange and the prime-weighted length.** Freeze the row threshold at either \(w=y(X)\) or \(w=y(X+H)\). Positivity sandwiches the original sum between the two fixed-threshold sums with the corresponding coprimality condition. In the interval total replace both von Mangoldt factors by their prime parts. For fixed \(p,q,m\) a nonprime prime power in either position determines \(N\), so the total cost is \(O(M\pi_P^2X^{1/2}(\log X)^3)=o(HMV(y(X))\pi_P^2)\). For \(p>q\) let \(d=p-q\), \(n=N-pm\), and
$$
I_p(n)=(M,2M]\cap((X-n)/p,(X+H-n)/p],\qquad
N=n+pm,\quad n_q=n+dm .
\tag{5}
$$
All occupied intervals have \(n,n+dm\asymp X\). On prime support \(n\gg X\) the coprimality condition is automatic, and rough \(m\) is odd. Since \(p,n\) are odd, \(N\) is automatically even. Thus for each \(p>q\) the prime-part sum is \(\sum_n\Lambda_1(n)\sum_{m\in I_p(n)}\mathbf1_{P^-(m)>w}\Lambda_1(n+dm)\), with no further parity restriction. The other orientation gives the same contribution.

For a squarefree sieve divisor \(e\mid m\) the progression has modulus \(de\), residue \(n\) and length \(d|I_p(n)|\). It is reduced since \(n\) is prime and \(de\le PX^\rho=o(X)\). Relative to \(d/\varphi(d)\), the local density is \(1/\ell\) for \(\ell\mid d\), and \(1/(\ell-1)\) otherwise. At a fixed modulus \(k\), there are at most \(\tau(k)\) choices of \(d\mid k\) and then \(e=k/d\), and at most \(\pi_P\) choices of the pair with that difference. By (2) and \(\sum_{n\asymp X}\Lambda_1(n)\ll X\), the total BV error is \(O_A(X^2\pi_P(\log X)^{-A})\). The ratio of this error to the main scale satisfies
$$
\frac{|\text{total BV error}|}{HMV(w)\pi_P^2}
\ll_A \frac{X}{H}\frac{P}{\pi_P}V(w)^{-1}(\log X)^{-A}=o(1)
$$
for sufficiently large fixed \(A\), using \(M\asymp X/P\), \(H\ge X/(\log X)^{A_0}\), and Mertens' product theorem. Here BV also holds for \(\Lambda_1\) in this modulus range. The aggregate difference of the unweighted maxima is at most \(PX^\rho O(X^{1/2}(\log X)^2)\), with a fixed power saving that also absorbs the divisor weights in (2). The fundamental-lemma error, with \(\log(X^\rho)/\log w\gg(\log X)^{1/3}\), is uniformly relative to the main product.

The length function on the real line is \(|I_p(t)|=\int_M^{2M}\mathbf1_{X-pu<t\le X+H-pu}\,du\). Its integral is \(HM\), its total variation is at most \(2M\), and its support is in \([cX/2,2X]\) for large \(X\). Indeed, if the box condition is imposed only on the counted even integers, the first such even integer is \(N_*=X+O(1)\) and \(X-2pM\ge X-(1-c)N_*=cX-O(1)\). Stieltjes partial summation and the strong PNT show
$$
\sum_n\Lambda_1(n)|I_p(n)|=HM+O(MXe^{-c_3\sqrt{\log X}})=(1+o(1))HM .
\tag{6}
$$
The fundamental-lemma constant for the inner progression is, uniformly in even \(d>0\),
$$
\frac d{\varphi(d)}\prod_{\ell\le w}(1-g_d(\ell))
=V(w)\mathfrak S(d)(1+O(1/w)),\qquad
\mathfrak S(d)=2C_2\prod_{\ell\mid d,\ \ell>2}\frac{\ell-1}{\ell-2}.
\tag{7}
$$
For \(\ell\mid d\) the ratio to \(V(w)\) is \(\ell/(\ell-1)\) regardless of the cutoff. For other primes \(\ell\le w\) it is \(1-(\ell-1)^{-2}\), and the omitted tail of these factors is \(1+O(1/w)\). Since \(H\ge X/(\log X)^{A_0}\) and \(\pi_P\gg_A(\log X)^A\), the aggregate AP and prime-power errors are smaller than \(HMV(w)\pi_P^2\) by \(o(1)\).

**Step 3. The odd factors, the factor at two, and tails.** For a fixed odd \(\ell\) let \(s=\ell-1\). For ordered slope pairs, PNT in fixed APs makes the probability of equal classes \(1/s+o(1)\); for even \(N\) the probability that \(\ell\mid N\) is \(1/(s+1)+o(1)\). In both cases any fixed finite set of local events is asymptotically independent by the Chinese remainder theorem. The two expected local factors are exactly equal:
$$
\frac1s(1+1/s)+(1-1/s)(1-1/s^2)
=1+s^{-3}
=\frac{(1+1/s)^2}{s+1}+\frac{s}{s+1}(1-1/s^2)^2 .
\tag{8}
$$
To pass to the full slope product, expand the correction to the baseline \(2C_2\) as a sum over odd squarefree \(t\mid p-q\), with coefficient \(\prod_{\ell\mid t}(\ell-2)^{-1}\le3^{\omega(t)}/t\). For \(t\le\sqrt P\), Brun–Titchmarsh bounds the number of \(q\sim P\), \(q\equiv p\bmod t\), by \(O(\pi_P/\varphi(t))\) if \(p\) is coprime to \(t\), as it is in this range. The average tail with some prime \(>W\) is therefore bounded by a convergent sum with such a prime in \(\sum_t\mu^2(t)3^{\omega(t)}/(t\varphi(t))\), which tends to zero as \(W\to\infty\). For \(t>\sqrt P\) the entire sum on each nonzero difference is \(O(P^{-1/2+o(1)})\) by the divisor bound. For the \(N\)-average expand \(\sigma_N^2/(4C_2^2)\) analogously with \(a(\ell)=((\ell-1)/(\ell-2))^2-1\ll1/\ell\). The number of even multiples of odd \(t\) in the interval is \(H/(2t)+O(1)\). The total floor error in the expansion is \(O((\log X)^{O(1)})\), because \(\sum_{t\le 2X}\mu^2(t)C^{\omega(t)}/t\ll(\log X)^{O(1)}\) for fixed \(C\). The density tail converges absolutely and tends to zero as \(W\to\infty\). These arguments justify (8) after taking \(X\to\infty\) and then \(W\to\infty\).

With \(C_*=\prod_{\ell>2}(1+(\ell-1)^{-3})\), the slope average is \(2C_*+o(1)\). The even-integer average of \(\sigma_N^2\) is \(4C_*+o(1)\), on \(H/2+O(1)\) integers. Thus the factor \(2\) of the difference and the factor \(4\) of the square give the same total. Since \(y(X+H)\) and \(y(X)\) have logarithms with ratio \(1+O(1/\log X)\), Mertens gives \(V(y(X+H))/V(y(X))=1+o(1)\). Uniformly \(V_0=(1+o(1))V(y(X))\) throughout the interval. Summing (6)–(7), using the two orientations, and applying the frozen-threshold sandwich gives
$$
\sum_{\substack{X<N\le X+H\\2\mid N}}\mathcal S_N
=(2C_*+o(1))HMV(y(X))\pi_P^2
=(1+o(1))\sum_{\substack{X<N\le X+H\\2\mid N}}T_N.
\tag{9}
$$

**Step 4. The exceptional set.** Choose \(\varepsilon_X\to0\) so that Step 1 gives \(\mathcal S_N\ge(1-\varepsilon_X)T_N\) for every even \(N\), and the difference of the totals in (9) has absolute value \(\le\varepsilon_X HMV(y(X))\pi_P^2\), enlarging \(\varepsilon_X\) if necessary. The nonnegative excess over \((1-\varepsilon_X)T_N\) has total \(O(\varepsilon_X HMV(y(X))\pi_P^2)\), while \(T_N\gg MV(y(X))\pi_P^2\) uniformly. Markov at excess \(\sqrt{\varepsilon_X}T_N\) leaves \(O(\sqrt{\varepsilon_X}H)=o(H)\) exceptions and proves (4).

## 3. Theorem 2. Unconditional rough-slope variance and the primorial transition

Fix \(1/2<\theta<1\), \(P=N^\theta\), and \(z_0=L^B\) for fixed \(B>0\). Set
$$
\kappa=\frac{\pi_P}{PV(z_0)},\qquad
\rho_{z_0}(k)=\kappa\mathbf1_{P^-(k)>z_0},\qquad
B_m=\sum_{k\sim P}\rho_{z_0}(k)\Lambda(N-km).
\tag{10}
$$
If \(B\ge1\), then \(\sum_mR_y(m)B_m=(1+o(1))MV_0\nu\) and \(\sum_mR_y(m)|B_m-\nu|^2=o(T)\). For \(0<B<1\), along the primorial family \(N=\prod_{\ell\le Z}\ell\) one has \(T^{-1}\sum_m R_y(m)|B_m-\nu|^2\to(1-B)^2>0\).

Choose \(0<\delta<\theta-1/2\), \(D=N^\delta\). Replacing \(\Lambda\) by its prime part in the whole \(L^1\) sum costs \(O(\kappa N^{1/2+o(1)})\) since each power \(n\) determines \(km=N-n>0\), with at most \(\tau(N-n)\) pairs. Also on prime support \(n\asymp N\) any \(\ell\le z_0\) dividing \(N\) automatically does not divide \(k\), since otherwise it divides \(n\). For \(R_y(m)=1\), the remaining squarefree sieve divisors \(d\le D\) only use \(\ell\le z_0,\ \ell\nmid N\); also \((m,d)=1\) for large \(N\). The congruence is \(n\equiv N\bmod md\), reduced, with interval length \(mP\). Thus its main term is \(mP/\varphi(md)\), giving \(g(\ell)=1/(\ell-1)\) on the used primes. Moduli \(md\ll N^{1-\theta+\delta}\) have multiplicity at most \(\tau(md)\). The aggregate progression error for the prime part follows from (2), or by lifting \(\Lambda\) to \(\Lambda_1\) in each residue and counting each omitted power at most \(\tau(N-n)\tau(k)=N^{o(1)}\) times.

Write \(B_m^{(1)}\) for the prime-part version of \(B_m\) and \(S_{m,d}=\sum_{k\sim P,\ d\mid k}\Lambda_1(N-km)=mP/\varphi(md)+E_{m,d}\). Let \(\lambda_d^-\) and \(\lambda_d^+\) be the lower and upper fundamental-lemma weights on the stated squarefree divisors. On each rough row the nonnegative prime weight gives
$$
\kappa\sum_{d\le D}\lambda_d^- S_{m,d}
\ \le\ B_m^{(1)}\ \le\
\kappa\sum_{d\le D}\lambda_d^+ S_{m,d}.
$$
Both signed sums have the same product main term \(b_m\) below. Each differs from it by \(O_A(b_m L^{-A})+O(\kappa\sum_{d\le D}|E_{m,d}|)\), since \(|\lambda_d^\pm|\le1\) and \(\log D/\log z_0=\delta L/(B\log L)\) makes the fundamental-lemma relative error \(O_A(L^{-A})\) for every fixed \(A\). The summed pre-sieve main terms divided by \(\kappa\) are \(\ll NL^{O(1)}\). Summing the rowwise errors and restoring the prime powers gives
$$
b_m=\kappa P\frac{m}{\varphi(m)}
 \prod_{\substack{\ell\le z_0\\\ell\nmid N}}\left(1-\frac1{\ell-1}\right),
\qquad
\sum_mR_y(m)|B_m-b_m|\ll_A \kappa NL^{-A}.
\tag{11}
$$
The elementary row bound \(B_m+b_m\ll\kappa PL\) gives \(\sum_mR_y(m)|B_m-b_m|^2\ll_A\kappa^2 NP L^{1-A}\). The exact normalization and its logarithmic bound are
$$
\frac{\kappa^2 NP}{T}
=\frac{N}{PM}V(z_0)^{-2}V_0^{-1}\sigma_N^{-2}
\ll L^{2/3}(\log L)^2.
$$
Here \(V(z_0)^{-1}\ll_B\log L\) by Mertens, \(V_0^{-1}\ll L^{2/3}\), \(N/(PM)\ll_c1\), and \(\sigma_N\gg1\). Choosing \(A\) large makes the square bound \(o(T)\).

Let \(\sigma_{N,\le z_0}\) be the product of the standard factors of \(\sigma_N\) at \(\ell\le z_0\), including \(2\). Direct division by \(V(z_0)\) in (11) gives \(b_m/\nu=(m/\varphi(m))\sigma_{N,\le z_0}/\sigma_N\). On rough rows \(m/\varphi(m)=1+O(L/(y\log y))\). The unramified tail of the singular series is \(1+O(1/z_0)\), and for \(B\ge1\) the ramified tail is \(1+O(L/(z_0\log z_0))=1+o(1)\). Thus \(b_m/\nu=1+o(1)\) uniformly. Combine (11), the square bound, \(W_N=(1+o(1))MV_0\), and Cauchy–Schwarz to obtain the claimed first moment and variance.

For the primorial, the strong PNT gives \(L=\sum_{\ell\le Z}\log\ell\sim Z\), so \(z_0<Z\) for all sufficiently large \(Z\). The tail ratio is
$$
\frac{\sigma_{N,\le z_0}}{\sigma_N}=
\prod_{z_0<\ell\le Z}(1-\ell^{-1})
\prod_{\ell>Z}\left(1-\frac1{(\ell-1)^2}\right)^{-1}
=(1+o(1))\frac{\log z_0}{\log Z}\longrightarrow B.
\tag{12}
$$
The square bound about \(b_m\) still holds for this \(B\). The deterministic squared displacement from \(\nu\) is \(((1-B)^2+o(1))W_N\nu^2\) by the uniform rough-row estimate, and its cross term with \(B_m-b_m\) is \(o(T)\) by Cauchy–Schwarz. This proves the stated limit.

## 4. Theorem 3. One-sided Vaughan main term and two balanced-block results

Fix \(N\) and an interior box, with slopes in the power or exponential subpower regime of Section 1. Put \(U=N^u\), \(V=N^v\), where \(u,v>0\) are fixed and the symbol \(V\) without an argument is the Vaughan cutoff. Write \(\theta=\log P/L\) in the AP budget. Assume that for some fixed \(\rho>0\),
$$
u+v+\theta+\rho<\lambda_{\rm AP}\quad\text{with a fixed positive margin}.
\tag{13}
$$
With \(n_1=n_p\), \(n_2=n_q\) and \(\beta_b=\sum_{d\mid b,\ d>V}\Lambda(d)\), define
$$
B_{\rm II}=\sum_{p\ne q}\sum_{\substack{a>U,\,b>V\\ab\equiv N\pmod q\\M<(N-ab)/q\le2M}}
\mu(a)\beta_b R_y((N-ab)/q)\,
\Lambda((pab+(q-p)N)/q).
\tag{14}
$$
Then \(\mathcal S=T+B_{\rm II}+o(T)\). The statement uses only the AP input in Section 1 at (13). Under ordinary EH and \(P=\exp(\sqrt L)\), its Type II block with \(a\asymp b\asymp\sqrt N\) in fixed dyadic intervals satisfies \(B_{\rm II}^{\rm bal}=O(M\pi_P^2 L^{-3})\) whenever \(v<1/2\).

### Exact decomposition and exceptional slopes

With \(*\) denoting Dirichlet convolution and subscripts indicating truncation, the exact identity is
$$
\Lambda=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le V}*1
+\Lambda_{\le V}+\mu_{>U}*(1*\Lambda_{>V}).
\tag{15}
$$
Indeed \(\log=1*\Lambda\) and \(\mu*1\) is the convolution identity. The term \(\Lambda_{\le V}(n_2)\) vanishes since \(n_2\ge cN\). In the last term write \(n_2=ab\). The relation \(m=(N-ab)/q\) gives exactly (14), since \(\beta_b=0\) for \(b\le V\). The first two terms will be called Type I.

Write \(e_\ell=\mathbf1_{\ell\le y\ \mathrm{or}\ \ell\mid N}\). Suppose initially \(p,q\nmid N\). For \(\ell\) prime define \(g(\ell)\) as the fraction of allowed residues \(m\bmod\ell\) for which \(\ell\mid n_2\), after the class \(m=0\) is omitted if \(e_\ell=1\) and \(\ell\nmid n_1\) is imposed. The complete table for such pairs is
$$
g(\ell)=
\begin{cases}
0 & \ell\mid N,\ \ell=q,\ \text{or }\ell\mid p-q,\\
1/(p-e_p) & \ell=p,\\
1/(\ell-1-e_\ell) & \text{otherwise}.
\end{cases}
\qquad g(\ell^j)=\ell^{1-j}g(\ell)\quad(j\ge1).
\tag{16}
$$
The first conditions are a union. At \(\ell\mid N\) both roots are zero and excluded. At \(q\) the second form is a unit, and at \(\ell\mid p-q\) distinct from \(p,q\) its root is excluded by the first form. At \(p\) the first form is a unit, leaving \(p-e_p\) choices. In the ordinary case the first form removes one class and the row sieve removes \(e_\ell\) additional classes; the second root is available. An available root has one lift as a congruence modulo \(\ell^j\), giving the power law. Multiplicativity defines \(g(t)\) for all \(t\). In particular, if \(3\nmid Npq\) and \(p\not\equiv q\pmod 3\), the distinct roots and zero exhaust the three residues, \(g(3)=1\), and the prime-pair density vanishes. The Type I calculation for these pairs is still made with \(g(3)=1\); no division by \(1-g(3)\) is used.

If \(p\mid N\), the first von Mangoldt factor has only powers of \(p\) on support. There are \(O(L)\) per such \(p\) and each determines the row. If \(q\mid N\) and \(p\nmid N\), at \(q\) every remaining row gives \(q\mid n_2\), so the true conditional value is \(g(q)=1\). When \(q^2\mid N\) the forced coprimality \(q\nmid m\) makes \(v_q(n_2)=1\); when \(v_q(N)=1\), the conditional density of \(q^j\mid n_2\) for \(j\ge2\) is \(1/((q-1)q^{j-2})\) at \(q\), by counting lifts of a nonzero class of \(m\). These exceptional pairs can be removed from the Type I and balanced-block estimates at total cost \(O_A(M\pi_P^2 L^{-A})\). In fact any of the absolute arithmetic weights of (15), or of an individual block after summing its divisor variables, is bounded by \(L^{O(1)}\tau(n_2)^{O(1)}\). For \(p\mid N\) this and the power count cost at most \(N^{o(1)}\pi_P\) in total. For \(q\mid N\), use \(n_2=q(N/q-m)\), \(\tau(n_2)\le2\tau(N/q-m)\), and sum a fixed divisor moment over \(1\le N/q-m\ll M\). This costs \(O(M\pi_P L^{O(1)}(L/\log P))\) over these slopes. The count of primes \(p\sim P\) dividing \(N\) is at most \(L/\log P\), and \(\pi_P\gg_A L^A\). The terms removed here are the signed pieces being estimated, so (14) in the resulting identity retains all pairs.

### Progression evaluation with a prescribed divisor

Let \(C_p\) be the one-leg local coefficient before averaging over \(p\):
$$
C_p=\frac p{\varphi(p)}
\prod_{\substack{\ell\le y\\\ell\nmid N}} (1-h_p(\ell)),\qquad
 h_p(p)=1/p,\qquad h_p(\ell)=1/(\ell-1)\quad(\ell\ne p).
\tag{17}
$$
For \(p,q\nmid N\), \(t\mid n_2\) fixes one row class modulo \(t\) unless \(q\mid t\), in which case it is impossible. For primes \(\ell\mid t\), a forced zero at a roughness or coprimality prime, or a forced root of \(n_1\), contributes no prime support. Otherwise apply the fundamental lemma to \(r\mid m\), \(r\le N^\rho\), omitting primes already known harmless. In the forced class a prime \(\ell\mid t\) has no further row divisor to sift; at the remaining sieving primes the density is as in (17). Thus CRT and the ratio of permitted residues give the main coefficient \(C_p g(t)\). More explicitly, the divisibility conditions \(t\mid n_2\), \(r\mid m\) are either incompatible or specify a single row class modulo \(\operatorname{lcm}(t,r)\); the corresponding class of \(n_1\) has modulus \(p\operatorname{lcm}(t,r)\). If its residue is reduced, its progression length is \(p|I|\) for any row subinterval \(I\). A nonreduced residue contains no supported prime, because \(n_1\ge cN\) and the moduli used below are below \(N\) by a fixed power. This proves the specified main product, also at \(g(3)=1\). In the noncompatible cases the main is zero.

For use with signed Type I coefficients, the conclusion is an absolute aggregate remainder estimate. For any such collection of intervals \(I\), divisor records \(t\) of multiplicity \(\ll\tau(t)^C\) per pair, and weights \(w(m)\) on \(I\) with sup norm plus total variation \(O(L^C)\), the main for each record is \(C_pg(t)\int_I w(x)\,dx\). The sum of absolute progression errors is \(O_A(N\pi_P L^{-A})\), provided \(2P N^\rho\max t\le N^b\) for fixed \(b<\lambda_{\rm AP}\). In fact \(p,t,r\) all divide the modulus, and the free slope \(q\) gives at most \(\pi_P\), so the multiplicity is \(\ll\pi_P\tau(k)^{O(1)}\) at modulus \(k\). Partial summation treats \(w\). In passing to \(\Lambda_1\), each nonprime power \(n_1\) permits \(p\mid N-n_1\), then a unique \(m\), at most \(\pi_P\) choices of \(q\), and at most \(N^{o(1)}\) total divisor records from \(t\mid n_2\), \(r\mid m\). The cost is \(N^{1/2+o(1)}\pi_P\). It also covers using \(\Lambda\) in the final weighted sum. The sum of absolute fundamental-lemma errors is \(O_A(M\pi_P^2 L^{-A})\), because each term has error \(O_A(M C_p g(t)L^{-A})\) after taking sufficiently many logarithmic savings. To sum over \(t\), use \(g(t)\le3^{\omega(t)}/t\), \(C_p\ll L^{O(1)}\) and \(\sum_{t\le N}\tau(t)^C3^{\omega(t)}/t\ll L^{O(1)}\). For an arbitrary weight of bounded variation apply the two sieve bounds first to unweighted subintervals and then use partial summation. Since \(M\pi_P^2\asymp N\pi_P/\log P\), both errors can be written as \(O_A(M\pi_P^2 L^{-A})\). Under (13) this applies to \(t=a\) and \(t=ad\le UV\), including weights \(\log(n_2/a)\) and \(\Lambda(d)\).

### The uniform Möbius calculation

For \(\Re s>0\), factor the absolutely convergent series as
$$
\sum_a\frac{\mu(a)g(a)}{a^s}=\frac{J_{p,q}(s)}{\zeta(1+s)},\qquad
J_{p,q}(s)=\prod_\ell\frac{1-g(\ell)\ell^{-s}}{1-\ell^{-1-s}}.
\tag{18}
$$
If \(j(n)\) are the coefficients of \(J_{p,q}\), then \(j(\ell^k)=(1/\ell-g(\ell))\ell^{1-k}\) for \(k\ge1\). Except at primes dividing \(Npq(p-q)\), the discrepancy \(|g(\ell)-1/\ell|\) is \(O(\ell^{-2})\), uniformly even when a prime crosses \(y\). At the exceptional primes it is \(O(1/\ell)\). Consequently
$$
\sum_n|j(n)|\ll L^{O(1)},\qquad
\sum_n|j(n)|n^{1/4}\le \exp(O(L^{1/2})).
\tag{19}
$$
For the first bound sum \(1/\ell\) up to \(L^2\) and use the \(O(L)\) bound on the number of larger exceptional primes. For the second, sum \(\ell^{-3/4}\) over all integers from \(2\) to \(L^2\), and bound the contribution above \(L^2\) by \(O(L(L^2)^{-3/4})\). The remaining convergent Euler products bound the good-prime factors, and the same estimates hold with any one numerator-denominator factor of \(J\) deleted. Absolute convergence extends (18)'s \(J\) to \(\Re s\ge-1/4\), including at a local zero.

The strong Möbius estimate by partial summation gives \(\sum_{n\le X_1}\mu(n)/n=O_A((\log X_1)^{-A})\) and \(\sum_{n\le X_1}\mu(n)\log n/n=-1+O_A((\log X_1)^{-A})\); the limits are the value and negative derivative of \(1/\zeta(1+s)\) at zero. Convolve with \(j\), split \(r\le\sqrt{U_1}\) and \(r>\sqrt{U_1}\), and use (19). For the first range the Möbius estimate is applied at \(U_1/r\), with the additional \(\log r\) in the logarithmic sum bounded by \(L\) for polynomial truncations. In the second range (19) gives \(U_1^{-1/8}\exp(O(L^{1/2}))\), which absorbs all logarithms. Uniformly in \(p,q\) and \(N^{\varepsilon_0}\le U_1\le N\) for any fixed \(\varepsilon_0>0\),
$$
\sum_{a\le U_1}\mu(a)g(a)=O_A(L^{-A}),\qquad
-\sum_{a\le U_1}\mu(a)g(a)\log a=J_{p,q}(0)+O_A(L^{-A}).
\tag{20}
$$
For \(d=\ell^j\), if \(g(d)>0\), replacing \(g(\ell)\) by \(1/\ell\) gives \(g(ad)/g(d)\) on squarefree \(a\), by (16). This deletes the \(\ell\)-factor of \(J\) and proves \(\sum_{a\le U_1}\mu(a)g(ad)=O_A(g(d)L^{-A})\). If \(g(d)=0\), all summands vanish. Finally \(\sum_{d\le V}\Lambda(d)g(d)\ll L\) follows from \(g(\ell^j)\le3/\ell^j\) and \(\sum_{\ell\le V}(\log\ell)/\ell\ll\log V\).

Apply the progression evaluation to (15). The first Type I main is \(C_p\sum_{a\le U}\mu(a)g(a)\int_M^{2M}(\log(N-qx)-\log a)\,dx\). By (20) it equals \(M C_p J_{p,q}(0)\) up to \(O_A(M L^{-A})\). The second Type I main is negligible by the prime-power version of (20). This also gives the vanishing main in the case \(g(3)=1\).

### Fixed-prime truncation and slope averaging

Let \(r_{2,\ell}\) count the union of the row zero class if \(e_\ell=1\) and the roots of \(n_1,n_2\bmod\ell\). For \(p,q\nmid N\), direct multiplication gives
$$
C_pJ_{p,q}(0)=V_0\mathfrak S_{p,q},\qquad
\mathfrak S_{p,q}
=\prod_\ell\frac{1-r_{2,\ell}/\ell}{(1-e_\ell/\ell)(1-1/\ell)^2}.
\tag{21}
$$
In particular, at each slope prime the factor is \(1+O(1/P)\), including the progression normalization at the prime for which the form is automatically a unit. At every \(\ell\mid N\), both form roots coincide with row zero, and the factor equals \((\ell/(\ell-1))^2\), including the factor \(4\) at \(2\). For odd \(\ell\le y,\ \ell\nmid Npq\), one has \(r_{2,\ell}=3-\mathbf1_{\ell\mid p-q}\). At primes \(\ell>y\) with \(\ell\nmid Npq\) the same formula is \(2-\mathbf1_{\ell\mid p-q}\).

Fix \(W>3\). For large \(N\), all primes \(\ell\le W\) lie below \(y,P\). By the fixed-modulus PNT and CRT the event that \(p,q\) have the same nonzero class has probability \(1/(\ell-1)+o(1)\), independently over these primes in the limiting finite product. Removing the diagonal and slopes dividing \(N\) changes this finite expectation by \(o_W(1)\). For unramified odd primes, the exact averaged factor is
$$
\frac{\ell^2(\ell-3+1/(\ell-1))}{(\ell-1)^3}
=\left(\frac{\ell(\ell-2)}{(\ell-1)^2}\right)^2.
\tag{22}
$$
Division by the corresponding factors of \(\sigma_N^2\) therefore gives a finite-product average tending to \(1\). This holds uniformly in \(N\), since for fixed \(W\) its possible divisibility patterns are finite.

At \(\ell>W\) divide the factors by \(\sigma_{N,\ell}^2\). Those at \(\ell\mid N\) cancel exactly. At nonslope primes the noncollision factor is \(1+O(\ell^{-2})\) uniformly, and the collision multiplies it by \(1+O(1/\ell)\); the slope primes have factors \(1+O(1/P)\). For \(W>3\) the large-prime product differs from \(1\) in absolute value by \(O(1/W+1/P)\) times a bounded baseline, plus \(O(1)\) times the sum of \(C^{\omega(t)}/t\) over \(t>1\) squarefree dividing \(p-q\) with all primes \(>W\). By the Brun–Titchmarsh and divisor-tail argument of Theorem 1, the latter sum averages \(O(1/W)+O(P^{-1/2+o(1)})\): for small \(t\) use the absolutely convergent Euler product with factors \(1+C/(\ell(\ell-1))\), and for large \(t\) use the divisor bound for the nonzero difference. The normalized finite product is pointwise \(O((\log W)^C)\) by Mertens, also when it vanishes. Thus its product with the tail error has average tending to zero on taking \(N\to\infty\) followed by \(W\to\infty\). This proves
$$
\sum_{\substack{p\ne q\\p,q\nmid N}}\mathfrak S_{p,q}
=(1+o(1))\pi_P^2\sigma_N^2,\qquad
\mathcal S=T+B_{\rm II}+o(T).
\tag{23}
$$

### EH balanced block

Fix dyadic intervals \(a\asymp\sqrt N,\ b\asymp\sqrt N\) and intersect them with \(a>U,\ b>V\). Under ordinary EH choose \(\rho>0\) and a fixed AP margin with \(\tfrac12+v+\rho<\lambda_{\rm AP}<1\). With \(P=\exp(\sqrt L)\) this leaves a fixed power margin for the moduli. Expand
$$
\beta_b=\log b-\sum_{\substack{d\mid b\\d\le V}}\Lambda(d).
\tag{24}
$$
For each \(a\) the condition on \(b=(N-qm)/a\) restricts the row to one interval \(I_a\subseteq(M,2M]\). The two main contributions from the progression evaluation are
$$
C_p\sum_a\mu(a)g(a)\int_{I_a}\log((N-qx)/a)\,dx
-C_p\sum_{d\le V}\Lambda(d)\sum_a\mu(a)g(ad)|I_a|.
\tag{25}
$$
The moduli are \(p\operatorname{lcm}(a,r)\) or \(p\operatorname{lcm}(ad,r)\), within the displayed budget. For fixed \(x\), the possible \(a\)'s lie in one interval inside \(a\asymp\sqrt N\), including the lower \(a\) cutoff. The first estimate of (20) gives arbitrary logarithmic savings for all its partial sums. Summation by parts against \(\log((N-qx)/a)\), whose sup norm is \(O(L)\) and variation \(O(1)\) on the interval, preserves such savings. For the other term use the corresponding estimate with \(g(ad)\), and sum \(\Lambda(d)g(d)\ll L\). Interchanging the finite sums and integrals in (25) therefore gives \(O_A(M L^{-A})\) per pair. The aggregate AP and sieve errors and exceptional slopes have the same arbitrary savings relative to \(M\pi_P^2\). This proves \(B_{\rm II}^{\rm bal}=O(M\pi_P^2 L^{-3})\).

### Smooth two-sided replacement model

Consider dyadically supported \(a,b,c,d\asymp\sqrt N\) and replace the \(b,d\) weights by smooth profiles \(f(b),g_*(d)\) on their respective dyadic intervals, with fixed rescaled derivative bounds through the finite order specified below. On \(a,c\) allow coefficients of size \(O_\varepsilon(N^\varepsilon)\). This is a determinant model without the row indicator or coupled sharp row cutoff. Eliminating \(m\) from \(ab=N-pm,\ cd=N-qm\) gives \(qab-pcd=(q-p)N\). For fixed \(p\ne q\), substitute
\((m_1,m_2,n'_1,n'_2)=(b,d,pc,qa)\) and \(\Delta=(q-p)N\ne0\) in Bettin–Chandee, Corollary 1, equation (1.4). Here the determinant convention is \(m_1n'_2-m_2n'_1=\Delta\). Write \(M_i,N_i\) for the dyadic scales of \(m_i,n'_i\). Then \(M_i\asymp\sqrt N\), \(N_i\asymp P\sqrt N\), and the shape parameter \(M_1N_2/(M_2N_1)+M_2N_1/(M_1N_2)\) is bounded. Set \(K=P\sqrt N\). The coefficient vectors \(\alpha,\beta\) on \(n'_1,n'_2\) have only \(O(\sqrt N)\) nonzero entries each, being supported on multiples of \(p\) and \(q\) respectively, and \(\|\alpha\|_2\|\beta\|_2\ll_\varepsilon N^{1/2+\varepsilon}\). The corollary subtracts the explicit zero frequency
$$
\sum_{\substack{n'_1,n'_2\\ (n'_1,n'_2)\mid\Delta}}
\frac{(n'_1,n'_2)\alpha_{n'_1}\beta_{n'_2}}{n'_1n'_2}
\int_{\mathbb R} f\!\left(\frac{x+\Delta}{n'_2}\right)
g_*\!\left(\frac{x}{n'_1}\right)\,dx .
\tag{26}
$$
We justify the use of finite-order smoothness by following the Poisson argument of §9. For each \(r=(n'_1,n'_2)\mid\Delta\), put \(u=n'_1/r\), \(v=n'_2/r\), and \(x=n'_1m_2\). The determinant imposes \(x\equiv0\pmod{ru}\) and \(x+\Delta\equiv0\pmod{rv}\). These congruences define one progression of spacing \(Q_r=ruv\asymp K^2/r\). Its residue \(x_0\) satisfies \(x_0/Q_r\equiv-(\Delta/r)\bar u/v\pmod1\), where \(\bar u\) is the inverse of \(u\bmod v\). Set \(D_*=PN\) and \(W_{u,v}(x)=f((x+\Delta)/(rv))g_*(x/(ru))\). The \(x\)-support has length \(O(D_*)\) and lies in \(|x|\ll D_*\). The rescaled bounds give \(\|W_{u,v}^{(j)}\|_1\ll_j D_*^{1-j}\). Poisson summation, with \(e(t)=\exp(2\pi i t)\) and the sign of the frequency reversed, gives the factor \(e(h(\Delta/r)\bar u/v)\) and the Fourier integral
$$
\frac{1}{Q_r}\int_{\mathbb R} W_{u,v}(x)e(hx/Q_r)\,dx
\ll_J \frac{r}{P}(1+|h|r/P)^{-J}
$$
in absolute value, by \(J\) integrations by parts and the bound at \(j=0\). The \(h=0\) term is (26). For fixed \(\xi>0\), the sum of these bounds over \(|h|>N^\xi P/r\) is \(O_J(N^{-\xi(J-1)})\) per coefficient pair, by summing the decaying powers. This holds also if the cutoff is below one, since then \(r/P>N^\xi\). There are \(O(N)\) pairs with nonzero coefficients, so for any prescribed \(C>0\), a sufficiently large fixed \(J=J(C,\xi)\) makes the discarded contribution \(O(N^{-C})\).

For each retained \(h\) with \(0<|h|\le N^\xi P/r\), fix \(x\) in the integral. The profiles and the normalized reciprocal factors \((K/r)/u\) and \((K/r)/v\) are separable and preserve the bounds \(O(\|\alpha\|_2)\) and \(O(\|\beta\|_2)\) on the two coefficient norms. Apply Bettin–Chandee Theorem 1 with \(A=1\), \(u,v\asymp K/r\), and phase parameter \(h\Delta/r\ne0\). For Remark 1 the extra phase \(hx/(ruv)\) has partial derivatives bounded by \(X_*/(u^2v)\) and \(X_*/(uv^2)\), with \(X_*=1+|h|D_*/r\). As \(|\Delta|\ll D_*\), the resulting phase factor is \(O((1+|h|r/P)^{1/2})=O(N^{\xi/2})\). Writing \(S=K/r\), the two size terms in the theorem are \(S^{7/10+1/4}=S^{19/20}\) and \(S^{3/4+1/8}=S^{7/8}\), up to arbitrarily small powers. The integral restores a factor \(D_*/(r(K/r)^2)\asymp r/P\), which cancels \(P/r\) from the number \(O(N^\xi P/r)\) of retained frequencies. Since \(r\le O(K)\) on support and \(\tau(|\Delta|)=N^{o(1)}\), summing over \(r\mid\Delta\) and taking \(\xi\) sufficiently small gives the claimed nonzero-frequency error in (1.4),
$$
O_\varepsilon\!\left(N^\varepsilon \|\alpha\|_2\|\beta\|_2 K^{19/20}\right)
=O_\varepsilon(N^{39/40+\varepsilon}P^{19/20}).
\tag{27}
$$
Relative to the per-pair row scale \(N/P\), the exponent of \(N\) in the ratio is \(-1/40+39\theta/20+\varepsilon\). This gives a power saving for fixed \(\theta<1/78\), or for \(P=N^{o(1)}\). To transfer this estimate to the arithmetic problem one would need estimates for \(\beta_b,\beta_d\) in place of the smooth profiles, the rough-row indicator and coupled sharp cut, and the zero frequency (26). The EH balanced-block proof above uses the small-divisor expansion (24) directly on one arithmetic factor. [Bettin–Chandee, *Trilinear forms with Kloosterman fractions*, Corollary 1 and §9](https://arxiv.org/pdf/1502.00769#page=27)

## 5. Theorem 4. Countermodel boundary and the cubic roughness cutoff

For a nonnegative weight \(f\) on \(1\le n\le N\), let \(\mathcal S(f)\) denote the same ordered second sum with \(f\) in both positions. For a finite fixed-target perturbation define
$$
\Delta(d,a,x)=\sum_{\substack{n\le x\\n\equiv a\pmod d}}\bigl(f_N(n)-\Lambda(n)\bigr),\qquad 0\le x\le N .
\tag{28}
$$

### (a) Unique row marking and per-target EH invisibility when \(2P<y\)

Suppose \(2P<y\). Mark all \(N-pm\) with \(p\sim P\) and \(R_y(m)=1\). Independently assign each such row a symmetric sign \(\varepsilon_m\in\{-1,1\}\), set \(f_N(N-pm)=(1+\varepsilon_m)\Lambda(N-pm)\), and take \(f_N=\Lambda\) elsewhere. If \(pm=p'm'\) and \(p\ne p'\), then \(p\mid m'\), contradicting \(p\le2P<y\) and the roughness of \(m'\). If \(p=p'\), cancellation gives \(m=m'\). Therefore the prescription is single-valued and nonnegative.

For any query \((d,a,x)\), write \(\Delta=\sum_m\varepsilon_m c_m\) with \(c_m\) the nonnegative mass from that row. Since all marks are distinct, \(c_m\le L\pi_P\) and \(\sum_m c_m\le L(N/d+1)\). Hence \(\sum_m c_m^2\le L^2\pi_P(N/d+1)\). Taking integer endpoints suffices. There are \(O(N^3)\) queries with \(d\le N\), including all residue classes. Hoeffding's inequality and a union bound, with threshold \(C L^{3/2}\sqrt{\pi_P(N/d+1)}\) for a sufficiently large absolute \(C\), give probability \(1-O(N^{-2})\) for this threshold to hold for all queries simultaneously. Summing over \(d\le Q\) and using \(Q\le N\) gives on that same event
$$
\sum_{d\le Q}\max_{(a,d)=1,\,x\le N}|\Delta(d,a,x)|
\ll L^{3/2}\sqrt{N\pi_P Q}\qquad(1\le Q\le N).
\tag{29}
$$
Indeed \(\sum_{d\le Q}\sqrt{N/d+1}\le 2\sqrt{2NQ}\). For each target \(N\), each fixed \(0<\delta<1\), and every fixed \(A>0\), the right side is \(O_{\delta,A}(NL^{-A})\) uniformly for \(Q\le N^{1-\delta}\), with the endpoint maximum over \(0\le x\le N\). This uses \(2P<y\), which implies \(P=N^{o(1)}\). On the same high-probability event, every such test satisfied by \(\Lambda\) at scale \(N\) transfers to \(f_N\) at that target. Other subpower scales with \(2P\ge y\) require a separate argument. [Hoeffding, *Probability inequalities for sums of bounded random variables*](https://doi.org/10.1080/01621459.1963.10500830)

In the growing subpower regimes of Section 1 with \(2P<y\), (3) and the uniform lower-bound argument of Theorem 1 apply at this fixed \(N\). For each rough row put \(C_m=A_m^2-\sum_p\Lambda(n_p)^2\ge0\). Then
$$
\mathcal S(f_N)=2\mathcal S+2\sum_{m:R_y(m)=1}\varepsilon_m C_m,\qquad
\operatorname{Var}(\mathcal S(f_N))\ll M(\pi_P L)^4=o(T^2).
\tag{30}
$$
The equality uses \((1+\varepsilon_m)^2=2(1+\varepsilon_m)\). The variance bound uses independence, \(C_m\le(\pi_PL)^2\), and \(M=N^{1-o(1)}\). Chebyshev therefore yields \(\mathcal S(f_N)=2\mathcal S+o_{\mathbb P}(T)\ge(2-o_{\mathbb P}(1))T\). The growth condition in this last step ensures the first-moment lower bound and a negligible diagonal, in addition to unique marking.

### (b) Fixed-power EH detection on isolated rows

Fix \(P=N^\theta\), \(0<\theta<1\), and assume the first moment in (3). Ordinary EH for the actual \(\Lambda\) suffices by taking \(\theta+\rho<1\). Call a rough row good if no prime \(p\sim P\) divides it, and mark only good rows by the sign rule from (a). For good \(m\), another marked point \(N-p'm'\) lies in the query \(a=N\bmod m\) only if \(m\mid p'm'\). Since \((m,p')=1\), this forces \(m\mid m'\). Both rows belong to \((M,2M]\) and \(m'<2m\), so \(m'=m\). Within the row the slope is determined by the marked point. This also proves uniqueness on the good set, by applying the same argument to equal marked points. All row points satisfy \(0<N-pm\le N\), and the class of \(N\) is reduced modulo \(m\). Consequently
$$
\Delta(m,N,N)=\varepsilon_m A_m,\qquad
\#\{\text{bad rough rows}\}
\le\sum_{p\sim P}\left\lfloor\frac{2M}{p}\right\rfloor\ll M/\log P=o(MV_0).
\tag{31}
$$

A uniform row bound converts this count into mass. Apply the dimension-two upper Selberg sieve in the integer slope variable \(k\sim P\) to \(k(N-mk)\). The local root count is \(1\) at \(2\), since \(m\) is odd and \(N\) even. At odd \(\ell\mid mN\) it is \(1\), since \((m,N)=1\); at other primes the roots are distinct and the count is \(2\). For squarefree \(d\) the CRT gives \(\omega_m(d)\) roots, so the divisor count is \(P\omega_m(d)/d+O(\omega_m(d))\), with \(\omega_m\) the multiplicative root count. Set the sifting threshold to \(P^\gamma\), where \(\gamma>0\) is a sufficiently small fixed constant. Take the Selberg weights \(\lambda_d\) supported on squarefree \(d\le P^{1/4}\), with \(\lambda_1=1\) and \(|\lambda_d|\le1\). On squaring the weights, each squarefree least common multiple \(r=[d_1,d_2]\le P^{1/2}\) can arise from at most \(3^{\omega(r)}\) ordered divisor pairs. Hence the total divisor remainder is bounded by
$$
\sum_{r\le P^{1/2}}\mu^2(r)3^{\omega(r)}\omega_m(r)
\le \sum_{r\le P^{1/2}}\tau_6(r)
\ll P^{1/2}(\log P)^5,
$$
where \(\omega_m(r)\le2^{\omega(r)}\) on squarefree \(r\) and \(\tau_6\) is the six-fold divisor function. The dimension-two main upper bound is \(O(P\prod_{\ell\le P^\gamma}(1-\omega_m(\ell)/\ell))\); the sifting parameter is fixed and can be chosen large by making \(\gamma\) small. After division by \(V(P^\gamma)^2\) the normalized local factors are the truncated \(\sigma_N\) factors with additional ratios \((\ell-1)/(\ell-2)\) at odd \(\ell\mid m\). Their product is \(1+O(L/(y\log y))\), by roughness. The unramified tail omitted from \(\sigma_N\) has ratio \(1+O(P^{-\gamma})\), and omission of ramified factors only decreases the bound. This bounds the sifted slope count by \(O(P\sigma_N/(\log P)^2)\).

For the original \(A_m\), a prime slope is above the sieve threshold. Each prime power \(n_p\) whose base is above \(P^\gamma\) also passes the sieve. For bases at most \(P^\gamma\), there are at most \(O(P^\gamma L)\) possible powers, each fixes the slope in the given row, and each has weight at most \(L\). Thus
$$
A_m\ll \frac{LP\sigma_N}{(\log P)^2}+P^\gamma L^2
\ll_\theta \nu\quad(R_y(m)=1).
\tag{32}
$$
By (31) and (32), the bad rows have mass \(o(MV_0\nu)\). The conditional first moment gives \(\sum_{\rm good}A_m=(1+o(1))MV_0\nu\gg_\theta NL^{-5/3}\). These moduli satisfy \(m\le2M\ll N^{1-\theta}\), hence all lie in an EH test with exponent \(1-\theta/2\). Equations (28) and (31) give a discrepancy sum at least this good-row mass, for every choice of signs. If both weights passed that EH test, the triangle inequality would give \(O_A(NL^{-A})\) for every \(A\). Thus whenever \(\Lambda\) satisfies EH, this marked model is detected at a fixed-power slope scale.

### (c) Rough parity at \(z=N^{1/3}\)

Let \(z=N^{1/3}\). Define \(U_z\) by summing the weight \(R_y(m)\Lambda(n_1)\log n_2\) over ordered distinct slopes and rows with \(P^-(n_2)>z\). Let \(K_z\) be the part of \(U_z\) with \(\Omega(n_2)=2\), counting multiplicity and including squares, and \(J_z\) the same sum as \(U_z\) with the additional factor \((-1)^{\Omega(n_2)}\). Since \(1<n_2<z^3\), \(z\)-rough terms are either primes or products of exactly two primes. Thus \(J_z=2K_z-U_z\) exactly. All prime \(n_2\) in the box exceed \(z\) for large \(N\). Replacing \(\Lambda(n_2)\) by \(\Lambda_1(n_2)\) costs at most \(N^{1/2+o(1)}\pi_P=o(T)\): each proper prime power permits \(q\mid N-n_2\), which determines \(m\), and the other slope is free. This proves unconditionally
$$
\mathcal S=U_z-K_z+o(T)=\tfrac12(U_z-J_z)+o(T).
\tag{33}
$$

Assume EH and first take fixed \(\delta,\rho>0\) with \(\delta+\rho+\theta<1\), using \(\theta=0\) in the subpower regime in limits. Put \(D=N^{1-\delta-\rho}/(2P)\) and \(z_*=\min(z,D^{1/2})\). The larger count \(U_{z_*}\) bounds \(U_z\), and \(s_*=\log D/\log z_*\) lies in \([2,3]\). Discard \(p\mid N\) or \(q\mid N\) at cost \(O(M\pi_PL^2(L/\log P))=o(T)\) by a trivial bound. Replace the first prime-power weight \(\Lambda(n_1)\) by \(\Lambda_1(n_1)\) at cost \(N^{1/2+o(1)}\pi_P\). For the retained pairs with \(g(3)=1\), the simultaneous rough row and prime \(n_1\) force \(3\mid n_2\), so their contribution is zero. At all other primes \(g(\ell)\le1/\ell+O(1/\ell^2)\), with \(g(2)=0\) and \(g(\ell)<1\). This yields the dimension-one bound uniformly for the remaining pairs.

Apply the outer upper linear sieve to \(n_2\) with squarefree divisor \(d\le D\) and threshold \(z_*\). Its divisor remainders are estimated by the progression evaluation of Theorem 3 at \(t=d\), with the inner row-sieve level \(N^\rho\). The modulus is \(p\operatorname{lcm}(d,r)\le N^{1-\delta}\) and multiplicity is at most \(\pi_P\tau(k)^3\) for modulus \(k\). The exact weighted length is \(I_q=\int_M^{2M}\log(N-qx)\,dx\), from partial summation with weight of sup norm plus variation \(O(L)\). The resulting divisor main is \(I_q C_pg(d)\). The aggregate absolute error is \(O_A(M\pi_P^2L^{-A})\) by the same fundamental-lemma and AP estimates, including the weighted prime-power removal. Thus the upper-sieve weights give per-pair main upper terms \(I_q C_p\prod_{\ell\le z_*}(1-g(\ell))(F(s_*)+o(1))\), with total additive error \(o(T)\).

Uniformly in these pairs the ratio of this local product to \(V(z_*)J_{p,q}(0)\) is \(1+o(1)\). Indeed beyond \(z_*\) the generic normalized factor is \(1+O(\ell^{-2})\), and the exceptional primes divide \(Npq(p-q)\), giving total reciprocal mass \(O(L/(z_*\log z_*))=o(1)\). Since \(I_q=ML(1+O_c(1/L))\), after using (21) and (23), Mertens and the explicit \(F(s_*)\) give
$$
U_z\le U_{z_*}\le
\left((2+o(1))\frac{L}{\log D}\right)T+o(T),\qquad
L V(z_*)F(s_*)=(2+o(1))\frac{L}{\log D}.
\tag{34}
$$
For fixed \(\delta,\rho\) take the limit superior and then let \(\delta,\rho\) decrease to zero. This proves \(U_z\le(2+o(1))T\) for growing subpower \(P\), and \(U_z\le(2/(1-\theta)+o(1))T\) for fixed powers. The use of \(z_*\) keeps the linear-sieve formula in its stated range even for \(\theta\ge2/3\). [Iwaniec, *On the error term in the linear sieve*](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf)

In the subpower case under EH, a separate lower bound \(K_z\ge\eta T\) for a fixed \(\eta>0\) yields \(\limsup\mathcal S/T\le2-\eta\). Alternatively the separate input \(J_z\ge-(1-\log 2+o(1))T\) gives \(\limsup\mathcal S/T\le (3-\log 2)/2=1.153426\ldots\). These are conditional implications of (33)–(34).

The specific lower-sieve obstruction can be seen by fixing a putative smaller prime factor \(r>z\) of \(n_2\). Its cofactor \(b=n_2/r<z^2\), with \(b\ge r\), is prime if it is \(z\)-rough. For subpower slopes \(q<z\); with \(q\nmid N\) a prospective sieve divisor \(d\mid b\) is coprime to \(q\). Imposing \(rd\mid n_2\) fixes \(m\bmod rd\) and hence fixes \(n_1\bmod prd\), even when \(p\) shares a factor with \(d\). At a fixed EH exponent \(1-\delta\) the cofactor level is therefore at most \(D_b=N^{1-\delta}/(Pr)\), even before any rough-row modulus. For \(\log r/L=t>1/3\),
$$
\frac{\log D_b}{\log z}\le 3(1-\delta-\log P/L-t)<2 .
\tag{35}
$$
Even the smaller sufficient cutoff \(\sqrt{N/r}\) would give \(s\le2(1-\delta-\log P/L-t)/(1-t)<2\). If the available level is positive the lower linear-sieve function is \(f(s)=0\), and a nonpositive level gives no sifting range. This fixed-factor lower-sieve argument requires an additional estimate to yield a positive semiprime lower bound. The argument supplies a sieve-method boundary and asserts no logical equivalence with binary Goldbach or the twin-prime conjecture.

## Appendix A. Lean 4.36.0 declaration blueprint

The target module is `lean/FareyGoldbach/OneSidedPrimeMarking.lean`. The block below is a complete Lean input using Mathlib. Its declarations prove the finite variance expansion (1), marking and row isolation, the two odd local expectations and the factor at two, the fixed-target local identity, and the finite rough parity decomposition. The declaration `bettin_chandee_exponents` verifies the rational exponent comparison after substituting the balanced scales. The declaration `log_constant_bound` proves the finite implication for the logarithmic constant under its explicit real inequality hypotheses. The proof treats the finite weights as real sums. For the cubic cutoff use the natural cutoff equal to the floor of the real cube root, so a rough factor is at least one above the natural cutoff. The applications of Bombieri–Vinogradov, Elliott–Halberstam, and sieve estimates, together with all asymptotic error estimates, are handled in the main text.

```lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace FareyGoldbach.OneSidedPrimeMarking

variable {ι κ : Type*} [DecidableEq κ]

def rowTotal (P : Finset κ) (a : κ → ℝ) : ℝ := ∑ p ∈ P, a p

def rowDiagonal (P : Finset κ) (a : κ → ℝ) : ℝ := ∑ p ∈ P, a p ^ 2

def rowOffDiagonal (P : Finset κ) (a : κ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P.erase p, a p * a q

theorem offDiagonal_add_diagonal (P : Finset κ) (a : κ → ℝ) :
    rowOffDiagonal P a + rowDiagonal P a = rowTotal P a ^ 2 := by
  unfold rowOffDiagonal rowDiagonal rowTotal
  rw [← Finset.sum_add_distrib, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum, pow_two]
  exact Finset.sum_erase_add P (fun q => a p * a q) hp

theorem variance_expansion (I : Finset ι) (P : Finset κ)
    (r : ι → ℝ) (a : ι → κ → ℝ) (ν : ℝ) :
    (∑ m ∈ I, r m * rowOffDiagonal P (a m)) =
      (∑ m ∈ I, r m) * ν ^ 2
      + 2 * ν * ((∑ m ∈ I, r m * rowTotal P (a m)) - (∑ m ∈ I, r m) * ν)
      + (∑ m ∈ I, r m * (rowTotal P (a m) - ν) ^ 2)
      - (∑ m ∈ I, r m * rowDiagonal P (a m)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h : rowOffDiagonal P (a m) =
      rowTotal P (a m) ^ 2 - rowDiagonal P (a m) := by
    linarith [offDiagonal_add_diagonal P (a m)]
  rw [h]
  ring

theorem unique_mark {N p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hrough : ¬ p ∣ n) (hm : p * m ≤ N) (hn : q * n ≤ N)
    (h : N - p * m = N - q * n) : p = q ∧ m = n := by
  have heq : p * m = q * n := by omega
  have hd : p ∣ q * n := heq ▸ dvd_mul_right p m
  have hpq : p = q :=
    ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp hd).resolve_right hrough)).resolve_left hp.ne_one
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos heq⟩

theorem good_row_isolation {N M m n q : ℕ} (hm : M < m) (hn : M < n)
    (_hm' : m ≤ 2 * M) (hn' : n ≤ 2 * M)
    (hc : m.Coprime q) (hb : q * n ≤ N)
    (h : N - q * n ≡ N [MOD m]) : n = m := by
  have hsum : (N - q * n) + q * n = N := Nat.sub_add_cancel hb
  have hmod : (N - q * n) + q * n ≡ N + 0 [MOD m] := by
    rw [hsum, Nat.add_zero]
  have hd : m ∣ q * n := Nat.modEq_zero_iff_dvd.mp (h.add_left_cancel hmod)
  obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hd
  have hk0 : k ≠ 0 := by
    intro h0
    simp [h0] at hk
    omega
  have hk2 : ¬ 2 ≤ k := by
    intro h2
    have hh := Nat.mul_le_mul_left m h2
    omega
  have h1 : k = 1 := by omega
  simpa [h1] using hk

theorem odd_slope_average (s : ℚ) (hs : 0 < s) :
    (1 / s) * (1 + 1 / s) + (1 - 1 / s) * (1 - 1 / s ^ 2) =
      1 + 1 / s ^ 3 := by
  field_simp [ne_of_gt hs]
  ring

theorem even_target_average (s : ℚ) (hs : 0 < s) :
    (1 + 1 / s) ^ 2 / (s + 1) + s / (s + 1) * (1 - 1 / s ^ 2) ^ 2 =
      1 + 1 / s ^ 3 := by
  have h : s + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt hs, h]
  ring

theorem local_rough_factor (ℓ : ℚ) (h : ℓ ≠ 1) :
    ℓ ^ 2 * (ℓ - 3 + 1 / (ℓ - 1)) / (ℓ - 1) ^ 3 =
      (ℓ * (ℓ - 2) / (ℓ - 1) ^ 2) ^ 2 := by
  have hn : ℓ - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp [hn]
  ring

theorem bettin_chandee_exponents (θ : ℚ) :
    (1 / 2 + (1 + 2 * θ) * (7 / 20) + (1 / 2 + θ) * (1 / 4)
      = 39 / 40 + (19 / 20) * θ) ∧
    (39 / 40 + (19 / 20) * θ < 1 - θ ↔ θ < 1 / 78) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith

theorem log_constant_bound {S U J T : ℝ}
    (hS : S = (U - J) / 2) (hU : U ≤ 2 * T)
    (hJ : -(1 - Real.log 2) * T ≤ J) :
    S ≤ ((3 - Real.log 2) / 2) * T := by
  linarith

theorem good_row_discrepancy (I : Finset ι) (m : ι)
    (A ε contribution : ι → ℝ) (hm : m ∈ I)
    (hdiag : contribution m = ε m * A m)
    (hzero : ∀ i ∈ I, i ≠ m → contribution i = 0) :
    (∑ i ∈ I, contribution i) = ε m * A m := by
  classical
  rw [Finset.sum_eq_single m hzero (fun h => (h hm).elim), hdiag]

theorem equal_odd_local_means (s : ℚ) (hs : 0 < s) :
    (1 / s) * (1 + 1 / s) + (1 - 1 / s) * (1 - 1 / s ^ 2) =
      (1 + 1 / s) ^ 2 / (s + 1) + s / (s + 1) * (1 - 1 / s ^ 2) ^ 2 :=
  (odd_slope_average s hs).trans (even_target_average s hs).symm

theorem two_adic_total (H C : ℚ) : (H / 2) * (4 * C) = H * (2 * C) := by
  ring

def omegaCount (n : ℕ) : ℕ := n.primeFactorsList.length

def roughAt (z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < p

theorem omegaCount_eq_one_iff_prime {n : ℕ} (hn : 1 < n) :
    omegaCount n = 1 ↔ n.Prime := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
    have hp' : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    have heq : p = n := by
      have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
      simpa [hp] using hprod
    exact heq ▸ hp'
  · intro hp
    simp [omegaCount, Nat.primeFactorsList_prime hp]

theorem unique_rough_mark {N P y p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpP : p ≤ 2 * P) (hy : 2 * P < y) (hr : roughAt y n)
    (hm : p * m ≤ N) (hn : q * n ≤ N)
    (h : N - p * m = N - q * n) : p = q ∧ m = n := by
  apply unique_mark hp hq _ hm hn h
  intro hd
  exact (not_lt_of_ge (hpP.trans hy.le)) (hr p hp hd)

theorem omegaCount_two_iff_semiprime {n : ℕ} :
    omegaCount n = 2 ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by
      intro hz
      simp [omegaCount, hz] at h
    cases hl : n.primeFactorsList with
    | nil => simp [omegaCount, hl] at h
    | cons p tail =>
      cases tail with
      | nil => simp [omegaCount, hl] at h
      | cons q tail =>
        have ht : tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [omegaCount, hl, List.length_cons] at h
          omega
        subst tail
        refine ⟨p, q, ?_, ?_, ?_⟩
        · exact Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hl]; simp)
        · exact Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hl]; simp)
        · simpa [hl] using Nat.prod_primeFactorsList hn0
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hperm := Nat.primeFactorsList_unique (l := [p, q]) (n := p * q)
      (by simp) (by simp [hp, hq])
    simpa [omegaCount] using hperm.length_eq.symm

private theorem pow_length_le_prod (z : ℕ) (xs : List ℕ)
    (h : ∀ a ∈ xs, z ≤ a) : z ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem rough_count_under_cube {z n : ℕ} (hn : 1 < n)
    (hc : n < (z + 1) ^ 3) (hr : roughAt z n) :
    omegaCount n = 1 ∨ omegaCount n = 2 := by
  have hn0 : n ≠ 0 := by omega
  have hfactor : (z + 1) ^ omegaCount n ≤ n := by
    calc
      (z + 1) ^ omegaCount n ≤ n.primeFactorsList.prod := by
        apply pow_length_le_prod
        intro a ha
        exact Nat.succ_le_of_lt
          (hr a (Nat.prime_of_mem_primeFactorsList ha)
            (Nat.dvd_of_mem_primeFactorsList ha))
      _ = n := Nat.prod_primeFactorsList hn0
  have hpos : 0 < omegaCount n := by
    have hl := (Nat.primeFactorsList_ne_nil n).2 hn
    simpa [omegaCount] using List.length_pos_iff.mpr hl
  by_contra! hab
  have hthree : 3 ≤ omegaCount n := by omega
  have hin : (z + 1) ^ 3 ≤ (z + 1) ^ omegaCount n :=
    Nat.pow_le_pow_right (by omega) hthree
  exact (not_le_of_gt hc) (hin.trans hfactor)

def liouvilleWeight (n : ℕ) : ℝ := (-1 : ℝ) ^ omegaCount n

theorem rough_weighted_parity_split (I : Finset ι) (n : ι → ℕ)
    (w : ι → ℝ) {z : ℕ}
    (h : ∀ i ∈ I, 1 < n i ∧ n i < (z + 1) ^ 3 ∧ roughAt z (n i)) :
    let U := ∑ i ∈ I, w i
    let K := ∑ i ∈ I, if omegaCount (n i) = 2 then w i else 0
    let J := ∑ i ∈ I, w i * liouvilleWeight (n i)
    (∑ i ∈ I, if (n i).Prime then w i else 0) = U - K ∧
      U - K = (U - J) / 2 := by
  classical
  dsimp
  constructor
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rcases h i hi with ⟨h1, h3, hr⟩
    rcases rough_count_under_cube h1 h3 hr with hcnt | hcnt <;> simp [← omegaCount_eq_one_iff_prime h1, hcnt]
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rcases h i hi with ⟨h1, h3, hr⟩
    rcases rough_count_under_cube h1 h3 hr with hcnt | hcnt
    · simp [liouvilleWeight, hcnt]
      ring
    · simp [liouvilleWeight, hcnt]

end FareyGoldbach.OneSidedPrimeMarking
```
