# Shifted-prime two-point Chowla and the ordinary two-point logarithmic threshold

## 1. Executive Scope & Honest Boundary

Let $L=\log X$. Write $\lambda$ for the Liouville function, $\mu$ for the Möbius function, $\Lambda$ for the von Mangoldt function, and $\pi(X)$ for the number of primes up to $X$. The two target estimates are

$$
\sum_{p\le X}\lambda(p+1)\lambda(p+2)=o(\pi(X)),
\qquad
\sum_{n\le X}\lambda(n)\lambda(n+1)=o(X/L).
$$

**Both target estimates remain open.** The second is a quantitative strengthening of ordinary two-point cancellation. The rough affine Möbius subfamily studied in Section 4 is only one component of that problem. The finite matching certificates in Section 3 prove sign counts at the stated cutoffs. The asymptotic results there supply eligible endpoints, while positive-density matching still requires co-occurrence in the same cells. The determinant major-arc estimate in Section 2 uses an explicit zero-free input. The other results in Sections 2–4 are unconditional under their stated range and cutoff hypotheses. [Lichtman's binary Chowla bounds](https://arxiv.org/html/2611.28392v1#S1)

## 2. Track A — Unbalanced Boxes, CRT Rearrangement & Cofactor Spectrum

### Set-up and conditional determinant estimates

Take $MN\asymp X$, $M=X^\gamma$, and both factors of fixed positive power size. Use the rough Vaughan coefficients
$$
\alpha_m=\mu(m)R_z(m),\qquad
\beta_n=R_z(n)\left(\log n-\sum_{\substack{d\mid n\\d\le V_0}}\Lambda(d)\right),
\qquad V_0=X^{1/50},
$$
where $R_z(n)=\mathbf1_{P^-(n)>z}$ and $P^-(1)=\infty$. The bank products $a,b\asymp Y$ are odd, $Y=X^{o(1)}$, $Y\gg \exp(cL^\alpha)$ for some fixed $\alpha>0$, and $4Y<z$. At the exact layer $mn=ak-1$, $rs=bk-1$, the added edge weight is $\lambda(ak+1)\lambda(bk+1)$.

**Conditional on the zero-free input used in Paper 29:** assume that each Dirichlet $L$-function is zero-free in $\Re s>7/8$, with principal poles treated separately. For $\gamma\le0.48-\varepsilon$, the sum over all determinant major arcs with denominators $q\le L^{A_0}$ is $O_A(XY L^{-A})$ for every fixed $A,A_0$. Character expansion places a genuine prime-bank character on the bank sum. A contour shift to $\Re s=15/16$ controls nonprincipal bank characters and the remainder for the principal character. Integration by parts removes the high-frequency principal term. At low frequency the short Vaughan divisor and the roughness expansion give outer moduli $\le qMV_0X^{o(1)}$, inside weighted single-point Liouville–Bombieri–Vinogradov. The conditional estimate uses this input through the bank factor. [Paper 29, *Quantitative Reflected Chowla* (Zenodo DOI)](https://doi.org/10.5281/zenodo.24868587) · [Major-arc framework](https://arxiv.org/html/2611.28392v1#S8)

With determinant variable $t=bmn-ars$, set $h=t+2(b-a)$. The minor-arc kernel is $\mathbf1_{h=b-a}-H_{\rm maj}$. The exact slice of $H_{\rm maj}$ has size $O(XL^{O(1)})$, from the raw absolute bound $XYL^{O(1)}$ and the pointwise kernel bound $O(L^{3A_0}/Y)$. Thus **the aggregate of all non-exact layers** $h\ne b-a$ is also $O_A(XYL^{-A})$ under the same zero-free input. The surviving layer is the point mass $h=b-a$. [Determinant kernel and divisor second moment](https://arxiv.org/html/2611.28392v1#S6)

### Unconditional arithmetic and spectral estimates

- **CRT and multiplicities.** On the original rough support, a common prime of $ak-1$ and $bk-1$ divides $a-b$ and exceeds $z$. For $a\ne b$ this is impossible. Following short-divisor and Brun expansions, fix $a,b$ and combine the two endpoint congruences using $D=[m\ell,r\ell']$, where $\ell,\ell'\le X^{0.02+o(1)}$ include the short divisors. If compatible, they give $k\equiv k_0\bmod D$. For $w=b(ak+1)$ the symbol becomes $\lambda(ab)\lambda(w)\lambda(w-h)$ with $h=b-a$ and $w\equiv abk_0+b\bmod abD$. Grouping representations at a fixed actual modulus carries a divisor-function power, with no square-root modulus cost from the rearrangement. A full interval of length comparable to $X/Y$ contains $\asymp X/(YD)$ terms in this progression, with $X/(YD)\ge X^{0.96-2\gamma-o(1)}$. Actual interval intersections may be shorter. The missing estimate is a weighted two-point estimate on these coupled progressions. Even a square-root-level distribution theorem for the additional $D$ would only cover $2\gamma+0.04<1/2$ under the worst-modulus bound.
- **Two removable subfamilies.** If an odd prime $p>L^K$ divides both $ak+1$ and $bk+1$, then $p\mid a-b$ and $k$ is fixed modulo $p$. There are $O(Y^2/p)$ eligible $(a,b)$ and the divisor second-moment bound gives $O(XL^{O(1)}/(Yp))$ absolute weight per pair. Summing $p^{-2}$ yields any prescribed log saving by choosing $K$ large. If $(ak+1)(bk+1)$ is a square, its two factors have the same squarefree kernel, which divides $a-b$. There are at most $X^{1/2+o(1)}$ possible $k$ per pair. With divisor weights, their aggregate is $X^{1/2+o(1)}Y^2=o(XYL^{-A})$ for each fixed $A$. [Divisor second moment, equation (6.12)](https://arxiv.org/html/2611.28392v1#S6)
- **Cofactor Fourier estimates.** Put $F(v)=\sum_{mn=v}\alpha_m\beta_n$ with the dyadic supports imposed, $U(k)=\sum_{a\in\mathcal A}\eta_Y(a)F(ak-1)\lambda(ak+1)$, and $\widehat U(\xi)=\sum_kU(k)e(k\xi)$, with $e(t)=e^{2\pi it}$. These frequencies are attached to $k$. On the arcs with denominator $q_0\le L^C$ and radius $YL^C/X$, splitting $k\bmod q_0$ gives a single-point progression for $ak+1$ with modulus at most $aq_0MV_0X^{o(1)}$. Weighted Liouville–BV yields $\sup_{\mathfrak M_k}|\widehat U|\ll_A XL^{-A}$, and the arc measure gives $\int_{\mathfrak M_k}|\widehat U|^2\ll_A XYL^{-A}$ for $\gamma\le0.48-\varepsilon$. With $\gamma<0.23$ fixed, the level-$1/4$ Möbius theorem with a separate phase per modulus, transferred using $\lambda=\mu*\mathbf1_{\square}$ on the reduced classes, yields $\sup_{\mathbb R/\mathbb Z}|\widehat U|\ll_A XL^{-A}$. Squaring this last bound over the whole circle still costs a factor $X/Y$ relative to the energy scale, before log savings. [Weighted BV, Lemma 5.4](https://arxiv.org/html/2611.28392v1#S5) · [Shao–Teräväinen, Remark 1.8](https://arxiv.org/pdf/2006.05954v2#page=4)

### Scope of the obstructions

For a length-$Z$ ambient sum and an admissible progression of modulus $D_t\le Z$, generic character detection followed by Cauchy–Schwarz and Parseval gives $O(Z/\sqrt{D_t})$ from bounded coefficients. The progression contains only $O(Z/D_t)$ terms. This $\sqrt{D_t}$ loss pertains to the norm argument. The direct CRT representation above retains the progression and exposes the required signed estimate.

Over $\mathbb F_{13}$ let $F_u(T)=T^2+u$ and $u=(2-t^2)/(t^2-1)$. The two fibres $u=5,6$ have $t^2=12,3$, respectively. The negatives of $5,6,7,8$ are all nonsquares, so both centres and both shifts in each fibre are irreducible. Each fibre has $\lambda(F_u+1)\lambda(F_u+2)=+1$ because $(u+2)/(u+1)$ is a square. With common cofactor $k=1$, the two shifted factors $F_5+2,F_6+2$ are coprime and their product is nonsquare, yet the joint edge weight is $+1$. This tests deductions from the joint-sign algebra, including coprimality and square removal. Literal nontrivial Type II factorizations of the irreducible centres have empty support.

## 3. Track B — Semiprime Cross-Matching & Low-Modulus Capacity

### Unconditional eligible endpoint supply

Write $P^+(n)$ for the largest prime factor. For the event $\min(P^+(p+1),P^+(p+2))>y$, the lower limiting proportions are at least $1/8$ at the strict cutoff $y=\sqrt{X+2}$ and $31/72$ at $y=X^{1/3}$. A positive lower limiting proportion also follows for each fixed $y=X^\theta$ with
$$
\theta<1-\tfrac12e^{-1/32}=0.515383\ldots .
$$
For $y=X^\theta$, let $T_j$ be the normalized logarithm of the $y$-smooth part of $p+j$. The lower bound uses $\min(T_1,T_2)\ge(1-o(1))T_1T_2$ and retains odd distinct prime pairs with product at most $\sqrt X/L^K$. Their BV main term is the area of $\{(s,t)\in[0,\theta]^2:s+t\le1/2\}$, giving $1/8$ at $1/2$ and $7/72$ at $1/3$. For $\theta>1/2$, Brun–Titchmarsh bounds each extra one-sided logarithmic mass by $2\log((1/2)/(1-\theta))+o(1)$. These estimates use varying cofactors. [Goldfeld's shifted-prime logarithmic moment](https://www.math.columbia.edu/~goldfeld/PrimeShifts.pdf) · [Brun–Titchmarsh inequality in the required form](https://ora.ox.ac.uk/objects/uuid%3Af34a2af4-c36d-4f9b-bad7-016a7a989203/files/m22685a8edf2e5142a452f7a8fd0f6ea3)

There is also a fixed $c>0$ for which a positive proportion of primes in $(X/2,X]$ supply both types of representation in $X^c<b<X^{0.495}$, with $hb\ll X^{0.974}$. Each such prime has both large factors above $X^{0.513}$ and a left tag $s\in(X^{0.001},X^{0.002}]$. If $u=P^+(p+1)$ and $r=P^+(p+2)$, the two left quotients are $u$ and $su$, with the same $b=(p+2)/r$ but different $h$. To check the constant, weight the preceding moment calculation by the left-tag count. With $a_0=0.498$, the normalized upper bound for the union of the two smooth events is
$$
2a_0+4\log\frac{1/2}{1-0.002-0.513}
 +0.002-\frac{a_0^2}{2}+o(1)=0.995835\ldots+o(1).
$$
The last term is the BV triangle with a third, tagged prime. A two-form upper sieve for $r,br-2$ gives $O(c\pi(X)+X/L^2)$ labels at $b\le X^c$, allowing their removal for sufficiently small $c$. This establishes an asymptotic supply in cells with room for another point. The construction does not put both types in a single cell.

### Capacity reduction and reproducible counts

For fixed $(h,b)$, write $p=hu-1$ and $r=(hu+1)/b$. Count $A_{h,b}$ when $p,r,u$ are prime with $u$ odd and $2u>X^{1/3}$, and $B_{h,b}$ when $p,r$ are prime and $u>X^{1/3}$ is an odd semiprime with both factors above the chosen lower cutoff. Both require $r>X^{1/3}$. A mixed cell matches one prime quotient to one semiprime quotient. Their Liouville products are opposite because the shared $\lambda(h)\lambda(b)\lambda(r)$ factor is the same and the left quotients have opposite parity of $\Omega$. Their centres differ by a nonzero multiple of $2hb$. With $C=A+B$ and $S=B-A$ in each cell,
$$
\sum_{h,b}\min(A_{h,b},B_{h,b})=\frac12\sum_{h,b}(C_{h,b}-|S_{h,b}|).
$$
When the two semiprime factors and the right prime have fixed positive power lower bounds, a label belongs to $O(1)$ cells with a constant depending on those bounds. Selecting a matching inside each cell and dividing by the maximum reuse yields a feasible fractional matching on the bipartite sign graph. Thus a positive-proportion lower bound for this sum would give positive-proportion certificates of both signs.

The strict finite experiment uses $p\in(X/2,X]$, $X^{0.05}<b<X^{0.495}$, $2hb\le X/2$, both large factors above $X^{0.505}$, and both semiprime factors above $X^{0.001}$. The narrow tag interval used in the asymptotic proof contains no prime at these cutoffs. The denominators are $\pi(50000)=5133$ and $\pi(100000)=9592$.

| Additional bound on $hb$ | $X$ | Mixed cells | $\sum\min(A,B)$ | $\sum(C-|S|)$ | $\sum\min(A,B)/\pi(X)$ | $\sum(C-|S|)/\pi(X)$ |
|---|---:|---:|---:|---:|---:|---:|
| None beyond capacity | 50,000 | 125 | 268 | 536 | 5.221% | 10.442% |
| None beyond capacity | 100,000 | 245 | 584 | 1,168 | 6.088% | 12.177% |
| $X^{5/8}$ | 50,000 | 113 | 256 | 512 | 4.987% | 9.975% |
| $X^{5/8}$ | 100,000 | 216 | 554 | 1,108 | 5.776% | 11.551% |
| $X^{1/2}$ | 50,000 | 61 | 198 | 396 | 3.857% | 7.715% |
| $X^{1/2}$ | 100,000 | 100 | 411 | 822 | 4.285% | 8.570% |

The maximum mixed-cell reuse is two in these rows. In the full strict capacity window, the resulting combined sign-coverage lower bounds are 5.221% and 6.088%. The enumeration by prime factorization was cross-checked by CRT enumeration. [Companion audit data](../scripts/route_q/archive_w4/semiprime_common_cell_audit.csv)

### Distribution and parity boundaries

Estimating the absolute cell sum requires arbitrary signs $\xi_{h,b}$ by duality. In the semiprime expansion $u=de$, a signed bilinear estimate must retain both $\Lambda(hde-1)$ and $\Lambda((hde+1)/b)$, with the integrality condition and the exact type cutoffs. The base $p$-modulus is $hb$. At $h,b\asymp X^{0.495}$ the exponent $0.99$ exceeds $1/2$, $3/5$ and $5/8$ by $0.49$, $0.39$ and $0.365$, respectively. In the $r$ coordinate the relative exponent is still $0.495/0.505\simeq0.9802$. The two larger comparison levels use restricted weights. They do not supply arbitrary cell dual signs or the second prime weight. [Maynard, well-factorable level $3/5$](https://arxiv.org/abs/2006.07088) · [Pascadi, triply well-factorable level $5/8$](https://arxiv.org/abs/2505.00653) · [Friedlander–Iwaniec, the additional bilinear hypothesis](https://arxiv.org/abs/math/9811186)

The lower-modulus experiment is a distinct asymptotic supply problem. If $hb\le X^\vartheta$ and $p\asymp X$, then on the $A$ side $ur=(p+1)(p+2)/(hb)\gg X^{2-\vartheta}$. In particular one of the two prime factors must be $\gg X^{11/16}$ at $\vartheta=5/8$ or $\gg X^{3/4}$ at $\vartheta=1/2$. The endpoint theorem at exponent $0.513$ does not guarantee that joint tail.

The parity obstruction survives formal rearrangement. In the cover, $F+1=hU$, $F+2=bR$ with irreducible $R$ force $\lambda(U)=-\lambda(h)\lambda(b)$, so each cell has a single colour. On integers, $w(u)=1+\lambda(u)$ deletes the prime-quotient class. Odd short-divisor tests $d_1\mid p$, $d_2\mid r$, $d_u\mid u$ reduce, when compatible, to a reduced class for $u/d_u$ modulo $bd_1d_2$. Liouville–BV controls the summed discrepancy when this modulus is below $(X/(hd_u))^{1/2-\varepsilon}$ with the quotient scale of fixed positive power size. The model fails a genuinely signed bilinear test even with the two outer prime weights retained. At $u=de$, the exact identity $\lambda(d)\lambda(e)(w(de)-1)=1$ makes its discrepancy equal to the tuple count. An estimate able to distinguish the model must carry information beyond unsigned divisor data.

## 4. Track C — Prime-Factor Extraction & Double-Exceptional Mid-Range

Let $I=(X/2,X]$, $z_0=\exp(L^{\beta'})$, and $\beta'=1/2-\eta\in(0,1/2)$. Define $f_{z_0}(n)=\mu(n)R_{z_0}(n)$ and $C_{z_0}=\sum_{m\in I}f_{z_0}(m)f_{z_0}(2m+1)$. All estimates below concern this rough Möbius component.

### Extraction, scales and ranges

Using $\mu(\ell v)=-\mu(v)$ for $\ell\nmid v$ and $\log m=\sum_{\ell\mid m}\log\ell$ on squarefree support gives
$$
C_{z_0}=-\frac1L\sum_{\ell>z_0\ {\rm prime}}\log\ell
 \sum_{\substack{v\in I/\ell\\\ell\nmid v}}f_{z_0}(v)f_{z_0}(2\ell v+1)
 +O(XL^{-1-2\beta'}).
$$
Removing the exclusion $\ell\nmid v$ costs $O(X/z_0)$ in the numerator. The $v=1$ layer is included.

For a new cutoff $y=\exp(L^b)$, with $\beta'<b<1/2$, the pure double-$y$-rough squarefree support has log-weighted mass $\asymp XL^{-2b}$ in **one multiplicative dyad** $\ell\asymp P=X^\alpha$ with fixed $0<\alpha<1$, using the full product interval $I$. A band $[X^{a_1},X^{a_2}]$ of fixed positive exponent width has mass $\asymp XL^{1-2b}$. These orders follow from the two-form fundamental lemma at fixed $\ell$ and $\sum\log\ell/\ell$. In the bounded-hit double-exceptional remainder there can also be $(\log L)^{O(1)}$ factors. A sufficient uniform signed bound per dyad is $O(XL^{-2b-d})$ with $d>1-2b$. [Two-residue sieve and divisor patterns](https://arxiv.org/html/2611.28392v1#S4)

| Part of the extraction numerator | Unconditional estimate and mechanism |
|---|---|
| $z_0<\ell\le\exp(L^\theta)$, fixed $\theta<1$ | $o(X)$. First apply the two-form sieve up to $\exp(L^{\theta_0})$ for $\beta'<\theta_0<2\beta'$. Extend from $\theta_0$ to $\theta_1<\min(2\theta_0,1)$ by choosing new banks with upper exponent $b<\theta_0$ and $2b>\theta_1$. The extracted primes lie above the banks. Removing the single-typical terms leaves $O(XL^{\theta_1-2b+o(1)})$. A finite iteration covers every such $\theta$. |
| Fixed-power middle ranges and the transition from either tail | Terms in which either $2m$ or $2m+1$ is typical in the new banks contribute $O_A(XL^{-A})$. Type II uses the rough Möbius variable and absorbs the extracted prime into the other coefficient, or leaves its logarithmic divisor weight in the passive cofactor. For Type I with polynomial $v$, fixing $\ell$ permits weighted Möbius–BV at length $X/\ell$ on the source-typical side. At small $\ell$ on the target-typical side, the modulus includes $\ell$ and stays below the BV bound by reducing the Vaughan cutoff. On the moving large-$\ell$ transition, fix $v$ and apply prime BV before restoring the single-point Möbius sign in $v$. This last switch is used for $v\gg\exp(L^\theta)$ with $\theta>b$ and $\ell\ge X^{1-\delta}$ for fixed sufficiently small $\delta>0$. The remaining double-exceptional bound on a fixed positive exponent-width band is $O(XL^{1-2b+o(1)})$. |
| $\ell\ge X/\exp(L^\theta)$, fixed $\theta<1-\eta$ | $o(X)$, including $v=1$. Decompose the $\ell$ prime weight by rough Vaughan and remove target-typical terms. For fixed $v$, the two-form upper sieve on the prime and the target exceptions gives $O((X/v)L^{-b+o(1)})$. The rough harmonic sum up to $\exp(L^\theta)$ is $O(1+L^{\theta-\beta'})$. Choose fixed $b<1/2$ with $\theta<\beta'+b$. |

For the single-typical estimates the marked side retains any old roughness condition and the logarithmic divisor weight is unchanged under inserting the active primes, which are outside the extraction band. The new bank count and the Vaughan thresholds are taken with fixed exponent margins. These arguments use the published typical-term and weighted BV inputs without assuming a one-point theorem uniform over growing affine slopes. [Weighted Type I and fixed-bank Type II](https://arxiv.org/html/2611.28392v1#S5) · [Typical-term estimates](https://arxiv.org/html/2611.28392v1#S7)

### Expansion zero mode and unsigned replacement

For an independent prime $q>y$, multiplying both affine arguments by $q$ gives the projection onto $q\mid n$:
$$
\sum_{v\in I/\ell}f_y(v)f_y(2\ell v+1)
=\frac1q\sum_{c\bmod q}\sum_{n\in qI/\ell}
 f_y(n)f_y(2\ell n+q)e(cn/q)+O(X/(q\ell)+1),
$$
where $f_y=\mu R_y$. Any exclusion $\ell\nmid v$ is carried over as $\ell\nmid n$ for $q\ne\ell$. For a fixed-power $\ell$ dyad and auxiliary primes $q\asymp Q=X^2$, the **averaged zero character** is $O_A(XL^{-A})$. To see this, group by $H=2\ell n$. The coefficient has size at most $\log H$, and the zero character is a convolution in $H+q$ over $q\in[H/(2X),H/X]\cap[Q,2Q]$. Freeze this interval on blocks of length $Q$ at total cost $O(L^2)$ after normalization. The short-interval Fourier bound for $\mu$ applies at scale $QX$ and length $Q=(QX)^{2/3}$. A Brun expansion and short smooth-divisor convolution transfer it to $f_y$. Parseval for the block convolution and Cauchy–Schwarz over the blocks then give the stated bound. The full nonzero-frequency contribution still contains the projection onto the selected residue. A generic residue-class second moment loses $\sqrt Q$, and the inner coefficients change with $q$. [Short-interval polynomial-phase estimate, Corollary 1.3](https://arxiv.org/html/2204.03754)

If $V=X/P\le X^{1/2-\varepsilon}$ in a fixed-power dyad, the entire bilinear expression with $\Lambda(\ell)$ replaced by $1$ is $O_A(XL^{-A})$. Brun-expand the target roughness condition and apply weighted single-point Möbius–BV to moduli $\le 2V X^{o(1)}$. Prime powers are negligible when reducing the genuine prime contribution to $\Lambda$. The remaining expression has weight $\Lambda(\ell)-1$ and a signed target. [Weighted Möbius–BV](https://arxiv.org/html/2611.28392v1#S5)

### Two method obstructions

1. **One birth and $2R-1$ returns.** In a single bank choose distinct $a,b$ and a shared product $d$. Take primitive relative positions $w=(1,0)$ and $w'=(j_0,d(b-a))$ within the allowed geometry. From $(w,bd,\varnothing)$, give birth to $a$ and store the line of $b$ at $w$. Alternate between $(w',ad,\{b\})$ and $(w,bd,\{a\})$, always storing the departing line. The last step returns $b$ and kills $a$, leaving empty memory at $w$. The raw determinant is exact at every step. For a fixed new prime $a$, the sole birth factor beyond the repeated transition weights is $1/(a+1)$. Summing free births and the initial prime data in supported dyads gives a contribution $\gg L^{-C}(c/(J+1))^{2R}$ to the integrated **absolute rooted moment** for a supported shared-product dyad. This invalidates a repeated birth charge in absolute path counting. The signed rooted moment can still have cross-path cancellation. [State geometry and the rooted moment](https://arxiv.org/html/2611.28392v1#S11)
2. **Unsigned interval BV does not transfer to signed weights.** Along an arithmetic progression indexed by $j$, the two nonnegative weights $1+(-1)^j$ and $1-(-1)^j$ each differ from $1$ by $O(1)$ on every subinterval. Testing against $(-1)^j$ gives discrepancies of opposite sign and full progression length. Therefore an unsigned interval-discrepancy estimate supplies no direct bound for the exchange that retains $f_y(2v\ell+1)$.

## 5. Three Concrete Next-Stage Open Interfaces

1. **Track C — prime weight discrepancy.** For fixed-power $PV\asymp X$ and $V\le X^{1/2-\varepsilon}$, prove uniformly
   $$
   \left|\sum_{\ell\asymp P}(\Lambda(\ell)-1)
       \sum_{v\asymp V} f_y(v)f_y(2\ell v+1)\mathbf1_{\ell v\in I}\right|
   \ll XL^{-2b-d},\qquad d>1-2b .
   $$
   A fixed positive exponent-width band then contributes $o(X)$ to the extraction numerator after summing its dyads. A separate estimate is needed for the other exceptional patterns in the full ordinary problem.
2. **Track B — low-modulus supply.** Find a fixed $\vartheta<5/8$ and a positive proportion of primes $p\in(X/2,X]$ with
   $$
   P^+(p+1)P^+(p+2)\ge X^{2-\vartheta}
   $$
   and with the desired right cofactor range and left semiprime tag. This would supply low-modulus endpoints. A further cell-wise estimate of $\sum(C-|S|)\gg\pi(X)$ under the two true prime conditions would certify both signs at positive proportion.
3. **Track A — cofactor minor-arc energy.** In a fixed-power box with $0<\gamma<0.23$, establish
   $$
   \int_{(\mathbb R/\mathbb Z)\setminus\mathfrak M_k}|\widehat U(\xi)|^2\,d\xi
   \ll_A XYL^{-A}
   $$
   with the actual Vaughan and bank weights. An arithmetic alternative at the same scale is the divisor-weighted correlation with $h=b-a$ and progression modulus $abD$ left coupled. A uniform single-frequency upper bound alone leaves the energy target open.

**Reproduction.** From [`scripts/route_q/archive_w4/`](../scripts/route_q/archive_w4/), with Python 3.10 or later and NetworkX available, run `python -B verify_archive_w4.py`. The entry point verifies the stored prime-path certificates and reruns the four graph and cell audits in sequence.
