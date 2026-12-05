# Quantitative Reflected Chowla

KenRui Lin · Guangzhou, China · [longinuslkr@gmail.com](mailto:longinuslkr@gmail.com)

**Abstract.** We prove logarithmic power savings for the Liouville and Möbius functions in additive reflections at each prescribed integer total. The saving is any fixed exponent below one for the two pure convolutions, the mixed convolution and fixed affine reflections. On reflected primes, both functions save any fixed exponent below one half relative to the prime density, for both odd and even totals. The analytic zero input is the independently kernel-checked zero-free half-plane for Dirichlet $L$-functions to the right of $7/8$. We reconstruct the determinant moment on the index-$N$ reflection lattice, including short boxes and nonrough second coefficients. A root-average estimate weighted by active-line probabilities permits the full strict-interior range of the prime windows. We give the resulting quantitative equidistribution of the four Liouville sign patterns. The Lean component certifies finite interfaces and an assembly from explicit analytic inputs.

## 1. Introduction and statements

Write $L=\log N$, $e(t)=\exp(2\pi it)$, and $e_q(t)=e(t/q)$. For arithmetic functions we use $*$ only for Dirichlet convolution. Write $C_{f,g}(N)=\sum_{1\le n<N} f(n)g(N-n)$ for the additive reflection. The Liouville function is $\lambda(n)=(-1)^{\Omega(n)}$ and $\mu$ is the Möbius function. All logarithms are natural. A constant in an $O$ or $\ll$ estimate can depend on the indicated fixed parameters. Every assertion in $N$ is pointwise.

**Theorem 1 (Reflected convolutions).** Let $a\ge1$ be a fixed integer and $0<c<1$ be fixed. For every integer $N\ge3$,
$$
\begin{aligned}
&|C_{\lambda,\lambda}(N)|+|C_{\mu,\mu}(N)|+|C_{\lambda,\mu}(N)|\\
&\quad+\left|\sum_{1\le n<N/a}\lambda(n)\lambda(N-an)\right|
 \ll_{a,c} N(\log N)^{-c}.
\end{aligned}
$$

**Theorem 2 (Reflected primes).** For every fixed $0<c<1/2$ and every sufficiently large integer $N$, of either parity,
$$
\left|\sum_{p<N}\lambda(N-p)\right|+
\left|\sum_{p<N}\mu(N-p)\right|\ll_c N(\log N)^{-1-c}.
$$

**Theorem 3 (Corrádi–Kátai sign patterns).** For each fixed $0<c<1$, every integer $N\ge3$, and all $\sigma,\tau\in\{-1,1\}$,
$$
\#\{1\le n<N:(\lambda(n),\lambda(N-n))=(\sigma,\tau)\}
=\frac{N-1}{4}+O_c\bigl(N(\log N)^{-c}\bigr).
$$
The bibliographic date of the Corrádi–Kátai reference is 1969 [1][p29-CK]. For direct background on Theorems 1 and 3, De Koninck, Germán and Kátai [13][p29-DGK] obtained conditional bounds on $C_{\lambda,\lambda}(N)$ under the existence of Siegel zeros; Mangerel [14][p29-Mangerel24a] proved strict non-extremality $|C_{\lambda,\lambda}(N)|<N-1$ for $N\ge11$, and under GRH obtained quantitative lower bounds on all four binary sign patterns for sufficiently large prime totals [15][p29-Mangerel24b] (Proposition 1.4); Krishnamoorthy [18][p29-Krishnamoorthy] (Theorem 2) proved unconditional cancellation $C_{\lambda,\lambda}(N)=o(N)$ for almost all totals $N$, showing $\#\{N\le X:|C_{\lambda,\lambda}(N)|>\delta N\}\ll_A \delta^{-2}X(\log X)^{-A}$ for every fixed $A,\delta>0$; Pouly [16][p29-PoulySign] (Theorem 1.1) established unconditional quantitative lower bounds $\gg_\varepsilon N^{1-\varepsilon}$ for each of the four sign patterns at every sufficiently large integer total; and Meng [17][p29-Meng] proved unconditional occurrence of all four sign patterns for every integer $N\ge11$. The present contribution is pointwise quantitative $1/4$ equidistribution with inverse-logarithmic error $O_c(N(\log N)^{-c})$ for every total $N\ge3$ using only the $\Re s>7/8$ zero-free half-plane.

The only zero input used below is the statement that $L(s,\chi)\ne0$ when $\Re s>7/8$, for every Dirichlet character of every positive modulus, with the principal pole at $1$ excluded [3][p29-QRH] · [4][p29-QRHLean] · [5][p29-Comparator]. The fixed-shift trace proof of [2][p29-PD] supplies the architecture. The change of ambient lattice, small-box root count, edge estimates, memory assembly and growing-window truncation are treated at the moving reflection. Bibliographic comparisons in Lemma L7 do not enter as estimates. The convolution endpoint $c=1$ and the prime endpoint $c=1/2$ are not attained by the present method, and numerical values of the implied constants and starting thresholds are not made explicit here.

## 2. Analytic consequences of the zero input

Uniformly for characters modulo $q\le N^C$ and $|t|\le N^C$, one has $|1/L(\sigma+it,\chi)|\ll_{C,\varepsilon} N^\varepsilon$ for $0.90\le\sigma\le2$ and every fixed $\varepsilon>0$, interpreted by continuation at a principal pole. To see this, take the analytic logarithm of $F=L(s,\chi)$, using $F=(s-1)L(s,\chi)/(s+1)$ in the principal case. Choose the branch by absolute convergence on the right. Periodic summation of the character, with the pole removed in the principal case, gives polynomial growth on $\sigma\ge .88$. Borel–Carathéodory on disks centred at $2+it$ then gives $|\log F|\ll\log(q(3+|t|))$ on $\sigma=.89$. On $\sigma=2$ the logarithm is bounded. Apply three lines to $\log F(s)$ with a Gaussian centred at height $t$. The exponent on the logarithm at $\sigma=.90$ is $110/111$, whence the assertion. For a principal character, the factor $(s-1)/(s+1)$ in $1/L$ has modulus at most one in this strip.

The Dirichlet series for $\mu\chi$ and $\lambda\chi$ are $1/L(s,\chi)$ and $L(2s,\chi^2)/L(s,\chi)$ respectively. The second numerator is absolutely bounded on this strip. Truncated Perron at height $N^3$, applied at half-integer endpoints and shifted to $.90$, therefore gives
$$
\sum_{n\le x} f(n)\chi(n)\ll x^{.90}N^{o(1)},
\qquad 1\le x\le 4N,\quad f\in\{\mu,\lambda\}.
$$
Indeed the vertical integral contributes at most $x^{.90}N^{o(1)}\log N$, and the horizontal integrals and the half-integer truncation error are $O(N^{-1+o(1)})$ for coefficients bounded by one. Trivial estimation handles bounded $x$. In a class $b\bmod q$ put $d=(b,q)$ and write $n=dw$. The resulting class is a unit class modulo $q/d$. For $\lambda$ the extra factor is $\lambda(d)$; for $\mu$ it is $\mu(d)\mathbf1_{(w,d)=1}$. Combining the latter with the principal character modulo $d$ retains a modulus dividing $q$. Character orthogonality now gives the same bound on every progression, including nonreduced ones.

On $\sigma\ge15/16$, the log derivative with the principal pole subtracted is $O(\log(q(3+|t|)))$ in bounded real strips. The local log-derivative formula has no zero terms within distance $1/32$ there. Smooth Mellin inversion of $-L'/L$ and subtraction of higher prime powers give the following estimate for a prime dyad $p\asymp P$. For a smooth weight $w$ of bounded support in $[1/2,3]$, with derivatives bounded by fixed powers of $L$, and polynomially bounded twist height $v$,
$$
\frac1P\sum_p\chi(p)w(p/P)p^{iv}=
\mathbf1_{\chi=1}P^{iv}\int\frac{w(u)u^{iv}}{\log(Pu)}\,du
+O(P^{-1/16}L^{C_w}).
$$
The same contour applies after shifting the height by $v$. Mellin decay absorbs the tail and all fixed logarithmic costs. In bank sums with weight $1/p$ one smooths dyadic endpoints in strips of fixed inverse-logarithmic relative width. The mass of each strip is at most $O(L^{-B}+1/P)$ by counting integers, with $B$ chosen after the target precision. The energy estimate below allows this bound before summing characters. Deleting primes dividing $N$ costs $O(L/P_{\min})$ in harmonic mass. This is Lemma 3.10 of [6][p29-Aquila], with the contour and its zero input specified here.

## 3. The reflected major arcs

Fix a positive number $K$ of disjoint active banks and a smooth dyadic partition $\eta(b/Y)$ for the product $b$ of one prime from each bank. Normalize each chosen prime by its bank reciprocal mass $V_i$. The bilinear coefficients are on $m\asymp M$, $n\asymp R$, with $X=MR\ll N$, and coprime to $N$. The first coefficient is $\mu R_z$ or $\lambda R_z$ restricted to a subinterval. The second is bounded by $L^C$. Here $R_z(n)=\mathbf1_{P^-(n)>z}$ and $z=e^{L^\gamma}$ with $\gamma>\beta$. The second coefficient can have small prime factors.

On a major arc $\theta=h/q+w/Y$ with $q\le L^{A_0}$ and $|w|\le2L^{A_0}$, write $q=q_0q_1$, with the prime divisors of $q_0$ dividing $N$ and $(q_1,N)=1$. Put $Q=Nq_0$, $x=bmn$, $y=ars$ for the two sides of a square, where we denote the two copies of the first factor by $m,r\asymp M$ and the two copies of the second factor by $n,s\asymp R$, using $(m,n)$ and $(r,s)$ as the two factor pairs. The congruence $N\mid x-y$ with the $q_0$ phase has the identity
$$
\begin{aligned}
&\mathbf1_{N\mid x-y}e_{Nq_0}(u(x-y))\\
&=\frac1{\varphi(Q)}\sum_{\chi\bmod Q}\overline{\chi(x)}\chi(y)
 \sum_{j\bmod q_0}\chi(1+Nj)e_{q_0}(ujy).
\end{aligned}
$$
Orthogonality selects $x\equiv y(1+Nj)\bmod Q$ and exactly one $j$ if $N\mid x-y$. Expand the inner sum as a function of the unit $y\bmod q_0$. Its character coefficients may depend on $\chi$ and are bounded by $q_0$. On the $q_1$ part, use the inverse of $N$ modulo $q_1$ and expand the additive phase on the units $bm$ and $ar$. For arbitrary $n$ the coefficient on the first side is
$$
\Omega_\psi(n)=\frac1{\varphi(q_1)}\sum_{t\bmod q_1}^{*}
  e_{q_1}(cnt)\overline{\psi(t)},\qquad
e_{q_1}(cnbm)=\sum_{\psi\bmod q_1}\Omega_\psi(n)\psi(bm).
$$
Thus $|\Omega_\psi(n)|\le1$ even on nonunits. The phases on the bank products themselves expand as functions of units modulo $q$.

The smooth kernel in the scaled six variables can now be separated by Mellin inversion. Derivatives of the kernel on a compact enlargement of the dyads cost fixed powers of $L$, because its determinant argument has scale $X/N=O(1)$ and $|w|\ll L^{A_0}$. Truncate the Mellin heights at a sufficiently large fixed power of $L$; repeated integration by parts makes the discarded mass arbitrarily small. For each fixed set of twists and heights the six sums separate into two triples. Use Cauchy in $\chi$ after bounding the coefficients of the $q_0$ expansion. With normalizations $1/Y,1/M,1/R$, each triple is bounded by the energy
$$
\frac{X}{\varphi(Q)}\sum_{\chi\bmod Q}|B_\chi M_\chi R_\chi|^2.
$$
The prefactor comes from $(XY)^2$ times the arc length $O(L^{3A_0}/Y)$ and the character normalization; the remaining scale is $XY$. On dropping $B_\chi$, the coefficients of the product of the other two Dirichlet polynomials are independent of $\chi$ and have second moment $\ll XL^{O(1)}$, since they are bounded by $L^C\tau(n)$. Orthogonality groups them in residue classes modulo $Q$, with $O(1+X/Q)$ terms per class. The resulting normalized energy is $\ll L^{O(1)}(1+X/\varphi(Q))\ll L^{O(1)}$. This estimate is pointwise in the heights, so it also pays for strips and Mellin tails.

Separate the bank product once more by Mellin inversion. One active bank then gives the harmonic prime sum for $\chi$ times a fixed bank twist; all other banks have bounded harmonic mass. For a fixed twist at most one $\chi$ gives a principal bank character. Otherwise the bank estimate gives $e^{-L^\alpha/16}$ times a fixed logarithmic power and controllable strip errors. For the exceptional $\chi$, expand the roughness of the first coefficient by upper and lower Bonferroni polynomials of order $j=O_A(\log L)$. The error before partial summation is at most
$$
M\frac{(\sum_{p\le z}1/p)^{j+1}}{(j+1)!}+z^{j+1}.
$$
Each retained divisor is $N^{o(1)}$. After extracting it, use the progression proof in Section 2, with the additional principal character for Möbius. Partial summation for the twist has polylogarithmic cost. The normalized first factor is $O_A(L^{-A})$ because $M\ge N^\delta$. The other factors and $X/\varphi(Q)$ have at most logarithmic costs. After summing arcs and twists the reflected major-arc square is $O_A(XYL^{-A})$. This proof uses the reflection congruence itself, including when $X$ is smaller than $N$ by a fixed power of $L$.

## The reflected determinant estimate

We write $e(t)=e^{2\pi it}$ and $L=\log N$. The notation $N^{o(1)}$
in this section is uniform in the boxes and the locations of the active
windows after their exponents and the number of windows have been fixed.
We use $q_*$ for a fixed damping parameter in $(0,1)$ and reserve $q$
for integer moduli.

### (L1) The tilted trace on shortened boxes

Fix $\delta,D_0,C>0$. Suppose $M,R\ge N^\delta$ and
$NL^{-D_0}\ll X=MR\ll N$. Let $\mathcal P_i$ for $1\le i\le K$ consist
of the primes in $(e^{s_i},e^{2s_i}]$ after deleting primes dividing $N$.
Assume $L^\alpha\le s_1$, $s_{i+1}\ge 8s_i$, $2s_K\ll L^\beta$ and
$0<\alpha<\beta<\gamma<1$. Put
$V_i=\sum_{p\in\mathcal P_i}p^{-1}$, $V_*=\prod_i V_i$, and
$\pi_i(p)=(pV_i)^{-1}$. Mertens' estimate gives $V_i\asymp1$
uniformly, since primes dividing $N$ remove at most $Le^{-L^\alpha}$.
Write $z_* = \exp(L^\gamma)$. Let $\alpha_m,\beta_n$ be supported on
units modulo $N$ in $[M,2M],[R,2R]$ respectively, with both bounds
$L^C$. Only $\alpha_m$ is required to be supported on $z_*$-rough
integers. The symbols $a,b$ below denote products of one prime from each
window. Let $\eta$ be a fixed real smooth weight supported on $[1,4]$, and
let $\psi$ be real and smooth, compactly supported and equal to one on
$[-4,4]$. For a dyadic $Y$ meeting the product support, put
$$
\begin{aligned}
Q_Y^{\rm sgn}
  &=V_*^{-2}\sum_{h\ne0}\left|\sum_{mn=N-ah}
          \eta(a/Y)\alpha_m\beta_n\right|^2,\\
\mathfrak M&=\bigcup_{\substack{q\le L^{A_0}\\(b_0,q)=1}}
 \left\{\theta\in\mathbb R/\mathbb Z:
                  |\theta-b_0/q|\le 2L^{A_0}/Y\right\},\\
\mathcal H(t;a,b)&=\psi(t/Y)\int_{\mathfrak M}
                                      e(\theta(t-b+a))\,d\theta.
\end{aligned}
$$
The sum in the square is over $a,m,n$. Define $Q_Y^{\rm maj}$ by
expanding the square and replacing the equality of the two cofactors by
the kernel $\mathcal H(t;a,b)$ on $t=(bmn-ars)/N\in\mathbb Z$,
with no restrictions connecting the two prime products. Then, for every
$A>0$, first $A_0$ and then $K$ can be chosen so that
$$
|Q_Y^{\rm sgn}-Q_Y^{\rm maj}|\ll_A XYL^{-A}.
\tag{L1.1}
$$
The choices may depend on the fixed exponent parameters and on
$\delta,D_0,C$ and the cutoffs. They are independent of $N$, of the
positions of the windows, and of the coefficient sequences. In
particular Cauchy--Schwarz bounds a sum of the form
$$
V_*^{-1}\sum_{h>0}F(h)\sum_{mn=N-ah}
                   \eta(a/Y)\alpha_m\beta_n,
\qquad |F(h)|\le1,
$$
by $O((NQ_Y^{\rm sgn}/Y)^{1/2})$. There are $O(N/Y)$ possible
positive $h$ even if $X\ll N$. When the major term is also
$O_A(XYL^{-A})$, this yields $O_A(\sqrt{NX}L^{-A/2})$.

We prove (L1.1) with the reductions in (L2) and (L3), the root
replacement in (L4), and the operator bounds in (L7). The fixed-shift
moment proposition is not used. Instead we establish its analog for
the reflected lattice and then use positivity to return to the original
endpoints. The class-lattice coordinates and the shape of the trace
are those of [6][p29-Aquila], (25)--(26).

#### Physical states and the root basis

Let $J=\lfloor L^\jmath\rfloor$, $m_0=J+1$ and
$\ell=2R_0=2\lceil L^\rho/2\rceil$. The exponents obey
$$
\beta+\jmath<\rho<1-\beta-\jmath,\qquad \jmath>0.
\tag{L1.2}
$$
An auxiliary list has $J$ primes per window. Fix its product range
$[d_0,2d_0)$ and put $H=d_0Y$, $U_1=HM$ and $U_2=R$. The ambient
position box is $[U_1,16U_1]\times[U_2,2U_2]$. The shortened-box
hypotheses give
$$
\begin{gathered}
N^\delta\le \min(U_1,U_2),\qquad \log H\ll_K L^{\beta+\jmath},\\
1\ll HL^{-D_0}\ll U_1U_2/N=HX/N\ll H=N^{o(1)}.
\end{gathered}
\tag{L1.3}
$$
The lower bound tends to infinity because $Y\ge e^{cL^\alpha}$.

A class $\mathcal C$ is the orbit of a unimodular pair modulo $N$
under multiplication by units. For a representative $(u_0,v_0)$ put
$$
\Lambda_{\mathcal C}
 =\{(x,y)\in\mathbb Z^2:u_0y-v_0x=0\pmod N\}.
$$
The functional $(x,y)\mapsto u_0y-v_0x$ surjects onto
$\mathbb Z/N\mathbb Z$, so the lattice has index $N$. An ambient
primitive point belongs to exactly one such lattice.
Indeed a unimodular pair extends to a determinant-one basis modulo
$N$, in which the congruence defining membership requires the second
coordinate of the point to vanish. The first coordinate must then
be a unit. We use the disjoint union of the lattice state spaces and
retain lattice-primitive points as intermediate positions. An
ambient-nonprimitive point can occur in several classes and each copy
is a separate state.

For an ambient primitive root $P=(u,v)$ choose $0\le c<u$ and $d$
with $ud-vc=1$. Put $f=\lfloor-Nc/u\rfloor$ and
$\vartheta=\{-Nc/u\}$. The columns of
$$
G=\begin{pmatrix}u&Nc+uf\\ v&Nd+vf\end{pmatrix}
 =\begin{pmatrix}u&-u\vartheta\\
                  v&-v\vartheta+N/u\end{pmatrix}
\tag{L1.4}
$$
form an integer basis of $\Lambda_{[P]}$, since the column
determinant is $N$.
For $w=(w_1,w_2)$ write $\tau(w)=w_1-\vartheta w_2$. The box becomes
$$
\begin{aligned}
(u/U_1)\tau(w)&\in[1,16],\\
(v/U_2)\tau(w)+\frac{Nw_2}{(u/U_1)U_1U_2}&\in[1,2].
\end{aligned}
\tag{L1.5}
$$
In particular $\tau(w)\asymp1$ and $|w|\ll U_1U_2/N\ll H$.
The determinant of physical columns is $N\det(w,w')$.
For $p\nmid N$, the first row of $G$ is nonzero modulo $p$ and
the divisibility test $p\mid(Gw)_1$ is exactly $[w]_p=\mathfrak l_p$,
where $\mathfrak l_p$ is that row's kernel line. The first row also
gives the position parameter $r_w=\tau(w^*)/\tau(w)\pmod1$, where
$w^*$ is any integer completion with $\det(w,w^*)=1$. This is
well defined by changing $w^*$ by a multiple of $w$. At the root
$r_{(1,0)}=-\vartheta\pmod1$.

#### Transition and trace

A state in one class has a lattice-primitive position and an ordered
list of $m_0$ distinct primes per window dividing its first physical
coordinate. Its measure on each state is $V_*^{-m_0}$.
The orthogonal projection $\mathcal S$ averages the slot permutations
in each window. In the row rule before symmetrization the first $J$
slots are copied, with product $D\in[d_0,2d_0)$. Let $b$ be the product
of the remaining source slots, and $a$ that of the remaining target
slots. The target slots have measure $V_*^{-1}$ times counting measure.
The unshared source and target labels are disjoint from each other and
from all shared labels. This exclusion is maintained even when we
later permit equal values at distinct birth addresses. Thus
$\det(w,w')$ is a multiple of $D$, since the points have the same
line at every prime of $D$. Set $t=\det(w,w')/D$. The edge multiplier
is
$$
\begin{aligned}
&\frac{d_0}{D}\eta(a/Y)\eta(b/Y)
       \bigl(\psi(t/Y)\mathbf1_{t=b-a}-\mathcal H(t;a,b)\bigr)\\
&\qquad\cdot
q_*^{(\omega_{\mathcal P}(P_1)-Km_0)/2
       +(\omega_{\mathcal P}(Q_1)-Km_0)/2}.
\end{aligned}
\tag{L1.6}
$$
Here $P=Gw,Q=Gw'$ and $\omega_{\mathcal P}$ counts the distinct
window primes. Since $a,b\in[Y,4Y]$, the exact part is unchanged by
$\psi$. The adjoint reverses the rule and conjugates the multiplier,
as the joint list weight is $V_*^{-(m_0+1)}$ in either orientation.

We retain the following two good-position conditions for each source
list, formulated uniformly over all admissible omitted products $D$
belonging to the product dyad:

1. For every omitted product $D$ belonging to the product dyad, no
   $1\le j\le Y^{1/5}$ has $\|jDr_w\|\le Y^{-7/10}$.
2. For every nonempty set $I$ of windows, let $i_*=\max I$, and sample
   one label in each window outside $I$ with law $\pi_i$, with product
   $F$. Apart from draws of $F$ of probability at most $e^{-s_{i_*}/4}$,
   the phases $DZF r_w\pmod1$ have pairwise distance greater than
   $100e^{-s_{i_*}}$ simultaneously for all distinct integers
   $DZ\ne D'Z'$, where $D,D'$ range independently over all omitted
   products belonging to the product dyad (from any two omission schemes
   of the source list) and $Z,Z'$ range over products of one label from
   each window of $I\setminus\{i_*\}$.

Write $\mathcal G$ for the good projection and $\mathcal A$ for the
operator in (L1.6) compressed by $\mathcal G\mathcal S$ on both
ends. For a root $P$, let $u_P$ be the vector which is one on all
physical states at $P$ and zero elsewhere. It is not divided by its
norm. We show that for any prescribed fixed $E_0>0$, taking $A_0$
and then $K$ sufficiently large yields
$$
\sum_{P\ \text{ambient primitive root}}
  \langle u_P,(\mathcal A\mathcal A^*)^{R_0}u_P\rangle
 \ll U_1U_2 L^{-E_0\ell}.
\tag{L1.7}
$$
The sum is over the parity classes specified in (L2). In particular
the parity restriction is on the roots, with no restriction on the
intermediate positions beyond their original state-space conditions.
Expansion of the trace returns the position to $P$, allowing the final
list to differ from the initial one. The root basis (L1.4) sets the two
boundary positions to $(1,0)$. Section (L4) replaces the physical root
average by the product of independent line averages and a bounded
continuous average over $u/U_1,v/U_2,\vartheta$. Section (L7) bounds
the resulting path sum by $O(L^{-E_0\ell})$ at each fixed continuous
root. These two results, proved below, imply (L1.7).

#### Returning from the trace to the endpoint pairing

In each class partition positions by physical slope in intervals of
length $NH/U_1^2$. Formula (L1.6) couples only a bounded number of
neighboring intervals, since $|\det(P,Q)|\ll NH$. In any one interval
there are $O(H)$ lattice-primitive positions: fix a primitive lattice
pivot in the interval, then the determinant divided by $N$ with that
pivot has $O(H)$ possible integer values. For each such value the points
lie on an integer translate of the pivot line in this lattice and
their first coordinates permit $O(1)$ choices. In particular there
are $O(H)$ ambient primitive roots in each interval.

Let $f,g$ be bounded endpoint vectors whose entries are constant
on the lists at a position and supported on ambient primitive roots.
For a block let $d_j$ be the sum of the diagonal test quantities
in (L1.7). Positivity of $(\mathcal A\mathcal A^*)^{R_0}$ implies
that its matrix of pairings on the $u_P$ in that block has operator
norm at most $d_j$ in the unweighted coefficient space. Thus the
quadratic form on the restriction of $f$ to the block is bounded
by $O(H\|f\|_\infty^2 d_j)$. Spectral Hölder and then ordinary
Hölder over blocks yield
$$
|\langle f,\mathcal A g\rangle|
 \ll \|g\|\|f\|^{1-1/R_0}
 \left(H\|f\|_\infty^2\sum_jd_j\right)^{1/(2R_0)}.
\tag{L1.8}
$$
The bounded block overlap is absorbed in the implied constant.
For the endpoint vectors in (L3), $\|f\|,\|g\|\ll
(U_1U_2)^{1/2}L^{2C}$ and $\|f\|_\infty,\|g\|_\infty\le L^{2C}$.
The ratio $H^{1/(2R_0)}$ is bounded by (L1.2). Consequently (L1.8)
is $O(U_1U_2L^{-E_0+4C})$. We pay only for the trace of the full
operator and do not compare moments of block-compressed operators.

### (L2) Root counting and parity

For the odd--odd root class, Aquila [6][p29-Aquila] (Lemma 3.14, (22)--(23), and Section 3.8, including its use of the odd--odd root count at odd $N$) already establishes the same main-term density, the shifted frequency $h-2Nh'$, the Ramanujan-sum averaging, the coordinate-interchange reduction, and the independence of the projective lines. Here we extend the count to any prescribed residue matrix $g_0\in\operatorname{SL}_2(\mathbb Z/q\mathbb Z)$ and residue $f_0\bmod S$ uniformly for $\log S=o(L)$, and at odd totals $N$ include the second root class with first column $(1,0)\bmod 2$ alongside $(1,1)\bmod 2$.

Let $S$ be an odd squarefree integer coprime to $N$ with
$\log S=o(L)$, and put $q=2S$. For any prescribed
$g_0\in\operatorname{SL}_2(\mathbb Z/q\mathbb Z)$ and $f_0\bmod S$,
the number of roots with
$$
\begin{gathered}
\begin{pmatrix}u&c\\v&d\end{pmatrix}\equiv g_0\pmod q,\qquad
f\equiv f_0\pmod S,\\
(u/U_1,v/U_2,\vartheta)\in I_1\times I_2\times I_3
\end{gathered}
$$
equals
$$
 \frac{U_1U_2 |I_1| |I_2| |I_3|}
      {\zeta(2)|\operatorname{SL}_2(\mathbb Z/q\mathbb Z)|S}
   +O(U_1U_2N^{-c_\delta}).
\tag{L2.1}
$$
The error is additive, even for boxes of small volume. This holds
for the ranges in (L1.3) and both parities of $N$.

Here is the count. First take $U_1\le U_2$ and fix
$u\equiv u_0\pmod q$. With $c_0,v_0,d_0'$ the prescribed
remaining entries, compatible pairs modulo $uq$ satisfy
$$
c\equiv c_0\pmod q,\quad v\equiv v_0\pmod q,\quad
cv\equiv ud_0'-1\pmod{uq}.
$$
They number $u\prod_{p\mid u,p\nmid q}(1-1/p)$. Indeed $c$ must
be a unit modulo $u$. Its condition modulo $q$ already makes it a
unit at all primes common to $q,u$. For each choice of $c$, writing
$v=v_0+qj$ gives a congruence determining $j\bmod u$. On the modulus
$uq_1$, where $q_1=(u,q)$, this graph is an inverse graph with
product $a'=ud_0'-1$ a unit. Modulo $q_2=q/q_1$ both entries
are prescribed. Write $\xi=q_2^{-1}\bmod uq_1$. The Fourier sum
at $(a,b)$ on this graph is, up to a unit complex scalar,
$$
\begin{gathered}
 q_1^{-1}\sum_{j\bmod q_1}e(-jc_0/q_1)
                K_{uq_1}(\xi a+ju,\xi b a'),\\
 K_m(A,B)=\sum_{y\bmod m}^{*}e((Ay+By^{-1})/m).
\end{gathered}
\tag{L2.2}
$$
This is additive orthogonality for $c\equiv c_0\pmod{q_1}$;
the product congruence supplies the prescribed $v$ automatically
at these primes. The inverse-graph argument originates in
[2][p29-PD], (3.24)--(3.29).

For completeness,
$|K_m(A,B)|\ll m^{3/4+o(1)}(A,B,m)^{1/4}$ follows from
the fourth moment. Orthogonality counts unit quadruples
$y_1,y_2,z_1,z_2$ with the same sum and inverse sum on both
sides. Eliminate $z_2$. The remaining divisibility is
$m\mid(y_1+y_2)(z_1-y_1)(z_1-y_2)$. The three linear forms
have determinant of absolute value two and their map has kernel
of size at most two modulo $m$. Distributing the factors of $m$
among three divisibilities bounds the quadruple count by
$2m^2\tau_3(m)$. The Fourier fourth moment is $m^2$ times the count.
The Kloosterman value is constant on a unit-rescaling orbit of
size $\varphi(m/(A,B,m))$, which proves the bound. At $B=0$ the
Ramanujan sum satisfies $|K_m(A,0)|\le(A,m)$, by its prime-power
formula.

For fixed $u$, use the three circle coordinates
$c/(uq),v/(uq),-2Nc/(uq)$. The first lies in $[0,1/q)$, the
second is prescribed by the $v$ interval, and the third lies in
$(f_0+I_3)/S\pmod1$. Split the $v$ interval into periods of
length $uq$, including its incomplete periods. Approximate the
three interval indicators above and below by smoothing at width
$u^{-1/1000}$ and retain frequencies $|h|,|b|,|h'|\le u^{1/100}$.
For example, convolution with a smooth probability bump after
enlarging or contracting the intervals by twice its support
sandwiches the indicators. Its zeroth coefficients differ from
the interval lengths by $O(u^{-1/1000})$. Integration by parts
thirty times bounds the product Fourier tail by $O(u^{-1/10})$:
in the large frequency coordinate its sum is
$O(u^{30/1000}u^{-29/100})$, and the other two coordinate sums
cost $O(u^{2/1000})$. The Fourier frequency $a$ for (L2.2) is
$h-2Nh'$. For $b\ne0$ we have $(a,b,u)\le |b|$, so summing
the retained frequencies and then the periods costs a fixed power
saving over $U_1U_2$, even after $q^{O(1)}$ losses. For $b=0$
and a nonzero retained pair $(h,h')$, $a\ne0$ since $|h|<N$.
The Ramanujan bound is $O(q_1(a,u))$. Sum over $u$ first, using
$$
\sum_{u\asymp U_1}(a,u)
 =\sum_{d\mid a}\varphi(d)\#\{u\asymp U_1:d\mid u\}
 \ll U_1\tau(|a|).
$$
The divisor bound is subpower because $|a|\le N^{O(1)}$.
The period factors and the $O(U_1^{2/100})$ possible frequency
pairs then leave a fixed power saving. Neither step assumes
$(u,N)=1$.

The zero frequency for a fixed $u$ is
$U_2|I_2||I_3|/(q^2 S)$ times the indicated Euler factor.
Expand that factor as $\sum_{r\mid u,(r,q)=1}\mu(r)/r$ and
average in the $u$ progression. The main average factor is
$\sum_{(r,q)=1}\mu(r)/r^2=\zeta(2)^{-1}\prod_{p\mid q}
(1-p^{-2})^{-1}$ and the error is $O(\log(2U_1))$ on the
unnormalized progression sum. Since
$|\operatorname{SL}_2(\mathbb Z/q\mathbb Z)|=q^3
\prod_{p\mid q}(1-p^{-2})$, this gives (L2.1).

If $U_2<U_1$, interchange the coordinates and take the
determinant-one completion with columns $(v,u)$ and
$(v-d,u-c)$. The completion parameters are normalized since
$0<d<v$ for the ranges here. The sum of the two third circle
coordinates is $-N/S+N/(uvS)\pmod1$. The latter term and its
derivatives in the two normalized physical coordinates are bounded
by $O(N/(U_1U_2))=O(1)$. Divide those coordinates into rectangles of
side $N^{-c}$ for a small fixed $c$, and freeze this correction in
each rectangle, enlarging or contracting the circle interval by
$O(N^{-c})$. The accumulated count error still has a fixed power
saving. This transformation acts on the whole circle coordinate,
preserving the combined specification of $f\bmod S$ and $\vartheta$.

At an odd prime dividing $S$, for each fixed residue $f\bmod S$,
transforming the second column of the determinant-one matrix to $N$
times that column plus $f$ times the first column is a bijection
onto the matrices of determinant $N$. Its first row is uniform among nonzero rows and its kernel is
uniform among the $p+1$ projective lines. By CRT, these lines are
independent and independent of the continuous coordinates in
(L2.1). Modulo $2$ exactly two determinant-one completions exist
for each nonzero first column. For $(1,1)$ the second column is
$(1,0)$ or $(0,1)$, and for $(1,0)$ it is $(0,1)$ or $(1,1)$.
Since the mod-$2$ group has six elements, each of these first-column
classes has root density $1/(3\zeta(2))$. For even $N$, a physical
endpoint with unit coefficients belongs to the $(1,1)$ class.
For odd $N$, both classes with first coordinate odd must be summed,
with density $2/(3\zeta(2))$, because the second coefficient may
support even arguments. The endpoint pairing takes the union on both
sides, so edges between the two classes at odd $N$ are included.
The moment always retains the full intermediate state space. Modulo
$2$ supplies no memory label and no projective-line averaging.

### (L3) Endpoint deletions and the auxiliary-list normalization

Write $k=mn$, $k'=rs$, and $T=bk-ak'$. For disjoint marks,
the exact cofactor equation is $T=N(b-a)$. The converse uses
$(a,b)=1$, since reducing modulo $a$ and $b$ gives
$a\mid N-k$, $b\mid N-k'$, and the quotients agree. Neither
quotient is zero because $m,r>1$ are units modulo $N$.

For any fixed $a\asymp Y$ with $(a,N)=1$ we first record
$$
\sum_{\substack{k\asymp X\\k=N-ah\ \text{for some}\ h}}
                  \tau(k)^2\ll (X/Y)L^3.
\tag{L3.1}
$$
Indeed $\tau^2\le\tau_4$. In a four-factor decomposition of
$k\ll X$, remove a largest factor, leaving a divisor
$d\ll X^{3/4}$ with weight at most $4\tau_3(d)$. If $d\mid N-ah$,
then $(d,a)=1$, and $h$ belongs to one class modulo $d$ in an
interval of length $O(X/Y)$. Summing $O(X/(Yd)+1)$ weighted by
$\tau_3(d)$ gives $O((X/Y)L^3+X^{3/4}L^2)$, with the second
term absorbed since $Y=N^{o(1)}$ and $X\gg NL^{-D_0}$.
For a fixed pair $a,b$, the comparison relation $N\mid bk-ak'$
has bounded degree in each coordinate: the other coordinate is
one residue class modulo $N$ in an interval of length $O(X)$.
The comparison kernel is $O(L^{3A_0}/Y)$. These facts and
Cauchy--Schwarz give absolute bounds $XYL^{O_C(1)}$ for the
exact part and $XYL^{O_{C,A_0}(1)}$ for the comparison part,
up to constants depending on $K$. The log exponents are independent
of $K$. For example each exact pair contributes at most
$(X/Y)L^{4C+3}$ by (L3.1), and a comparison pair, before its
kernel, contributes at most $XL^{4C+3}$. There are $O(Y^2)$
pairs and $V_*^{-2}=O_K(1)$.

First delete pairs of marks sharing a prime. At a fixed prime
$p$ at most $O(Y/p)$ possible mark products in $[Y,4Y]$ are
divisible by $p$, and factorization determines all labels. Thus
the cost after summing over $p$ has the additional factor
$\sum_{p\ge e^{L^\alpha}}p^{-2}$. Next delete $p\mid(b,s)$
and $p\mid(a,n)$. The exact edge for $p\mid(b,s)$ is impossible
since it would give $0=N(b-a)\bmod p$, whereas $p\nmid aN$.
For the comparison part at fixed $a,b,p$, bounded degree gives
$$
\sum_{\substack{k,k'\ll X\\N\mid bk-ak',\ p\mid k'}}
       \tau(k)\tau(k')
 \ll \left(\sum_{k\ll X}\tau(k)^2
             \sum_{j\ll X/p}\tau(pj)^2\right)^{1/2}
 \ll XL^3p^{-1/2}.
$$
Apply the same argument to $p\mid(a,n)$. There are at most $2K$
such primes for each pair of products. Both deletions cost
$O_A(XYL^{-A})$.

Sample an ordered auxiliary list in each window independently
with law $\pi_i(p)=(pV_i)^{-1}$. Disallow repeated auxiliary
labels, collisions with $a,b$, and collisions with $ns$. For
fixed $a,b,m,n,r,s$, the rejected probability is at most
$$
 O_K((J^2+JL)e^{-L^\alpha}).
\tag{L3.2}
$$
In fact a collision between two draws costs at most the largest
atom, and $ns$ has $O(L)$ distinct prime factors. This estimate is
already averaged over the auxiliary primes. Multiplying it by the
absolute square bounds permits restoration of the rejected draws
at cost $O_A(XYL^{-A})$ without a factor for the number of draws.

For a retained draw of product $D$, do the change of variables
$$
P=(Dbm,s),\qquad Q=(Dar,n),\qquad
\det(P,Q)=D(bmn-ars).
\tag{L3.3}
$$
Both endpoints are ambient primitive. If a prime divides both
coordinates of $P$, it does not divide $Db$ by the deletions,
so it divides $m$ and exceeds $z_*$. It is coprime to $N$ and
divides $T/N$. The support $|T/N|\ll Y<z_*$ leaves only $T=0$.
If $p_0\mid b$ and $T=0$, then $p_0\nmid ar$ and $p_0\mid s$,
contrary to the deletion. This argument also holds for $Q$.
The determinant congruence then puts the two endpoints in their
unique common class, as required for (L1.6).

Define $\overline{f(P)}=\alpha_m\overline{\beta_s}$ and
$g(Q)=\overline{\alpha_r}\beta_n$ on this support. More precisely,
an endpoint is allowed when the full prime part of its first
coordinate from these windows is squarefree with exactly $m_0$
primes per window, and when the coefficient obtained after its
removal is supported. Since the first coefficient is rough,
these values are constant on all admissible list orders, and the
physical damping in (L1.6) is one on the endpoints. If the
product of a fixed list is $c_0$, there are $O(U_1U_2/c_0)$
positions with $c_0\mid P_1$, since $c_0=N^{o(1)}\ll U_1$.
The sum of $c_0^{-1}$ against the list normalization is at most
$$
 \prod_i\left(V_i^{-1}\sum_{p\in\mathcal P_i}p^{-1}\right)^{m_0}
 =1.
$$
This proves the endpoint norm bounds used in (L1.8).

Temporarily omit the good projections. Both endpoint
symmetrizations disappear in the pairing, since the two vectors
are invariant under all slot permutations. The first $J$ slots
are the ordered auxiliary list and the last slot the unshared mark.
On division by $d_0$, the pairing weight reads
$$
 D^{-1}\prod_iV_i^{-(J+2)}
 =V_*^{-2}\prod_{i,j}(p_{i,j}V_i)^{-1}.
\tag{L3.4}
$$
As the auxiliary-product dyads are disjoint, every ordered sample
occurs once. The pairing after the factor $d_0^{-1}$ therefore
equals the exact-minus-comparison square with its retained
auxiliary sampling probabilities, by (L1.6) and (L3.3).

It remains to pay for the removed good projections. For a fixed
source list the first test fails on a set of ratios of measure
$\ll m_0^K Y^{-1/2}$. For the second test, the estimates below
give a bad-ratio measure $L^{O_K(1)}e^{-cL^\alpha}$ uniformly
in the source list. Apply the one-edge version of (L4) to the
absolute pairing with a bad source or target. There are $O(1)$
targets for each exact determinant, and the $O(Y)$ comparison
determinants cost $O(L^{3A_0}/Y)$ each. For each window the
probability-weighted sum of the union of the two lists is at
most $(\sum_{p\in\mathcal P_i}(V_i(p+1))^{-1})^{m_0+1}\le1$.
Discarding the coefficients except for their suprema and
discarding the damping gives a cost $O_A(U_1U_2L^{-A})$.
Reversal gives the same estimate for a bad target. This uses
only a root average with one edge, not a signed long-path estimate.

We can now apply (L1.8), divide by $d_0$, and sum over the
$O_K(L)$ auxiliary dyads, using $U_1U_2/d_0=XY$. Choose
$E_0>A+4C+2$. The error from restoring the deletions and the
auxiliary probabilities was bounded above before this last sum.
This proves (L1.1) once (L4) and (L7) are established.

### (L4) Weighted root replacement, uniformity and window width

Expand (L1.7) at a fixed auxiliary dyad. Each relative position
has size $O(H)$ by (L1.5), and using $O(\ell H)$ instead does
not affect the estimates. One may enumerate the positions, all
ordered lists and the permutations in the symmetrizations with
logarithmic cost
$$
 O_K\bigl(\ell\log(\ell H)+\ell m_0 L^\beta
                         +\ell m_0\log m_0\bigr).
\tag{L4.1}
$$
This crude count, together with log-power edge bounds, also
bounds the logarithm of the sum of absolute bare coefficients.
Once the list values and relative coordinates are fixed, the
edge factors depend on the root only through the listed box and
goodness indicators and the root divisibility tests.

Let $\mathcal A_0$ be the event that all active primes hit
their required lines at all their active visits. Keep the active
primes and their damping exactly. For every prime never active
on the path, its effect on the remaining damping is $1-X_p$
with $0\le X_p\le1$. In the independent-line model the $X_p$
are independent across primes and independent of $\mathcal A_0$.
Indeed a prime $p$ can affect the damping only by a hit at one
of the $\ell+1$ relative positions, each with probability
$1/(p+1)$. Thus $\sum_p\mathbb E X_p\le C_K(\ell+1)$.
Fix adjacent Bonferroni truncation orders with first omitted
degree $t_B\asymp\ell(\log L)^2$. The pointwise upper and lower
polynomials bracket the damping, and the expectation of their
difference, after imposing $\mathcal A_0$, is at most
$$
\Pr(\mathcal A_0)\frac{(C_K(\ell+1))^{t_B}}{t_B!}.
\tag{L4.2}
$$
Damping from active primes has absolute value at most one,
so it can be omitted in this error estimate.

To sum (L4.2) we keep the probability factor. For compatible
paths, each distinct prime contributes $(p+1)^{-1}$ precisely
once, at its first appearance. Incompatible paths have
$\Pr(\mathcal A_0)=0$. Bound the weighted absolute sum by
dropping compatibility after first appearances and dropping the
condition of final return. The normalized initial lists have
total harmonic mass at most one. At each edge an unshared label
appearing for the first time has total normalized mass at most
one. A label already seen has at most $O_K(m_0+\ell)$ choices,
with only $V_i^{-1}$ per choice. Omission and order choices are
probability averages. For fixed labels and current $w$, write
$w'=j w^*+h w$ with $j=\det(w,w')$. Its box implies
$|h+j\tau(w^*)/\tau(w)|\le 16$. The exact edge has one value
of $j$, and for the
comparison edge there are $O(Y)$ choices weighted by
$O(L^{3A_0}/Y)$. Reversing an edge preserves its list normalization.
It follows that
$$
\sum_{\text{paths}} |\text{bare coefficient}|\Pr(\mathcal A_0)
   \le \exp(O_{K,A_0}(\ell\log L)).
\tag{L4.3}
$$
The factorial tail in (L4.2) with the stated degree is smaller
than $L^{-A\ell}$ for every fixed $A$, even after (L4.3).

For the arithmetic transfer of the finite polynomials, use
the crude enumeration (L4.1). Each monomial incurs an odd
squarefree modulus $S$ formed from the active primes and at most
$t_B$ further primes. Its logarithm, the logarithm of the
number of monomials, and the logarithm of the full coefficient
enumeration including the residue classes are bounded by
$$
 O_K\bigl(\ell\log(\ell H)+\ell m_0 L^\beta
                                  +t_B L^\beta\bigr)=o(L).
\tag{L4.4}
$$
This uses the upper inequality in (L1.2). It applies both to
the signed truncated sum and to its unsigned bracketing gap.
The deficit between independent and arithmetic path sums is
therefore estimated by transferring both quantities via (L2.1)
and then applying (L4.2)--(L4.3) to the gap.

Here are details for the continuous restrictions in that
transfer. On (L1.5) the derivative transverse to the first face
in $u/U_1$, and to the second face in $v/U_2$, is $\tau(w)$,
bounded above and below by constants. Their other derivatives
are $N^{o(1)}$, using (L1.3). The derivative of
$\tau(w^*)/\tau(w)$ in $\vartheta$ is $-1/\tau(w)^2$.
On the region where $\tau(w)$ is bounded above and below, the
goodness tests are constant between $N^{o(1)}$ boundary values
of $\vartheta$: enumerate the possible products, label draws,
candidate pairs and integer translates in each circle inequality.
The weighted probability condition in the second test is then
constant between the same boundary points. We may also include
the boundaries for the admissible range of $\tau(w)$.
Use a grid of side $N^{-c_\delta/8}$ in the three normalized
continuous coordinates. The total volume of cubes meeting any
boundary is $N^{-c_\delta/8+o(1)}$. In all cubes, (L2.1) has
normalized, summed error $N^{-5c_\delta/8+o(1)}$, since the
number of cubes is $O(N^{3c_\delta/8})$ and the other costs in
(L4.4) are subpower. This also bounds the arithmetic mass of
boundary cubes in excess of their volume. Hence the total
transfer error is a fixed negative power of $N$, smaller than
$L^{-A\ell}$ for every fixed $A$. The one-edge version uses the
same proof with $\ell=1$, including with failure of either endpoint's
good conditions. In that version the factorial-tail degree can
remain $\lceil(\log L)^2\rceil$.

We record explicitly the uniform goodness bounds used here and
later. There are at most $m_0^K$ omitted products $D$, which
gives the first-test bound by the union over its integers $j$.
For the second test, the separation by a factor of eight gives
$\sum_{i<i_*}s_i\le s_{i_*}/7$. For a fixed outside product $F$
there are at most $m_0^K\exp(2s_{i_*}/7)$ candidate integers
$DZ$. Each distinct pair has bad-ratio measure at most
$200e^{-s_{i_*}}$, because multiplication on the circle by the
nonzero integer difference times $F$ preserves Haar measure.
Sum over pairs and sample $F$; Markov at $e^{-s_{i_*}/4}$
leaves the margin $1-4/7-1/4=5/28$. Thus the bad source
ratios have total measure
$$
 O_K\bigl(m_0^KY^{-1/2}+m_0^{2K}e^{-5L^\alpha/28}\bigr).
\tag{L4.5}
$$

Combining (L4.4) with the trace-root cost in (L1.8) gives the
two fixed-exponent inequalities (L1.2). In particular the
supremum of the window width $\Delta=\beta-\alpha$ is $1/2$
in this parameter range. Given $\varepsilon>0$, taking
$\alpha=\varepsilon/8$, $\beta=1/2-\varepsilon/8$,
$\jmath=\varepsilon/32$, $\rho=1/2$ and
$\gamma=(1+\beta)/2$ gives strict interior choices (use
$0<\varepsilon<1$). The active and roughness losses in the
arithmetic arguments then have fixed positive exponent room.
Single- and double-exception counts give strict savings below
$\Delta$ and $2\Delta$, respectively. This argument does not
establish either critical endpoint.

## Arithmetic transfer from the marked estimate

Fix $0<\alpha<\beta<\gamma<1$ and choose consecutive full windows with lower logarithmic scales $2^{j-1}L^\alpha$ and upper logarithmic scales $2^jL^\alpha\le L^\beta$. Remove primes dividing the reflected total. Write $E(v)$ for the indicator that fewer than $3K$ windows contain a divisor of $v$, and $G_0(v)=1-E(v)$. A typical pattern specifies the first $3K$ successful windows. Take every third successful window as active. The remaining mandated hits and misses form a factor $F^-$ with $|F^-|\le1$ invariant under multiplication by any active prime. There are $O_K((\log L)^{3K})$ patterns.

For $f\in\{\lambda,\mu\}$ the typical Type II term is, up to an error $O_A(XL^{-A})$, a sum with cofactor test
$$
(-1)^K\frac{f(h)F^-(h)}{\prod_i(1+\omega_i(h))},\qquad v=ah,
$$
where $a$ has exactly one prime from each active bank, and $\omega_i(h)$ counts distinct bank prime divisors. Indeed, on removing numbers divisible by a square of an active prime, the denominator equals $\prod_i\omega_i(v)$ and exactly cancels the selection multiplicity. On all $v$ the sum of absolute Ramaré weights is at most one, since each denominator factor is at least $\omega_i(v)$. In a Type II box the rough first variable $m$ is a unit modulo $p^2$ for every active $p$. The condition $p^2\mid N-mr$ determines $r$ in one class modulo $p^2$, with $p^2\ll R$, costing at most $XL^{O(1)}\sum_{p\ge e^{L^\alpha}}p^{-2}$. This deletion is needed on the expanded side even for $\mu$. The case $v=p^2$ shows why removal on the original side alone is insufficient. Additional small-prime masks invariant under active multiplication stay with $h$. The cofactor test is bounded and is extended by zero for $h\le0$; Cauchy then permits the larger signed square over all $h\ne0$.

Work in intervals at distance at least $NL^{-D_0}$ from the relevant zero endpoint, with any fixed $D_0$. For the factored sum split into dyads in $m,r$. To keep a product interval restriction, subdivide with relative mesh $L^{-u}$. A discarded boundary strip has $O(XL^{-u}+M)$ integral pairs, by counting the second coordinate for each first coordinate. When both variables exceed fixed powers of $N$, the second error is a fixed power saving on the original scale. The number of subboxes is a fixed power of $L$, so choose the analytic precision after choosing $u$. The major-arc bound and Lemmas L1–L4 now make each typical Type II sum $O_A(NL^{-A})$, including the sum over patterns. To pass back to the Ramaré sum undo the square's normalization by multiplying by $\prod_i V_i=O_K(1)$.

For the Type I terms used below, the outer coefficients have fixed divisor weights and $q\le N^{1/20}$. A typical pattern on $v=N-qh$ is a product of avoidances and at most $3K$ positive window hits. Expand the latter by $1-\mathbf1_{\text{window empty}}$. Each summand involves an avoidance set of primes at most $e^{L^\beta}$ and the separate $z$-roughness of $h$. Truncate both avoidances by consecutive Bonferroni polynomials at order $j=O_A(\log L)$. For a compatible $r\mid h$, $d\mid N-qh$, one has $(d,qr)=1$ because the mark primes are coprime to $N$. The number of $h$ is at most $N/(qrd)+1$. Thus products of positive sieve tails are paid by the factorial estimates for the two reciprocal prime sums, each $O(\log L)$. Reciprocal masses of the retained coefficients are powers of $L$, and the total counting error is $N^{1/20+o(1)}$. These estimates also apply if the rough kernel is $\mu^2(h)R_z(h)$. First expand $\mu^2(h)=\sum_{k^2\mid h}\mu(k)$ to $k\le L^A$ with the precision increased as needed. The removed terms cost $O(NL^{-A+O(1)})$ by summing $k^{-2}$ against $\sum_q|A_q|/q$. The retained $k$ cost a fixed power of $L$, and their extra condition can be ignored in the positive sieve tails. In the main terms they join the CRT progression.

The same argument permits masks built from finitely many fixed divisibility constraints and from avoidance of the primes of a squarefree $Q=N^{o(1)}$. Keep these masks bounded by one for all positive truncation errors. In the retained main sum only, impose them by divisibility or by expansion over $d\mid Q$. The exact unit condition with respect to $N$ is treated there by the same divisor expansion over $e\mid N$. For each compatible CRT progression of $v$, Section 2 applies with polynomial modulus and includes nonreduced classes. Any factor $\log h$ is handled by partial summation. The retained main terms total $N^{.90+o(1)}$ times the outer coefficient budget. The bound is $N^{.95+o(1)}$ for $q\le N^{1/20}$ and $N^{.94+o(1)}$ for $q\le N^{1/25}$. The full Type I bound is $O_A(NL^{-A})$ at either cutoff.

## Lemma L5. Rough Vaughan identity and the prime exception sieve

Set $R_z(1)=1$, $\nu=\mu R_z$, $G=\Lambda R_z$ and $\ell_z=R_z\log$. Complete multiplicativity of $R_z$ gives $\nu*R_z=\delta_1$ and $G*R_z=\ell_z$. Truncating $\nu$ at $U$ and $G$ at $V$ gives the exact algebraic identity
$$
\begin{aligned}
G={}&G_{\le V}+\nu_{\le U}*\ell_z
 -(\nu_{\le U}*G_{\le V})*R_z\\
 &+\nu_{>U}*(G_{>V}*R_z).
\end{aligned}
$$
The middle terms combine to $\nu_{\le U}*(G_{>V}*R_z)$, which proves the identity upon adding the last term. Take $U=V=N^{1/50}$. The middle terms have outer supports $q\le U$ and $q\le UV=N^{1/25}$ and coefficients bounded by $1$ and $\log q$. In the last term the factors are $\mu(m)R_z(m)\mathbf1_{m>U}$ and $R_z(r)\sum_{d\mid r,\ d>V}\Lambda(d)$. The latter vanishes on $r\le V$ and lies in $[0,\log r]$. This identity and these supports hold for any $z\ge2$; we apply it with $z=\exp(L^\gamma)$ as above, where the retained Type I main sum and full Type I estimates are $N^{.94+o(1)}$ and $O_A(NL^{-A})$ respectively.

To count exceptional primes fix a set of $h=3K-1$ windows that contains all successes, padding with arbitrary windows if necessary. Write $\mathcal P_J$ for the primes in the remaining windows. Take $Z=N^{1/100}$ and $D=N^{1/4}$. At each prime $p\le Z$ forbid $u\equiv0\pmod p$ and for $p\in\mathcal P_J$ also forbid $u\equiv N\pmod p$. These latter primes are coprime to $N$. The number of forbidden classes is $\rho(p)=1+\mathbf1_{p\in\mathcal P_J}$, with $\rho(2)=1$ irrespective of the parity of $N$. The squarefree CRT main term is $N\rho(d)/d$, with error $O(\rho(d))$.

For detail on the Selberg upper bound, set $R_*=\sqrt D$, $g(p)=\rho(p)/p$ and $h_*(p)=g(p)/(1-g(p))$, extending multiplicatively on squarefree divisors of $\prod_{p\le Z}p$. The square majorant at the integers surviving the sieve is $(\sum_{d\le R_*,\,d\mid F(u)}w_d)^2$, where $d\mid F(u)$ denotes simultaneous membership in its forbidden classes and $w_1=1$. Its main quadratic form is $\sum w_dw_e g([d,e])$. The identity $g([d,e])=g(d)g(e)\sum_{r\mid(d,e)}h_*(r)^{-1}$ diagonalizes it, and inversion gives the minimum $1/G_*,$ where $G_*=\sum_{d\le R_*}h_*(d)$. Explicitly the minimizer is
$$
w_d=\frac{\mu(d)h_*(d)}{g(d)G_*}
       \sum_{\substack{r\le R_*/d\\(r,d)=1}}h_*(r).
$$
Its modulus is at most one since all products of the latter $r$ with divisors of $d$ occur in $G_*$ and $h_*(d)/g(d)=\prod_{p\mid d}(1+h_*(p))$. The total remainder of the square majorant is at most $\sum_{q\le D}3^{\omega(q)}\rho(q)\ll D(1+\log D)^5$. This is the Selberg upper bound in the form of [11][p29-Ford].

In the full reciprocal product, normalized divisor selection has independent prime inclusion probabilities $g(p)$. Its expected log divisor is $\log Z+O(L^\beta+1)<\frac12\log R_*$ for large $N$. Thus $G_*$ is at least half the full reciprocal product. The main density factors as
$$
\prod_{p\le Z}(1-1/p)
 \prod_{p\in\mathcal P_J}(1-1/(p-1))\ll_K L^{-1-\Delta},
\qquad \Delta=\beta-\alpha.
$$
Mertens' theorem gives the first factor $\asymp L^{-1}$. For the second factor the removed windows cost $O_K(1)$ of reciprocal mass and primes dividing $N$ cost $O(Le^{-L^\alpha})$. Sum over at most $\binom Bh$ choices and add $p\le Z$ to obtain the upper bound $O_K(NL^{-1-\Delta}(\log L)^h)$.

**Proof of Theorem 2.** Trimming $u$ and $N-u$ at $N/L^2$ costs $O(N/L)$ in the von Mangoldt sum. Remove primes dividing $N$ and restrict to $R_z$, costing at most $O(L\omega(N)+L\pi(z))$. The typical terms are $O_A(NL^{-A})$ by the estimates above and Lemma L5. On an odd total, both Type II factors are odd and the cofactor is even after extraction of the odd bank product. The original cofactor test includes this parity and the possible Möbius zero. The square after Cauchy uses only nonnegative enlargement. Lemma L2 supplies the odd–odd roots and all lattice-primitive intermediate positions. The prime exception bound times $L$ costs $O_K(NL^{-\Delta}(\log L)^h)$. Remove higher prime powers at cost $O(N^{1/2}L^2)$, and use $\log p=L+O(\log L)$ uniformly for retained primes. The resulting unweighted replacement error is $O(N\log L/L^2)$. Given $c<1/2$, take $\varepsilon=1/2-c$, $\alpha=\varepsilon/4$, $\beta=1/2-\varepsilon/4$, $\jmath=\varepsilon/16$, $\rho=1/2$, and $\gamma=(1+\beta)/2$. They satisfy Lemma L4 and $\Delta=c+\varepsilon/2$. The preceding bounds give Theorem 2.

## Lemma L6. Unit-layer assembly and affine masks

For the integer convolution it is useful to allow a bounded test $U(s_x)$ of the full $z$-smooth part $s_x$ of the decomposed variable $x$. The rough part is independent of this test in the unique smooth–rough factorization. For $f=\mu$ or $\lambda$, put $\nu_f=fR_z$, and let $\kappa_f=R_z$ in the first case and $\mu^2R_z$ in the second. Prime-power multiplication gives $\nu_f*\kappa_f=\delta_1$. With $W=T^{1/100}$ for total $T$, write $A=\nu_f\mathbf1_{\le W^2}$, $B_1=\nu_f-A$, and $F_z(s)=f(s)U(s)\mathbf1_{s\le W,\ P^+(s)\le z}$. Then the truncated test $f(x)U(s_x)\mathbf1_{s_x\le W}$ equals
$$
(2A*F_z-A*A*\kappa_f*F_z+B_1*B_1*\kappa_f*F_z)(x).
$$
This follows by convolving $(A+B_1)*\kappa_f=\delta_1$ and expanding the square. The first term vanishes for $x>W^3$. Both short and second coefficients are bounded by $\tau$ by unique smooth–rough factorization. The short cutoff is $W^5=T^{1/20}$ and the Type II variables exceed $W^2$. The smooth tail is $O(TL^\gamma e^{-c_0 L^{1-\gamma}})$ by Rankin at exponent $1/\log z$. Truncate the second coefficient to $L^C$ at a cost bounded by $L^{-C}\sum_{x\le T}\tau_8(x)\ll TL^{7-C}$, since $\sum_{r\mid x}\tau(r)^2\le\tau(x)^3\le\tau_8(x)$. The marked estimates now give arbitrarily small logarithmic errors on the typical term, uniformly with the masks of the preceding section. The cost of removing either zero endpoint to suit the decomposition is $O(TL^{-D_0})$ with arbitrary fixed $D_0$.

In the layer $(u,T)=1$, put $v=T-u$. Use $1=G_0(v)+E(v)G_0(u)+E(v)E(u)$. In the second term decompose the $v$ side after incorporating $E(v)=E(s_v)$ into the smooth test, and mark $u$. The first and second terms thus have arbitrarily large log-power savings. For the last term, exempt the union of the two success sets, of size at most $2h$. On other banks each prime $p\nmid T$ forbids the two distinct classes $0,T$. For squarefree supported $d$ the interval CRT main term is $|I|\varphi(T)2^{\omega(d)}/(Td)$, and the rounding error is $O(2^{\omega(T)+\omega(d)})$. Even-order upper Bonferroni at degree $O_A(\log L)$ has factorial tail $O_A(L^{-A})$ and total rounding cost $T^{o(1)}$. Removing a fixed number of windows costs $O_K(1)$ harmonic mass, so the total double exception count is $O_K(\varphi(T)L^{-2\Delta}(\log L)^{2h})$. Converting the typical-term bound $O_A(T(\log T)^{-A})$ to the $\varphi(T)$ normalization uses $T/\varphi(T)\ll\log\log(3T)$ together with one spare logarithmic power from $A$. In particular the unit-layer estimates have size $O_c(\varphi(T)L^{-c})$ whenever $c<2\Delta$, including with the small-prime masks.

For a general additive reflection, let $g=(n,N)$, $T=N/g$, $u=n/g$. The inverse map is $n=gu$ on $1\le u<T$, $(u,T)=1$. The local factors for $\lambda\lambda$, $\mu\mu$ and $\lambda\mu$ are respectively
$$
1,\qquad\mu^2(g)\mathbf1_{(g,u(T-u))=1},\qquad
\lambda(g)\mu(g)\mathbf1_{(g,T-u)=1}.
$$
For $c<b_0<1$ retain only primes $p\le y=(\log N)^{b_0}$ in the extra masks. A change requires $p^2\mid n$ or $p^2\mid N-n$ for some $p>y$. Across the original sum this costs $O(N/y)$. On layers $T\ge\sqrt N$ the retained modulus $Q_g=\prod_{p\mid g,\ p\le y}p$ satisfies $\log Q_g=o(\log T)$. Put its test into the smooth factor or retain it on the marked cofactor, as appropriate. For $T<\sqrt N$ use the trivial bound $T$ and sum to at most $N^{1/2}\tau(N)$. For the other layers use $\sum_{T\mid N}\varphi(T)=N$.

For fixed $a$, complete multiplicativity gives the affine reflection exactly as $\lambda(a)\sum_{m<N,\,a\mid m}\lambda(m)\lambda(N-m)$. In the same layer the mask becomes $a/(a,g)\mid u$. If this fixed divisor shares a prime with $T$, the layer is empty. Otherwise the constraint goes into the smooth factor or stays a cofactor mask, since active primes exceed $a$. Apply the same totient summation. For Theorem 1 take $\varepsilon=1-c$, $\alpha=\varepsilon/8$, $\beta=1/2-\varepsilon/8$, $\jmath=\varepsilon/32$, $\rho=1/2$, and $\gamma=(1+\beta)/2$. Then $2\Delta>c$ and the strict inequalities of Lemma L4 hold. The finitely many small totals are included by enlarging the implied constant.

**Proof of Theorem 3.** Expand $4\mathbf1_{\lambda(n)=\sigma,\lambda(N-n)=\tau}$ as $(1+\sigma\lambda(n))(1+\tau\lambda(N-n))$. Summation gives $N-1+(\sigma+\tau)\sum_{n<N}\lambda(n)+\sigma\tau C_{\lambda,\lambda}(N)$. Section 2 at modulus one bounds the single sum by $N^{.90+o(1)}$. Apply Theorem 1 to the correlation.

## Endpoint and verification scope

Let $B=\lfloor(\beta-\alpha)\log L/\log 2\rfloor$ be the count of full windows, let $P_{\min}=\exp(L^\alpha)$ and $P_{\max}=\exp(2^B L^\alpha)$ denote the lowest and highest window endpoints so that $s_-=\log P_{\min}=L^\alpha$ and $s_+=\log P_{\max}=2^B L^\alpha$, and set $h=3K-1$. For the full-window scheme the low-hit mass on the prime side has order $(s_-/s_+)B^h$ relative to the ambient prime density. Indeed the elementary symmetric polynomial of degree $h$ in the window hit-to-miss odds has order $B^h$. On two coprime reflected integers choose disjoint sets of $h$ left-only and $h$ right-only hit windows. The resulting absolute double-exception mass has order $(s_-/s_+)^2B^{2h}$ relative to the unit-layer size $\varphi(T)$. The finite CRT and consecutive Bonferroni bounds transfer these rates to arithmetic counts. For prime sampling use the smooth prime estimate of Section 2 on each retained unit class and a fixed interior bump. Thus a positive generating function preserves the cost of the same exception set. Moreover, while the pairing bound (L1.8) itself requires only $\log H=O(\ell)$ to keep $H^{1/\ell}=O(1)$, our chosen parameters enforce the stronger condition $(J+1)s_+=o(\ell)$ together with the upper root-transfer budget $\ell(J+1)s_+=o(L)$ of (L4.4) (where the fixed exponent margin absorbs the logarithmic factors from the Bonferroni truncation order), whereas fixed-$K$ linked-edge contraction asks for a positive power of $L$ from $(J+1)^K$. Together with the zero-hit rate, these constraints mean that the present absolute-value method does not attain either endpoint $c=1$ or $c=1/2$, and numerical implied constants and starting thresholds are not made explicit here. Signed cancellation on the exceptional set remains open.

The finite Lean interface uses arithmetic and finite-dimensional identities. The analytic root comparison, contraction bounds, Perron and sieve estimates, and the real asymptotics are proved on the manuscript side. The Lean structure `Paper29Inputs` exposes the Dirichlet zero input, the tilted-root layer bound with sieve and truncation costs, the weighted prime estimate and deweighting error, and the single Liouville sum bound. The three Lean assembly statements accept this structure as a hypothesis. The independently certified external input is the Dirichlet zero theorem, separate from these local identities. The Python checks certify two finite regressions and do not substitute for a uniform analytic estimate.

Repository: [farey-goldbach-grh](https://github.com/longinuslkr-collab/farey-goldbach-grh). Zenodo concept DOI: [10.5281/zenodo.24630114](https://doi.org/10.5281/zenodo.24630114).

## Lemma L7. Signed memory on the reflected lattice

The fixed-shift reference is numbered [33] in Aquila [2][p29-PD] · [6][p29-Aquila]. The independent report [12][p29-AuditPD] identifies the three measure interfaces.

We give the fixed-continuous-root proof used in (L1). The
three interfaces corresponding to (4.14), (4.20)--(4.22), and
(4.28)--(4.29) of *The Poisson--Dirichlet Law for Prime
Predecessors* [2][p29-PD] are the primewise identity, the weighted ghost
bound, and the conjugation of the clean edge described below.
Every vector in this section is in the integer coordinates of
(L1.4). The allowed real region is the tilted box (L1.5).

### The primewise identity

Set $q_j=\sqrt{q_*}$ if $j=0,\ell$, and $q_j=q_*$ otherwise.
Put $b_j=1-q_j$ and set
$$
b'_p=1-\frac{\sum_{j=0}^{\ell}b_j}{p+1},\qquad
\nu_i(p)=\frac1{V_i(p+1)b'_p}\quad(p\in\mathcal P_i).
$$
Then $0<b'_p\le1$ for large $N$ and
$\nu_i(p)=\pi_i(p)(1+O((\ell+1)/p))$ uniformly. In particular
the total mass $s_i'=\sum_p\nu_i(p)$ satisfies
$s_i'=1+O((\ell+1)e^{-L^\alpha})$, and the largest atom is
$O_K(e^{-L^\alpha})$.

For a prime $p$, let $A_p$ be the set of its active visits,
and write $H_j(l)=\mathbf1_{l=[w_j]_p}$. The exact factor before
list normalizations is
$$
\frac1{p+1}\sum_{l\in\mathbb P^1(\mathbb F_p)}
 \prod_{j\in A_p}H_j(l)\prod_{j\notin A_p}(1-b_jH_j(l)).
\tag{L7.1}
$$
When $A_p$ is empty, the empty and singleton terms in the
product expansion together give $b'_p$. In all larger terms
specify the first and last visits $a<c$. Their aggregate is
$$
 \frac{b_ab_c}{p+1}\mathbf1_{[w_a]_p=[w_c]_p}
     \prod_{a<j<c}(1-b_jH_j([w_a]_p)).
$$
For nonempty $A_p$ the active lines must agree. Write $a,c$
for its first and last visits and $l$ for the common line.
Then the inactive factors inside $(a,c)$ remain as they are.
The factors before $a$ and after $c$ each telescope into one
term with no extra visit and terms with a single marked external
visit. For example,
$$
\prod_{j<a}(1-b_jH_j(l))
 =1-\sum_{h<a} b_hH_h(l)\prod_{h<j<a}(1-b_jH_j(l)).
$$
For $j>c$ the analogous inner product is over $c<j<h$.
Thus a prime is born at most once, either at an active entry
or at a ghost entry, and it retains its line until its last
use. At the two ghost ends each selected visit pays $-b_j$.
A strictly internal inactive hit pays $q_j$. Shared slots
continue the same line since $p\mid D$ forces the determinant
to vanish modulo $p$ and both vector reductions are nonzero.
After factoring out $\prod_p b'_p$, a prime with $k$ consecutive
active runs has common prime factor $V_i^{-k}/((p+1)b'_p)$.

The following finite operators realize this expansion. A state
records its ordered active lists and a finite list of pending
pairs $(p,l)$ in each window. Pending lists are symmetric,
with measure $\nu_i^{\otimes r}/r!$ at length $r$, using counting
measure on each line coordinate. Positions have counting
measure and active lists have product measure $\nu_i^{\otimes
m_0}$. Choose $\kappa\in(0,1)$ with $\kappa^2>\sqrt{q_*}$.
At visit $j$, the ghost operator chooses a subset of pending
hits to remove, each with factor $-b_j/\kappa$, and charges
$q_j/\kappa^2$ for each surviving hit. It appends an ordered
batch of $r$ new pairs, anchored at the current lines, with
measure $\nu_i^{\otimes r}/r!$ and coefficient
$(-b_jV_i/\kappa)^r$.

At an edge, charge $\kappa$ for each old pending hit at the
source. Copy the shared slots; among the source unshared slots
choose some to store on their source lines and drop the others.
Fill each target unshared slot by a fresh $\nu_i$ draw or by
promoting one indexed old pair with a target hit, removing it
from memory and charging $V_i^{-1}$ on promotion. Pairs just
stored may not be promoted on that edge. Charge $\kappa$ for
each pair remaining pending that hits the target, including
new stores. Retain the geometric edge factor (L1.6) without
its damping, together with the cross-edge ban, good projections,
position cutoffs and slot symmetrizations. These restrictions
are applied to the actual source and target lists. The operators
alternate the geometric rule and its adjoint, in traversal
order. In the adjoint (reversed-traversal) direction, since
$\psi$ is only assumed real-valued, the comparison cutoff is
explicitly $\psi(-t/Y)$ and the geometric kernel is replaced by
its conjugate transpose, while memory operations remain charged
along the actual traversal direction.

The boundary state function $\mathbf b$ is one at position
$(1,0)$ with empty memory, independently of the active lists,
and zero elsewhere. For an initial choice disallowed by the
distinctness requirements, the expanded history contributes
zero. The independent-line path sum divided by $\prod_p b'_p$
is the boundary matrix element of the alternating ghost and
edge operators with **global birth distinctness** imposed.
To check the weights, an internal pending hit pays
$\kappa(q_j/\kappa^2)\kappa=q_j$. A ghost creation pays
$-b_jV_i$ after its outgoing hit factor, and a ghost removal
pays $-b_j$ after its incoming hit factor. An active creation
has mass $\nu_i$, while a ghost creation carries prime mass
$V_i\nu_i$. Each return from memory adds $V_i^{-1}$.
Empty boundary memories prevent unmatched charges. Conversely
each selected primewise history determines its storage,
promotion, ghost creation and ghost removal choices. The
factorials cancel the orderings of the distinct ghost batches.
This proves the analogue of (4.14), with no assignment of a
numeric prime to an unperformed fresh slot.

We may now truncate pending memory at size
$B_{\mathrm{mem}}=\lceil L^2\rceil$. While the global distinctness
restriction is present, a path exceeding this size must have
at least $B_{\mathrm{mem}}-K\ell$ ghost creations. Double the
absolute weight of each creation. For a never-active prime,
given the earlier ghost endpoint, later endpoints that hit
its line have a geometric absolute sum, by the intervening
factor at most $\sqrt{q_*}$. Its total extra absolute cost is
$O((\ell+1)/p)$, whose product over primes is $\exp(O_K(\ell))$.
An active prime admits at most $(\ell+2)^2$ ghost-endpoint
choices and there are at most $K(m_0+\ell)$ such primes on the
path. The baseline and its reciprocal have logarithm $O_K(\ell)$.
The active-path enumeration (L4.1) thus gives total double-weight
mass $\exp(o(L))$. Removing the inserted powers of two bounds
the omitted histories by $2^{-B_{\mathrm{mem}}+K\ell}\exp(o(L))$,
which is $O_A(L^{-A\ell})$. On the truncated space we temporarily
drop global distinctness. Repeated pending indices are then
distinct choices even if their numeric values or lines agree.

### Adjoints and the ghost norm

On symmetric pending lists, exchanging $a$ selected entries
and an $a$-element batch uses
$$
 \frac{\binom{r+a}{a}}{(r+a)!}=\frac1{r!a!}.
$$
When $a$ selected entries fill numbered active slots, there are
$a!$ assignments and the ratio becomes $1/r!$. The hit anchors
are then forced, and have no extra probability. These two
identities prove the operation-level adjoint calculations for
ghost batches and edge transfers, even with repeated numeric
values. For a ghost, the adjoint exchanges the creation and
deletion coefficients, so its deletion coefficient is
$-b_jV_i/\kappa$ and its creation coefficient is $-b_j/\kappa$.
At an edge reversal exchanges stores and promotions, preserving
their joint prime measure and changing only bounded $V_i$
factors. The symmetrizations are orthogonal projections.

Use positive Schur weight $v_0^r$ at total pending size $r$,
where $v_0>1$ is fixed sufficiently large. For one group with
$h$ old hits, the absolute weighted row and column factors
of a ghost are bounded respectively by
$$
\begin{aligned}
&\exp(v_0b_jV_is_i'/\kappa)
       (q_j/\kappa^2+b_j/(\kappa v_0))^h,\\
&\exp(v_0b_js_i'/\kappa)
       (q_j/\kappa^2+b_jV_i/(\kappa v_0))^h.
\end{aligned}
$$
The exponentials sum the creation batches. The parenthesized
factors sum retention and deletion at each hit. Since
$q_j\le\sqrt{q_*}<\kappa^2$ and $V_i\asymp1$, both are at most
one for the stated choice of $v_0$. Thus the ghost norm is
$O_K(1)$. Transferring a prescribed value in a ghost batch has
no line-count cost because the anchor is fixed by the source.
The estimate also holds when inserting absolute-value-bounded
choice factors that respect the numbering invariance of pending
lists. This verifies the interface of (4.20)--(4.22).

For an edge, fixed labels permit $O(1)$ raw targets and $O(Y)$
comparison targets, by $w'=j w^*+h w$ as in (L4).
The comparison kernel pays $O(L^{3A_0}/Y)$. There are at most
$O_K(B_{\mathrm{mem}}^K)$ promotion choices. Fixed store choices,
Schur weight ratios, and the $V_i$ factors are bounded in
terms of $K$ and $v_0$. The crude weighted row and column
bounds are consequently $L^{C_1}$ for some fixed $C_1$.
If $s$ fresh prime values are prescribed, the row estimate
keeps their atom masses outside the same bound. These statements
hold under bounded choice multipliers respecting simultaneous
permutation of pending entries and selected indices.

### Clean edges and the conjugated Fourier operator

Partition positions by $w_2/\tau(w)$ in intervals of length $H$.
The difference at neighboring positions is
$\det(w,w')/(\tau(w)\tau(w'))$, so only a bounded number of
blocks can interact. Fix the shared slots and the vector of
their projective lines. Taking a good pivot $w$ in one relevant
block, every position with these lines lies in the lattice
$\mathbb Zw+\mathbb ZD w^*$. Indeed its coefficient on $w^*$
must vanish at each shared prime. Write its coordinates in this
basis as $(h,j)$. They satisfy
$$
 |j|\ll Y,\qquad |h+jD\tau(w^*)/\tau(w)|\ll1.
$$
The change of variables sending this region to a bounded
region produces a lattice of covolume $1/Y$. Its shortest
nonzero vector has length at least a constant times $Y^{-4/5}$,
by the first good condition: a smaller vector would have
$0<|j|\le Y^{1/5}$ and distance to the nearest integer below
$Y^{-7/10}$. Dirichlet approximation with denominator at
most $\lceil\sqrt Y\rceil$ gives a shortest length $O(Y^{-1/2})$.
Complete a shortest vector to a positive determinant basis
and subtract multiples of it from the second basis vector.
The second has perpendicular length $1/(Y\lambda)$ and
parallel component at most $\lambda/2$, where $\lambda$ is
the shortest length. In the resulting integral coordinates,
the region is contained in a rectangle with side parameters
$A',B'\ge Y^{1/10}$, $A',B'\le Y^{9/10}$, and $A'B'\ll Y$,
after fixed-factor harmless enlargement of the bounds.
The determinant of original integer vectors divided by $D$
is the determinant in these new integral coordinates.

A clean edge stores and promotes nothing. Fix its shared list
and its pending tuple. The old pending hits are multiplicative
contractions at the separate endpoints. Before imposing the
cross-edge ban, the unshared active product $b$ has measure
$$
 m(b)=\prod_i\nu_i(p_i)\ll_K Y^{-1}\qquad(b\asymp Y),
$$
since its factors are uniquely specified by the disjoint windows.
Conjugating by the square roots of these product measures
inserts $\sqrt{m(a)m(b)}$. The separate multipliers
$\eta(b/Y)\sqrt{Ym(b)}$ and $\eta(a/Y)\sqrt{Ym(a)}$ are bounded.
The position, goodness, pending-hit and same-endpoint list
restrictions are diagonal contractions. The remaining operator,
on counting measure in the rectangle and in the free integer
variable indexing the product, has kernel
$$
 \frac1Y\psi\left(\frac{\det(w,w')}{Y}\right)
  \int_{\mathbb T\setminus\mathfrak M}
          e\big(\theta(\det(w,w')-b+a)\big)\,d\theta,
\tag{L7.2}
$$
where the vectors now use rectangle coordinates. The determinant
in the exponent is an integer, so replacing the raw indicator
by the full-circle integral is exact. This proves compatibility
of the clean conjugation with the pending measure and the
tilted-box projection, the interface of (4.28)--(4.29).
The forbidden cross-edge equalities can be subtracted at
negligible operator cost. With the source fixed, each forces
one freshly drawn prime to a prescribed value of mass
$O_K(e^{-L^\alpha})$. The previous geometry bounds the other
factors by log powers, and the reversed estimate is identical.

For (L7.2), Fourier transform in the integer product difference.
At $\theta\notin\mathfrak M$ the determinant cutoff is expanded
using $\widehat\psi(u)$, so the phase is $\theta+u/Y$.
For $|u|\le L^{A_0}/2$, elementary Dirichlet approximation with
denominator bound $\lceil Y/L^{A_0}\rceil$ gives $c/d$ with
$L^{A_0}<d\ll Y/L^{A_0}$ and
$|\theta+u/Y-c/d|\le d^{-2}$. A smaller denominator would
put $\theta$ in a major arc. For the matrix $(e(\theta' hk))$
on integer intervals of lengths $O(A')$ and $O(B')$, its
squared norm is bounded by the maximum absolute row sum of
its Gram matrix. Geometric summation gives
$$
 \sum_{|h|\ll A'}\min(B',\|h\theta'\|^{-1})
  \ll (A'/d+1)(B'+d\log(2d)).
$$
The zero term is read as $B'$. To see the bound, separate
integers into blocks of length at most $d/2$; their fractional
parts in each block are $1/(2d)$ separated, so all distances
except that of the nearest point give a harmonic sum.
The determinant matrix is the tensor product of this rectangular
matrix and its transposed conjugate, up to coordinate ordering.
After division by $Y$ its norm is
$O(L^{\beta-A_0}+Y^{-1/10}\log(2Y))$. The complementary
$u$ tail is arbitrarily small by smoothness of $\psi$ and the
trivial normalized matrix bound $O(A'B'/Y)$. Returning from
the direct sums of the blocks and applying the list symmetrizers
preserves this bound up to fixed constants.

### Edges with storage or promotion

Fix the sets of stored and promoted groups. If there is no
promotion, the weighted absolute raw row sum is $O_K(1)$:
sample the fresh primes, average the omissions, and use the
$O(1)$ raw target count. If there is promotion, take $i_*$
to be its greatest group. Condition on the fresh product $F$
and on a particular old-memory index in group $i_*$, with
prime $p_*$ and anchor $l_*$. There are at most $B_{\rm mem}$
choices for this index. Let $Z$ be the product of the other
promoted primes and $P_{\rm full}$ the complete source-list
product. The signed raw equation in traversal orientation is
$$
 j=\det(w,w')=P_{\rm full}-Dp_*ZF.
$$
It has the displayed orientation also for an adjoint edge by
interchanging the two parameter roles. The cross-edge ban
makes $j\equiv P_{\rm full}\ne0\pmod{p_*}$. The constraint
$[j w^*+hw]_{p_*}=l_*$ either has no solution or fixes
$h_*\bmod p_*$ independently of $D,Z$. The box condition then
forces $DZF\tau(w^*)/\tau(w)$ into a circle interval of diameter
at most $32/p_*$ centered at a value fixed by the source, index
and fresh draws. Outside the exceptional fresh-draw mass in
the second good condition, at most one integer $DZ$ fits.
Unique factorization separates $D$ from $Z$ since the promoted
primes are all outside the source list. Hence an omission tuple
of probability $m_0^{-K}$ is forced. The other promoted groups
have bounded choices after the pending factors are applied:
at a target with $h$ eligible pending hits one has
$h\kappa^{h-1}=O_\kappa(1)$, including repeated indices.
There are $O(1)$ raw target positions once the labels are fixed.
Since the good-position exception is measured under $\pi_i$ whereas
fresh primes are sampled under $\nu_i$, transferring this
exceptional probability uses $\nu_i(p)/\pi_i(p)=1+O((\ell+1)/p)$,
which stays $1+o(1)$ for fixed $K$ and preserves the decay
$O_K(e^{-cL^\alpha})$. The exceptional draw mass therefore costs
at most the crude $B_{\mathrm{mem}}^K$ choices. The resulting
absolute raw row bound is
$$
 \varepsilon_K\ll_K B_{\rm mem}m_0^{-K}
                   +B_{\rm mem}^K e^{-cL^\alpha}.
$$
The reversed bound is $O_K(1)$ if there was no store, and is
$O_K(\varepsilon_K)$ otherwise, by the adjoint calculation.
For store-only pieces the small bound is on the reversed side.
Weighted Schur therefore bounds all linked raw pieces by
$O_K(\sqrt{\varepsilon_K})$ once this tends to zero.

On a comparison piece with a promotion, choose one promoted
index. Its target line is a nonzero linear congruence modulo
its prime $p$ in the rectangle coordinates, since $p\nmid D$.
The number of targets is
$O(A'B'/p+\max(A',B'))=O(Y(p^{-1}+Y^{-1/10}))$.
Indeed one of the two coordinate coefficients is nonzero, so
fixing the other coordinate imposes a single class in that
interval. Multiply by the comparison weight, sum over pending
choices and sample the fresh primes. This gives the small
Schur side $O_K(L^{3A_0}B_{\mathrm{mem}}^K(P^{-1}+Y^{-1/10}))$,
where $P=\exp(L^\alpha)$. The other side is at most $L^{C_1}$.
Reversal treats the store-only case. The comparison norms
are thus smaller than every fixed inverse log power. For any
fixed $G_0>E_0+3$, choose $A_0$ large for the clean edge and
then $K$ with $\jmath K/2>G_0+2$. Since
$\sqrt{B_{\mathrm{mem}}m_0^{-K}}=O(L^{1-\jmath K/2})$, this
establishes the bound $L^{-G_0}$ for every complete signed
edge on the truncated memory space. The bulk coefficient
bound $C_1$ does not enter the choice of $K$ for the raw edge.

### Restoring global distinctness and completing the moment

Order the potential birth addresses by operation and then
by their local slot indices. Addresses include the initial
entries, one unshared entry per group per edge, and at most
$B_{\mathrm{mem}}$ positions per group in each ghost batch, giving
$Q_{\mathrm{b}}=L^{O(1)}$ addresses. Every address has a local
performed flag, and an unperformed address has no prime value.
For a collection of disjoint nonsingleton address blocks
$\mathcal C$, write $E_C$ for the event that all addresses of
$C$ are performed and have the same prime. Then
$$
\mathbf1_{\text{distinct performed values}}
=\sum_{\mathcal C}\prod_{C\in\mathcal C}
 (-1)^{|C|-1}(|C|-1)!\,\mathbf1_{E_C}.
\tag{L7.3}
$$
On the performed set, sum the signs of the permutations
preserving the prime values. Each repeated class cancels by
a transposition, while singleton classes give one. A cycle
on $C$ contributes the factor in (L7.3). This proves the
identity and the sign $(-1)^r$, where
$r=\sum_C(|C|-1)$. Such a system involves at most $2r$ addresses.
The total absolute coefficient mass at rank $r$ is at most
$Q_{\mathrm{b}}^{2r}$ by writing each cycle of length $s$ as $s-1$
transpositions with a fixed canonical pivot and order.

For a high-rank estimate, take the first birth address in each
block as pivot and condition chronologically on the preceding
history. Every nonpivot draw is required to take a prescribed
value, costing at most $C_K e^{-L^\alpha}$. For an edge the
absolute row bound with prescribed atoms was proved above.
For a ghost batch in group $i$, if $s$ positions are prescribed,
its creation row is bounded by
$(c_i\sup_p\nu_i(p))^s e^{c_is_i'}$, where
$c_i=v_0b_jV_i/\kappa$. This follows on summing
$c_i^l(\sup_p\nu_i(p))^s(s_i')^{l-s}/l!$ over $l\ge s$.
Initial choices have the same atom bound. Integrate a pivot
within a batch before the addresses constrained to equal it.
Discard final return and iterate the positive Schur rows;
empty memory has boundary weight one. The resulting absolute
bound for a system of rank $r$ is
$L^{C_2(\ell+1)}(C_K e^{-L^\alpha})^r$ for fixed $C_2$.
After multiplication by $Q_{\mathrm{b}}^{2r}$, all ranks
$r\ge r_0=\lceil C_3\ell\log L/L^\alpha\rceil$ cost
$O(L^{-(E_0+2)\ell})$ for sufficiently large fixed $C_3$.

For ranks $r<r_0$, express equality within a block by integrating
$e(\theta(p-p_0))$ once per nonpivot address over the circle.
After fixing the circle variables, each multiplier acts only
at its own birth, and the pivot draws the product of the
opposite phases. The corresponding performed flags are local.
The phases and flags are equivariant for simultaneous
permutations of old pending indices and selected indices.
For new ghost coordinates, average the phase-weighted batch
over its permutations. The symmetric continuation leaves the
integral unchanged, with the same $1/l!$ normalization and
absolute bounds. Thus each ghost still has norm $O_K(1)$ and
only the at most $2r$ affected edges lose their contraction.
They retain the crude norm $L^{C_1}$. Also
$\|\mathbf b\|^2\le\prod_i(s_i')^{m_0}=1+o(1)$.
The sum of the low-rank contributions is then bounded by
$$
\sum_{r<r_0}Q_{\mathrm{b}}^{2r}C_K^{\ell+1}\|\mathbf b\|^2
             L^{-G_0(\ell-2r)+2C_1r}
  =L^{(-G_0+o(1))\ell}.
$$
Here $r_0/\ell=o(1)$ and the logarithm of $Q_{\mathrm{b}}$ is
$O(\log L)$. These are estimates for the modified operators
after translation to the reflected coordinates, where the
position boundaries remain separate diagonal projections.
Multiplying by the baseline of modulus at most one, restoring
the omitted histories, and applying the root transfer (L4)
proves (L1.7). This completes the proof of (L1.1).

### Attribution

- **OpenAI [2][p29-PD].** The prime lists, fixed-shift determinant moment, projective lines, ghost normalization, and signed collision expansion originate there. We reprove the moving-reflection root count and carry out the finite interfaces in the tilted geometry. The fixed-shift proposition does not supply a bound uniform in the reflected total.
- **Aquila v1 [6][p29-Aquila].** The character orthogonality identity (16) (cf. Section 3), the odd--odd reflected root count in Lemma 3.14, (22)--(23), and Section 3.8 (cf. (L2)), the index-$N$ class lattice and tilted box/root-moment formulation (25)–(26), and the major-arc energy (27) give the geometric and major-arc model for the present argument. The proof uses the reconstruction here of the necessary exponential-window trace, including the shrinking boxes, two parity classes and nonrough second coefficients.
- **Lichtman v1 [7][p29-Lichtman].** The fixed-shift partition by successful windows, Ramaré factors and one-sided rough coefficient framework supply the arithmetic model (all exponent comparisons with Lichtman v1 refer strictly to its fixed-shift setting). The present proof establishes the uniform reflected estimates and the weighted Bonferroni root replacement.
- **Guo v2 [8][p29-Guo] · [6][p29-Aquila].** Aquila's account describes the earlier prime-reflection estimate, its dependence on the stated bilinear transfers, and the use of class lattices. We use that account for attribution only. The archived v2 was not used to derive an estimate here.
- **Pouly [9][p29-Pouly].** The reflected-sign and joint-smoothness reduction gives a separate candidate marked route. Its candidate analytic sections do not supply any input to this paper.
- **Lin [10][p29-Lin].** The earlier reflected-prime manuscript (`QuantitativeReflectedChowla_RoughPrimeParity.tex`) already states the same exponent ranges $0<c<1$ for $C_{\mu,\mu}$ and $0<c<1/2$ for prime–$\lambda$ and prime–$\mu$ reflections under full Dirichlet GRH, already uses the short rough Vaughan cutoffs $U=V=N^{1/50}$, and already contains the moving reflected class lattice, tilted root coordinates, return-moment formulation, and the storage, promotion, and global birth-distinctness memory framework. The present paper lowers the sole external zero-free input from full GRH to the independently Lean-verified half-plane $\Re s>7/8$, supplies the active-hit probability-weighted Bonferroni root-transfer estimate (Lemma L4) and the signed ghost-operator norm and truncated memory assembly (Lemma L7), and adds the correlations $C_{\lambda,\lambda}$ and $C_{\lambda,\mu}$, the fixed-$a$ affine reflection bound, and the Corrádi–Kátai four-sign equidistribution theorem.

## Appendix A. Four-edge regression at an odd total

The first fixture uses $N_0=1733$ and compares the finite physical pairing with an independent projective-line average and the signed memory expansion. Its exact scalars are polynomials with rational coefficients in $1/\pi$. Ordered padding and the two modular parity completions are part of the calculation. The four-edge loop enumeration checks 993 compatible paths, with 992 seeing a mixed-parity edge in at least one completion. The 44 ordered edges that are both mixed-parity and purely major arc are from the separate one-edge fixture in the same script. The two distinct enumerations have independent counts.


```python
"""Four-edge R8-C reproducibility check. Run with Python 3.8 or later.

The finite support is four class-lattice positions and five marked primes.
Integral root lifts represent a deliberately balanced CRT ensemble. The
two parity classes and both completions in each class have equal weights.
For each prime, unobserved lines share a single representative and carry
their exact multiplicity. This supplies the uniform root law by construction.

The code compares sparse physical matrix powers, independent projective-line
expectations, and the local ghost/store/promote operations of OpenAI [2]
(reference [33] in Aquila), (4.14). The finite support is fixed, with
goodness projections set to one. Arithmetic uses Fraction throughout.
The approximate printout is for reading.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, prod


N = 1733
PRIMES = (11, 13, 17, 19, 23)
POSITIONS = (0, 22, 143, 517)
Y, D0 = 12, 8
Q, RHO = F(9, 16), F(7, 8)
Q_VISIT = (F(3, 4), Q, Q, Q, F(3, 4))
ETA_VISIT = tuple(1 - q for q in Q_VISIT)
V = sum(F(1, p) for p in PRIMES)
ETA = dict(zip(PRIMES, (F(0), F(1, 2), F(3, 4), F(1, 3), F(2, 5))))
BASE_P = {p: 1 - sum(ETA_VISIT) / (p + 1) for p in PRIMES}
NU = {p: 1 / (V * (p + 1) * BASE_P[p]) for p in PRIMES}
BASE = prod(BASE_P.values())
LISTS = tuple(combinations(PRIMES, 2))
STATES = tuple(product(POSITIONS, LISTS))
ORDERED_STATES = tuple(product(POSITIONS, permutations(PRIMES, 2)))
BIT = {p: 1 << i for i, p in enumerate(PRIMES)}
IDENTITY = (F(1),)


def poly_add(a, b):
    return tuple((a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0)
                 for k in range(max(len(a), len(b))))


def poly_mul(a, b):
    if not a or not b:
        return ()
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            if u and v:
                out[i + j] += u * v
    return tuple(out)


def poly_scale(a, c):
    return tuple(c * x for x in a)


def coefficients(a, n=5):
    return a + (F(0),) * (n - len(a))


def arc(k):
    # [-1/4,1/4], in the formal coefficient ring Q[x], x = 1/pi.
    if k == 0:
        return (F(1, 2), F(0))
    return (F(0), F((0, 1, 0, -1)[k % 4], k))


def signed_edge(det_over_n, source, target):
    shared = set(source) & set(target)
    if len(shared) != 1:
        return ()
    d = next(iter(shared))
    if not D0 <= d < 2 * D0 or det_over_n % d:
        return ()
    b, = set(source) - shared
    a, = set(target) - shared
    t = det_over_n // d
    assert abs(t) <= 4 * Y
    major = arc(t - b + a)
    # Half is the probability of choosing the shared slot in S T S.
    return poly_scale((int(t == b - a) - major[0], -major[1]),
                      F(D0, 2 * d) * ETA[a] * ETA[b])


def crt(residues, moduli):
    modulus = prod(moduli)
    return sum(a * (modulus // q) * pow(modulus // q, -1, q)
               for a, q in zip(residues, moduli)) % modulus


def lift(lines, parity, completion):
    # One actual integral root basis for each observable line configuration.
    moduli = (2,) + PRIMES
    m = prod(moduli)
    w = crt((completion,) + tuple(0 if t is None else 1 for t in lines), moduli) - m
    u0 = crt((1,) + tuple(1 if t is None else -t for t in lines), moduli)
    u = 100_000 * m + u0
    while gcd(u, w) != 1 or gcd(u, N) != 1:
        u += m
    v = (-N * pow(w, -1, u)) % u + 4 * u
    if v % 2 != parity:
        v += u
    y = (N + v * w) // u
    assert u * y - v * w == N and gcd(u, v) == 1 and -u < w <= 0
    assert u % 2 == 1 and v % 2 == parity and w % 2 == completion
    assert y % 2 == (1 + parity * completion) % 2
    c = w * pow(N, -1, u) % u
    assert w == (N * c) % u - u
    physical = {t: (u + w * t, v + y * t) for t in POSITIONS}
    assert all(50_000 * m <= x <= 800_000 * m and
               390_000 * m <= s <= 780_000 * m for x, s in physical.values())
    return physical


def compose(a, b):
    out = defaultdict(dict)
    for i, row in a.items():
        for j, x in row.items():
            for k, y in b.get(j, {}).items():
                out[i][k] = poly_add(out[i].get(k, ()), poly_mul(x, y))
    return out


def physical_trace():
    categories = []
    for p in PRIMES:
        observed = sorted({t % p for t in POSITIONS})
        categories.append([(t, 1) for t in observed] + [(None, p + 1 - len(observed))])
    parity_totals = {(root, completion): () for root, completion in product(range(2), repeat=2)}
    path_totals = defaultdict(tuple)
    path_parity_counts = {key: 0 for key in parity_totals}
    for choices in product(*categories):
        lines, multiplicities = zip(*choices)
        mass = F(prod(multiplicities), prod(p + 1 for p in PRIMES))
        for key in parity_totals:
            coords = lift(lines, *key)
            divisors = {t: {p for p in PRIMES if x % p == 0} for t, (x, y) in coords.items()}
            allowed = [s for s in ORDERED_STATES if set(s[1]) <= divisors[s[0]]]
            roots = [s for s in allowed if s[0] == 0]
            if not roots:
                continue
            matrix, adjoint = defaultdict(dict), defaultdict(dict)
            for x, y in product(allowed, repeat=2):
                (u, v), (w, z) = coords[x[0]], coords[y[0]]
                det, rem = divmod(u * z - v * w, N)
                assert not rem
                edge = signed_edge(det, x[1], y[1])
                if any(edge):
                    damping = F(3, 4) ** (len(divisors[x[0]]) + len(divisors[y[0]]) - 4)
                    value = poly_scale(edge, damping / (2 * V))
                    matrix[x][y] = value
                    adjoint[y][x] = value
            twice = compose(matrix, adjoint)
            fourth = compose(twice, twice)
            for start, end in product(roots, repeat=2):
                value = poly_scale(fourth.get(start, {}).get(end, ()), mass / V**2)
                parity_totals[key] = poly_add(parity_totals[key], value)
            # Expand the already-built physical rows independently of the matrix power.
            def visit(path, weight):
                j = len(path) - 1
                if j == 4:
                    if path[-1][0] == 0:
                        path_totals[path] = poly_add(path_totals[path],
                                                     poly_scale(weight, mass * 2 / V**2))
                        if any(coords[a[0]][1] % 2 != coords[b[0]][1] % 2
                               for a, b in zip(path, path[1:])):
                            path_parity_counts[key] += 1
                    return
                row = matrix if j % 2 == 0 else adjoint
                for next_state, edge in row.get(path[-1], {}).items():
                    # Fix one order per visit, then restore the two target orders.
                    if next_state[1][0] < next_state[1][1]:
                        visit(path + (next_state,), poly_mul(weight, poly_scale(edge, 2)))
            for start in roots:
                if start[1][0] < start[1][1]:
                    # The starting order and the uniform parity/completion measure.
                    visit((start,), (F(1, 4),))
    combined = poly_scale(sum_polynomials(parity_totals.values()), F(1, 4))
    assert coefficients(combined) == coefficients(sum_polynomials(path_totals.values()))
    return combined, parity_totals, path_totals, path_parity_counts


def sum_polynomials(values):
    total = ()
    for value in values:
        total = poly_add(total, value)
    return total


def independent_lines(path):
    scalar = 2 / V**6
    for p in PRIMES:
        acc = F(0)
        for line in range(p + 1):
            value = F(1)
            for j, (t, active) in enumerate(path):
                hit = line == t % p
                value *= int(hit) if p in active else (Q_VISIT[j] if hit else 1)
            acc += value
        scalar *= acc / (p + 1)
    return scalar


@lru_cache(None)
def subsets(items):
    return tuple(s for size in range(len(items) + 1) for s in combinations(items, size))


def memory_history(path, forbid_promotion=False):
    def hit(particle, t):
        p, anchor = particle
        return t % p == anchor

    @lru_cache(None)
    def ghost(j, memory, births):
        t, active = path[j]
        pending_hits = tuple(particle for particle in memory if hit(particle, t))
        if j == 4:
            if pending_hits != memory:
                return F(0)
            return (-ETA_VISIT[j] / RHO) ** len(memory)
        out = F(0)
        for deaths in subsets(pending_hits):
            kept = tuple(particle for particle in memory if particle not in deaths)
            survival = (-ETA_VISIT[j] / RHO) ** len(deaths)
            survival *= (Q_VISIT[j] / RHO**2) ** (len(pending_hits) - len(deaths))
            available = tuple(p for p in PRIMES if not (births & BIT[p]))
            for created in subsets(available):
                next_memory = tuple(sorted(kept + tuple((p, t % p) for p in created)))
                # Each distinct unordered batch sums its l! orderings against 1/l!.
                factor = prod(-ETA_VISIT[j] * V * NU[p] / RHO for p in created)
                out += survival * factor * edge(j, next_memory, births | sum(BIT[p] for p in created))
        return out

    @lru_cache(None)
    def edge(j, memory, births):
        t, active = path[j]
        target, next_active = path[j + 1]
        b, = set(active) - set(next_active)
        a, = set(next_active) - set(active)
        outgoing = RHO ** sum(hit(particle, t) for particle in memory)
        anchor = next((particle for particle in memory if particle[0] == a), None)
        if anchor is not None and hit(anchor, target) and not forbid_promotion:
            remaining = tuple(particle for particle in memory if particle != anchor)
            entry, next_births = 1 / V, births
        elif not births & BIT[a]:
            remaining = memory
            entry, next_births = NU[a], births | BIT[a]
        else:
            return F(0)
        out = F(0)
        for store in (False, True):
            next_memory = tuple(sorted(remaining + (((b, t % b),) if store else ())))
            incoming = RHO ** sum(hit(particle, target) for particle in next_memory)
            out += outgoing * entry * incoming * ghost(j + 1, next_memory, next_births)
        return out

    start = path[0][1]
    scalar = 2 * prod(NU[p] for p in start) * ghost(0, (), sum(BIT[p] for p in start))
    ghost.cache_clear()
    edge.cache_clear()
    return BASE * scalar


def all_candidate_paths():
    rows = defaultdict(dict)
    for s, t in product(STATES, repeat=2):
        # Sum the four slot orders from the two projections independently of
        # the collapsed physical edge formula. The final column collects two
        # equivalent target-order entries in the symmetric subspace.
        edge = ()
        for ((d, b), (d_other, a)) in product(permutations(s[1]), permutations(t[1])):
            if d != d_other or a == b or not D0 <= d <= 2 * D0 - 1:
                continue
            determinant = t[0] - s[0]
            if determinant % d:
                continue
            signed_frequency = determinant // d - b + a
            frequency = abs(signed_frequency)
            if frequency:
                arc_coefficient = (F(0), F((-1) ** (frequency // 2), frequency)
                                   if frequency % 2 else F(0))
            else:
                arc_coefficient = (F(1, 2), F(0))
            difference = (int(signed_frequency == 0) - arc_coefficient[0], -arc_coefficient[1])
            edge = poly_add(edge, poly_scale(difference, F(2 * D0, 4 * d) * ETA[b] * ETA[a]))
        if any(edge):
            rows[s][t] = edge

    def walk(path, weight):
        if len(path) == 5:
            if path[-1][0] == 0:
                yield path, weight
            return
        for next_state, edge in rows.get(path[-1], {}).items():
            if any(len({t % p for t, active in path + (next_state,) if p in active}) > 1
                   for p in PRIMES):
                continue
            yield from walk(path + (next_state,), poly_mul(weight, edge))
    for root in STATES:
        if root[0] == 0:
            yield from walk((root,), IDENTITY)


def run():
    physical, parities, physical_paths, mixed_counts = physical_trace()
    projective_paths, memory_paths = {}, {}
    witness = ((0, (11, 13)), (143, (11, 17)), (0, (11, 13)),
               (517, (11, 17)), (0, (11, 13)))
    witness_inner = None
    tested, negative_controls = 0, 0
    for path, geometry in all_candidate_paths():
        direct = independent_lines(path)
        restated = memory_history(path)
        assert direct == restated, (path, direct, restated)
        projective_paths[path] = poly_scale(geometry, direct)
        memory_paths[path] = poly_scale(geometry, restated)
        assert coefficients(physical_paths.get(path, ())) == coefficients(projective_paths[path])
        tested += 1
        if path == witness:
            witness_inner = direct
            assert direct != memory_history(path, forbid_promotion=True) == 0
            negative_controls += 1
    assert set(physical_paths) == set(projective_paths) == set(memory_paths)
    assert witness_inner is not None and negative_controls == 1
    direct = coefficients(physical)
    line = coefficients(sum_polynomials(projective_paths.values()))
    history = coefficients(sum_polynomials(memory_paths.values()))
    residuals = tuple(tuple(x - y for x, y in zip(direct, value))
                      for value in (line, history))
    assert residuals == ((0,) * 5, (0,) * 5)
    assert all(coefficients(physical) == coefficients(value) for value in parities.values())
    mixed_paths = {
        path: value for path, value in projective_paths.items()
        if any((a[0] - b[0]) % 2 for a, b in zip(path, path[1:]))
    }
    assert witness in mixed_paths
    same_parity_only = sum_polynomials(v for p, v in projective_paths.items() if p not in mixed_paths)
    assert coefficients(same_parity_only) != coefficients(physical)
    inconsistent = witness[:3] + ((22, (11, 17)),) + witness[4:]
    assert independent_lines(inconsistent) == memory_history(inconsistent) == 0
    print('path count', tested, 'mixed physical paths by parity', mixed_counts)
    print('mixed distinct paths', len(mixed_paths))
    print('four-edge line/history residuals',
          *(tuple(str(x) for x in values) for values in residuals))
    print('total [coeff of X^0,...,X^4]', *(str(x) for x in coefficients(physical)))
    print('total coefficient approximations', *(f'{float(x):.12g}' for x in coefficients(physical)))
    print('witness', *(str(x) for x in coefficients(projective_paths[witness])))
    print('witness coefficient approximation', f'{float(projective_paths[witness][4]):.12g}')
    print('witness scalar, no promotion control', witness_inner, 0)
    # Toggle the conjugation in the adjoint after a diagonal unitary rephasing
    # by i at t=143. Correct phases telescope; omitted conjugation changes the trace.
    def gauge(t):
        return int(t == 143)
    def missing_conjugation_factor(path):
        phase = sum((1 if j % 2 == 0 else -1) * (gauge(x[0]) - gauge(y[0]))
                    for j, (x, y) in enumerate(zip(path, path[1:])))
        assert phase % 2 == 0
        return (-1) ** (phase % 4 // 2)
    wrong_adj = sum_polynomials(poly_scale(v, missing_conjugation_factor(p))
                               for p, v in projective_paths.items())
    assert coefficients(wrong_adj) != coefficients(physical)
    print('wrong adjoint control [coeff of X^0,...,X^4]',
          *(str(x) for x in coefficients(wrong_adj)))


def historical_one_edge_parity():
    """Count ordered pads in the separate, earlier one-edge parity fixture."""
    primes = (17, 19, 23, 29, 31)
    first_support = (67, 71, 73, 79)
    second_coeff = {n: (n % 5 - 2, 3 * n % 7 - 3) for n in range(17, 33)}
    second_coeff[22] = (1, -2)
    parity = Counter()
    sides = tuple(product(primes, first_support, second_coeff))
    for (a, m, n), (b, r, s) in product(sides, repeat=2):
        if a == b or s % b == 0 or n % a == 0:
            continue
        if (0, 0) in (second_coeff[n], second_coeff[s]):
            continue
        k, remainder = divmod(b * m * n - a * r * s, N)
        if remainder:
            continue
        h, rem1 = divmod(N - m * n, a)
        h_other, rem2 = divmod(N - r * s, b)
        exact = h != 0 and h == h_other and rem1 == rem2 == 0
        phase = k - b + a
        # The arc [-1/6,1/6] has coefficient 1/3 at frequency zero.
        # Otherwise factor out sqrt(3)/pi and keep its rational coefficient.
        major0 = F(1, 3) if phase == 0 else F(0)
        major1 = F((0, 1, 1, 0, -1, -1)[phase % 6], 2 * phase) if phase else F(0)
        if not (int(exact) - major0 or major1):
            continue
        pads = [p for p in primes if p not in (a, b) and n * s % p != 0]
        parity[s % 2, n % 2, exact] += len(pads) * (len(pads) - 1)
    major_mixed = parity[0, 1, False] + parity[1, 0, False]
    assert parity[0, 1, False] == parity[1, 0, False] == 22
    assert parity[0, 1, True] == parity[1, 0, True] == 0
    assert sum(parity.values()) == 92 and major_mixed == 44
    print('separate one-edge fixture mixed-parity major-only ordered edges', major_mixed)


if __name__ == '__main__':
    run()
    historical_one_edge_parity()
```


## Appendix B. Two global birth equalities

For each of the paths $(0,1,3,11,0)$ and $(0,10,6,20,0)$ the second script enumerates both the independent-line model and the memory histories. It checks that two independent shared-birth equalities give the signed rank counts $(1,-2,1)$, and that the additional three-cycle fixture gives $(1,-4,5,-2)$. Each averaged residual is zero as an exact rational number.


```python
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod

P = (3, 5, 7)
A = (3, 5, 3, 5, 3)
eta = F(1, 4)
V = sum(F(1, p) for p in P)
base = {p: 1 - 2 * eta / (p + 1) for p in P}
nu = {p: 1 / (V * (p + 1) * base[p]) for p in P}

def line_average(t):
    return prod(
        sum(prod(
            int(line == x % p) if p == a else
            1 - eta * (j in (0, 4) and line == x % p)
            for j, (x, a) in enumerate(zip(t, A)))
            for line in range(p + 1)) / F(p + 1)
        for p in P) / V**5

def histories(t):
    def step(j, memory, births, weight):
        if j == 4:
            if all(t[j] % p == line for p, line in memory):
                yield births, weight * (-eta)**len(memory)
            return
        a, b = A[j], A[j + 1]
        for k in [-1] + [i for i, (p, line) in enumerate(memory)
                         if p == b and t[j + 1] % p == line]:
            fresh = k < 0
            rest = memory if fresh else memory[:k] + memory[k + 1:]
            for stored in ((), ((a, t[j] % a),)):
                yield from step(j + 1, rest + stored,
                                births + (b if fresh else None,),
                                weight * (nu[b] if fresh else 1 / V))
    for n in range(len(P) + 1):
        for ghost in product(P, repeat=n):
            weight = nu[A[0]] * prod(-eta * V * nu[p] for p in ghost) / factorial(n)
            initial = (A[0],) + ghost + (None,) * (len(P) - n)
            yield from step(0, tuple((p, t[0] % p) for p in ghost), initial, weight)

def cycle_rank(perm):
    unseen, cycles = set(range(len(perm))), 0
    while unseen:
        i = min(unseen)
        cycles += 1
        while i in unseen:
            unseen.remove(i)
            i = perm[i]
    return len(perm) - cycles

def signs_by_rank(births):
    classes = tuple(tuple(i for i, a in enumerate(births) if a == p) for p in P)
    out = defaultdict(int)
    for images in product(*(permutations(c) for c in classes)):
        perm = list(range(len(births)))
        for domain, image in zip(classes, images):
            for i, k in zip(domain, image):
                perm[i] = k
        sign = (-1)**sum(x > y for i, x in enumerate(perm) for y in perm[i + 1:])
        r = cycle_rank(perm)
        assert sign == (-1)**r
        out[r] += sign
    return dict(out)

double = (3, None, None, None, 5, 3, 5, None)
triple = double[:-1] + (3,)
pairs = ((0, 5), (4, 6))
assert all(double[i] == double[j] for i, j in pairs)
rows = [[F(int(k == i) - int(k == j)) for k in range(len(double))]
        for i, j in pairs]
u, v = rows
assert sum(x*x for x in u) * sum(y*y for y in v) - sum(
    x*y for x, y in zip(u, v))**2 == 4  # rank of the two equality rows
assert signs_by_rank(double) == {0: 1, 1: -2, 2: 1}
assert signs_by_rank(triple) == {0: 1, 1: -4, 2: 5, 3: -2}

for t in ((0, 1, 3, 11, 0), (0, 10, 6, 20, 0)):
    weights = defaultdict(F)
    for births, weight in histories(t):
        weights[births] += weight
    assert weights[double] and weights[triple]
    ghost_bridge = (3, 5, None, None, None, None, None, None)
    assert bool(weights.get(ghost_bridge)) == (t[1] % 5 == 0)
    rank_totals = defaultdict(F)
    direct_distinct = F(0)
    for births, weight in weights.items():
        performed = [p for p in births if p is not None]
        distinct = len(performed) == len(set(performed))
        signs = signs_by_rank(births)
        assert sum(signs.values()) == distinct
        direct_distinct += distinct * weight
        for r, coefficient in signs.items():
            rank_totals[r] += coefficient * weight
    scale = prod(base.values())
    expected = line_average(t)
    residual = scale * sum(rank_totals.values()) - expected
    assert residual == scale * direct_distinct - expected == 0
    assert rank_totals[2] and scale * rank_totals[0] != expected
    print(t, "rank-2 witness", scale * weights[double],
          "independent-line average", expected, "residual", residual)
```


## References

1. C. A. Corrádi and I. Kátai, Some problems concerning the convolutions of number-theoretical functions, Archiv der Mathematik 20 (1969), 24--29. [doi:10.1007/BF01898987][p29-CK]
2. OpenAI, The Poisson--Dirichlet Law for Prime Predecessors, preprint, 24 September 2026 (reference [33] in Aquila). [Versioned preprint][p29-PD]
3. OpenAI, The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8, preprint, 30 September 2026. [Public preprint][p29-QRH]
4. OpenAI, Dirichlet nonvanishing theorem, Nonvanishing.lean in OAI/NumberTheory/DirichletL. [Lean proof source][p29-QRHLean]
5. mathcommunity, independent Comparator replay, DirichletSevenEighths.log, 26 October 2026. [Kernel acceptance record][p29-Comparator]
6. W. Aquila, Conditional results at N - p: higher divisor sums, band-prime cofactors, and a conditional reduction, Hexagon 2611.00959v1, 2026. [Version 1][p29-Aquila]
7. J. D. Lichtman, Improved bounds for the binary Chowla conjecture, arXiv:2611.28392v1, 2026. [Version 1][p29-Lichtman]
8. J. Guo, The Möbius function at N - p, version 2, 23 October 2026. For the comparison see Aquila, Section 1.4 and reference 18. [Archived version 2][p29-Guo]
9. B. Pouly, Reflected Liouville correlations and joint smoothness laws, Hexagon 2611.01210v1, 2026. [Version 1][p29-Pouly]
10. K. R. Lin, Quantitative Reflected Binary Chowla, Prime--Möbius Correlations, and Rough Parity, Zenodo, 2026. [doi:10.5281/zenodo.24635813][p29-Lin]
11. K. Ford, Sieve Methods Lecture Notes, Spring 2023, Section 4. [Theorem 4.1][p29-Ford]
12. Independent audit of The Poisson--Dirichlet Law for Prime Predecessors, report 011, 30 October 2026. [Audit report][p29-AuditPD]
13. J.-M. De Koninck, L. Germán, and I. Kátai, On the convolution of the Liouville function under the existence of Siegel zeros, Lithuanian Mathematical Journal 55 (2015), no. 3, 331--342. [doi:10.1007/s10986-015-9284-x][p29-DGK]
14. A. P. Mangerel, On a Goldbach-type problem for the Liouville function, International Mathematics Research Notices (IMRN) 2024, no. 16, 11865--11877. [doi:10.1093/imrn/rnae149][p29-Mangerel24a]
15. A. P. Mangerel, On Shusterman's Goldbach-type problem for sign patterns of the Liouville function, preprint, 2024. [arXiv:2412.17199][p29-Mangerel24b]
16. B. Pouly, Reflected sign patterns of the Liouville function at every large total, Hexagon 2610.00350v1, 2026. [Version 1][p29-PoulySign]
17. L. Meng, Liouville sign patterns in binary decompositions (Lean 4 formalization), 2026. [Repository][p29-Meng]
18. K. Krishnamoorthy, On a conjecture of Corrádi and Kátai, preprint, 2026. [arXiv:2608.13266v1][p29-Krishnamoorthy]

[p29-CK]: https://doi.org/10.1007/BF01898987
[p29-PD]: https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf
[p29-QRH]: https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026
[p29-QRHLean]: https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean
[p29-Comparator]: https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/logs/DirichletSevenEighths.log#L76-L80
[p29-Aquila]: https://hexagonmath.org/pdf/2611.00959v1
[p29-Lichtman]: https://arxiv.org/abs/2611.28392v1
[p29-Guo]: https://archive.softwareheritage.org/swh:1:cnt:481af3a5d4f923850ed07848b931c23106512d8b/
[p29-Pouly]: https://hexagonmath.org/2611.01210v1
[p29-Lin]: https://doi.org/10.5281/zenodo.24635813
[p29-Ford]: https://ford126.web.illinois.edu/sieve2023.pdf#page=45
[p29-AuditPD]: https://github.com/kusasyu36/openai-math-audit/blob/main/audits/011/REPORT.md
[p29-DGK]: https://doi.org/10.1007/s10986-015-9284-x
[p29-Mangerel24a]: https://doi.org/10.1093/imrn/rnae149
[p29-Mangerel24b]: https://arxiv.org/abs/2412.17199
[p29-PoulySign]: https://hexagonmath.org/pdf/2610.00350v1
[p29-Meng]: https://github.com/lsmeng/liouville-sign-patterns
[p29-Krishnamoorthy]: https://arxiv.org/abs/2608.13266v1
