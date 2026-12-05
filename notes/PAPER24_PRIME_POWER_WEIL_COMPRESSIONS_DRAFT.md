# Prime-Power Weil Compressions: Short-Window Recovery, Spectral Moments, and Congruence Depth

## Abstract

We compute the split four-dimensional Weil compression to unit norm slots modulo an odd prime power. Its primitive-conductor block is a scaled unitary Mellin permutation, and its opposite-sign block is a twisted Kloosterman convolution at a lower modulus. From depth three onward, unit Bruhat elements on the primitive block recover the fixed short-window identity with optimal coefficient mass of order the modulus. The synchronously growing window has an operator-norm obstruction to this recovery, and the low block determines its norm and fourth-trace scales. In the balanced window a valuation-sensitive lattice estimate gives the unconditional norm exponent \(9/16\). In the fixed window averaging only the top two digits gives a fourth-trace bound and the Marchenko–Pastur second moment for the normalized squared singular values of the scaled operator \(H_b\). At depth three, a common projection of the signed phase sets gives the unconditional fixed-frequency bound \(\|PT_bP\|\ll p^{1-1/15}/p^3\) for every unit frequency, with an elementary \(1/18\) saving obtained before applying the rational-function Weil estimate. At fixed \(p\) the maximum over frequencies at growing even depth attains the limiting scale \(2(p-1)/p^k\). The squarefree tensor identity and the congruence projection in the adelic Weil model give exact extensions of these finite results.

## 1. Introduction: Three Window Regimes and Seven Main Theorems

Let \(p\) be an odd prime, \(q=p^k\) with \(k\ge2\), and \(N\) a positive even integer with \(1\le r=v_p(N)\le k-1\). Write \(\ell=k-r\), \(\nu=N/p^r\), \(A=\mathbb Z/q\mathbb Z\), \(G=A^\times\), \(\phi=|G|\), and \(e_m(t)=\exp(2\pi it/m)\). Finite Hilbert spaces have counting measure and inner products conjugate linear in the first argument. In the convention of Papers 14 and 15 [P14, P15], \(V_A=A^2\oplus A^2\), \(Q(x,y)=x\cdot y\), and \(B((x,y),(x',y'))=x\cdot y'+x'\cdot y\). The slot \(M\in G\) has \(\phi^2\) points, parametrized by the two unit coordinates of \(x\). Define
$$
\begin{gathered}
c_M=\phi^{-1}\mathbf1_{\{x_1y_1=M,\ x_2y_2=N-M\}},\qquad
C\delta_M=c_M,\qquad C^*C=I,\\
(\mathcal F_b f)(v)=q^{-2}\sum_{v'\in V_A}e_q(-bB(v,v'))f(v'),
\qquad T_b=C^*\mathcal F_b C,\qquad b\in G .
\end{gathered}\tag{1}
$$
The Fourier operator is unitary by orthogonality for the invertible pairing \(B\). Its adjoint differs from it by reflection, which fixes every \(c_M\). The kernel of \(T_b\) is symmetric and real by this same reflection.

The slot fiber projections are
$$
(E_j f)(M)=p^{-(k-j)}\sum_{\substack{L\in G\\L\equiv M\bmod p^j}}f(L)
\ (1\le j\le k),\qquad E_0 f=\phi^{-1}\sum_{L\in G}f(L),\qquad E_k=I .
\tag{2}
$$
Set \(D_k=I-E_{k-1}\). When \(N<q\), let \(P\) be the coordinate projection onto the image in \(G\) of
$$
I_N=\{M\in\mathbb Z:1\le M<N,\ M\equiv1\bmod2,\ p\nmid M\}.
\tag{3}
$$
Write \(I_P\) for the identity on the window and \(H_b=P D_k T_b D_k P\). In each of our windows \(N=2p^a\); \(M=p^a+2s\) identifies \(I_N\) with \(0<|s|\le(p^a-1)/2\), \(p\nmid s\). Both \(M\) and \(s\) give one representative of each unit residue modulo \(p^a\). The ambient decomposition requires only \(p\mid N\) and \(p^k\nmid N\).

**Theorem 1 (Stationary phase and conductors).** The primitive block of \(T_b\) is \(q^{-1/2}\) times an explicit unitary Mellin monomial operator on \(D_k\). The opposite-sign block on \(E_\ell\) is the direct sum of two twisted Kloosterman convolutions. The entire intermediate space \((E_{k-1}-E_\ell)\ell^2(G)\) is in the kernel. For a root-unipotent frequency of conductor \(p^j\), \(j\ge2\), the slot mass is \((E_j-E_{j-1})/\varphi(p^j)\). Equation (17) treats the two bottom conductors.

**Theorem 2 (Fixed recovery and synchronous rigidity).** For \(N=2p\), \(k\ge3\), unit big-cell primitive blocks recover \(I_P\) exactly with coefficient mass \(\asymp q\). For \(N=2p^{k-1}\), \(k\ge3\), the distance from \(I_P\) to their span is at least \(1/2\). When \(k\ge4\) in the synchronous window,
$$
\|PT_1P\|\asymp p^{-3/2},\qquad
\operatorname{Tr}((PT_1P)^4)\asymp p^{-5}.
\tag{4}
$$

**Theorem 3 (Balanced supercontraction).** For \(q=p^{2h}\), \(N=2p^h\), \(h\ge1\), one has \(\|PT_bP\|\ll_\varepsilon q^{-9/16+\varepsilon}\), uniformly in \(p,h\) and \(b\in G\).

**Theorem 4 (Two-digit mean).** Let \(N=2p\), \(k\ge3\), \(d=p-1\), and let \(b\) be uniform on \(b_0+p^{k-2}\mathbb Z/q\mathbb Z\) with \(b_0\in G\). Uniformly in \(k,b_0\),
$$
\begin{gathered}
\mathbb E_b\operatorname{Tr}((PT_bP)^4)\ll p^3/q^4,\qquad
(\mathbb E_b\|PT_bP\|^4)^{1/4}\ll p^{3/4}/q,\\
\mathbb E_b\!\left[\frac{d\operatorname{Tr}(H_b^4)}
{(\operatorname{Tr}(H_b^2))^2}\right]=2+O\!\left(\sqrt{\log p/p}\right).
\end{gathered}\tag{5}
$$

**Theorem 5 (Squarefree product).** At modulus \(Q^2\), with \(Q>1\) odd squarefree and \(N=2Q\), the ambient compression factors by CRT and the mixed-conductor slot masses factor as in (57). Approximate recovery satisfies the first coefficient-mass bound of (58) for every odd squarefree \(Q>1\), and satisfies the second and third bounds of (58) (along with the all-high sector obstruction \(1/2\)) for every odd squarefree \(Q\ge11\) (in particular, every composite odd squarefree \(Q\)). Exact short recovery through the all-low family has coefficient mass at most \(Q^2\).

**Theorem 6 (Congruence depth).** In the adelic split Weil cell the local principal congruence idempotent \(e_j\) satisfies \(e_jC=CE_j\) for \(\ell\le j\le k\), and \(e_jC=0\) for \(j<\ell\). Spherical Hecke operators at \(p\) annihilate the slots. The ramified Weyl transforms of the idempotent differences select the filtration by pointwise fixers of Bruhat–Tits spheres.

**Theorem 7 (Unconditional pointwise fixed-frequency power saving at depth \(k=3\)).** Let \(N=2p\), \(q=p^3\) (the first non-balanced depth for the fixed window \(N=2p\), since \(k=2\) is covered by the balanced case \(h=1\) of Theorem 3), and \(b\in(\mathbb Z/p^3)^\times\). In either square class the signed phase sets \(V_{\mathrm h}\) and \(V_{\mathrm l}\) project injectively onto the same set \(W\) in (37). Their third additive energies are at most \(E_3(W)\). An algebraic argument in a five-dimensional quotient lattice gives \(E_3(W)\ll p^{7/2}\) and \(\|PT_bP\|\ll p^{1-1/18}/p^3\). Using in addition the classical rational-function Weil bound gives \(E_3(W)\ll p^{17/5}\) and \(\|PT_bP\|\ll p^{1-1/15}/p^3\). Both bounds are uniform in the unit \(b\), including \(b=1\).

At fixed \(p\), Proposition 7.1 identifies the obstruction when depth and frequency can both vary. Along even depths, \(p^k\max_b\|PT_bP\|\) converges to \(2(p-1)\), with the maximum over unit frequencies. The obstruction concerns simultaneous uniformity in depth and frequency.

The fixed window retains one slot per nonzero residue modulo \(p\). Its stationary phase modulo \(p^3\) separates the diagonal from the products that coincide at depth two. Balanced windows use injectivity of modular square roots at the square-root modulus. In the synchronous window there are \(p^{k-2}\) representatives per nonzero residue modulo \(p\), and the low block then carries the dominant singular values.

The stationary phase belongs to Cochrane's prime-power theory [Coh], and the finite Weil setting to the local-ring theory of Cliff, McNeilly and Szechtman [CMS]. The root-difference argument extends the lattice mechanism in [KSSZ, P15]. Baier and Blomer–Pascadi study related bilinear scalar sums [Bai, BP]. Katz supplies the finite-field twisted estimate [Kat]. The path laws of Ricotta–Royer and Milićević–Zhang treat partial sums and scalar correlations [RR, MZ]. The present observable is the spectrum of a slot operator, and its mean uses a single residue class of Fourier frequencies. The quantum-chaos comparison is motivated by Kurlberg–Rudnick and Rudnick–Sarnak [KR, RS]. The new steps here are the arbitrary-depth shell chart, the depth-three recovery, the valuation reduction for balanced windows, the two-digit moment count, the fixed-frequency quotient-lattice energy estimate, and the induced congruence filtration. The proofs use orthogonality, stationary phase, lattice counting and finite operator identities.

## 2. Exact Stationary Phase, Conductor Onion Split, and Root-Unipotent Mass

### 2.1. Odd and even depth

For a unit \(D\), put \(K_b(D)=\sum_{u\in G}e_q(-b(u+D/u))\). Pairing points in the first plane with unit \(x\)-coordinates \(v,w\) gives the phase \(-b(u+ML/u)\) with \(u=Lv/w\). Each \(u\) arises \(\phi\) times. Apply this in both planes to cancel the two factors \(\phi^{-1}\) from the slot indicators. Thus
$$
T_b(M,L)=q^{-2}K_b(ML)\,K_b((N-M)(N-L)).
\tag{6}
$$
A unit square modulo \(p\) has exactly two roots modulo every \(p^k\). From a root \(x_0\) modulo \(p^i\) the next equation for \(x_0+p^i t\) is linear in \(t\bmod p\) with unit coefficient \(2x_0\). Neither square in (6) is soluble when \(ML\) is a nonsquare modulo \(p\).

Let \(f(u)=-b(u+D/u)\). At even depth \(k=2m\) split \(u=v+p^mt\) and sum over \(t\bmod p^m\). The phase is \(f(v)+p^mt f'(v)\), so the inner sum vanishes unless \(v^2=D\bmod p^m\). At a critical residue the value can be evaluated at the full root \(x\). At odd depth \(k=2m+1\), \(m\ge1\), use \(u=v+p^{m+1}t\) with \(t\bmod p^m\). Orthogonality gives the same critical condition modulo \(p^m\). The remaining \(v\bmod p^{m+1}\) over the critical residue are \(x+p^ms\), \(s\bmod p\). At the full root the linear term vanishes, the quadratic term is \(-bp^{2m}s^2/x\), and the cubic remainder vanishes since \(3m\ge2m+1\). With \(G_p(c)=\sum_{s\bmod p}e_p(cs^2)\), this proves
$$
K_b(D)=
\begin{cases}
p^m\displaystyle\sum_{x^2=D}e_q(-2bx),& k=2m,\\[4pt]
p^m\displaystyle\sum_{x^2=D}e_q(-2bx)G_p(-b/x),& k=2m+1 .
\end{cases}\tag{7}
$$
Write \(\eta\) for the quadratic character modulo \(p\). Counting preimages of squaring gives \(G_p(c)=\eta(c)G_p(1)\) for units \(c\). The substitution \((s,t)\mapsto(s-t,s+t)\) gives \(|G_p(1)|^2=p\); conjugation yields \(G_p(1)^2=\eta(-1)p\). Pair \(x^2=ML\) with the root \(y^2=(N-M)(N-L)\) having \(y\equiv x\bmod p\). At odd depth the products of Gauss factors at \((x,y)\) and \((x,-y)\) are \(p\eta(-1)\) and \(p\), respectively. With \(\sigma_k=1\) for even \(k\) and \(\sigma_k=\eta(-1)\) for odd \(k\), we get
$$
T_b(M,L)=q^{-1}\sum_{x^2=ML}
\{\sigma_k e_q(-2b(x+y))+e_q(-2b(x-y))\}.
\tag{8}
$$
Denote the same-sign and opposite-sign terms by \(T_b^{\mathrm{hi}}\) and \(T_b^{\mathrm{lo}}\), respectively.

### 2.2. Hyperbolic coordinates and Mellin action

Fix a representative \(\kappa\) of a square class modulo \(p\). Choose \(s^2=M/\kappa\), \(t^2=(M-N)/\kappa\), \(t\equiv s\bmod p\), with a single simultaneous sign ambiguity. Put \(a=N/(4\kappa)\), \(z=(s+t)/2\). Since \((s-t)(s+t)=N/\kappa\),
$$
s=z+a/z,\qquad t=z-a/z,\qquad M=\kappa(z+a/z)^2.
\tag{9}
$$
Conversely every unit \(z\) gives such a pair. The construction commutes with reduction at all depths \(j\ge1\). On this class \(f(M)\mapsto f(M(z))/\sqrt2\) is an isometry to the even subspace of \(\ell^2(G)\) and takes fiber averages to averages over the corresponding multiplicative kernels. For coordinates \(z,w\) of \(M,L\), respectively, use \(x=\kappa s_Ms_L\), \(y=\kappa t_Mt_L\). Then
$$
x+y=2\kappa(zw+a^2/(zw)),\qquad x-y=(N/2)(z/w+w/z).
\tag{10}
$$
Summing over both signs of \(w\) accounts for the two contributions in each part of (8). The kernels on even functions, with counting measure on \(G\), are
$$
\frac{\sigma_k}{q}e_q(-4b\kappa(zw+a^2/(zw))),\qquad
\frac1q e_{p^\ell}(-b\nu(z/w+w/z)).
\tag{11}
$$
The first sends the normalized even character \(\chi/\sqrt\phi\) to \((\sigma_k/q)\mathcal G_b(\chi)\chi^{-1}/\sqrt\phi\), where
$$
\mathcal G_b(\chi)=\sum_{u\in G}\chi(u)e_q(c(u+a^2/u)),\qquad c=-4b\kappa .
\tag{12}
$$
For an imprimitive \(\chi\), on the lifts \(u_0+p^{k-1}t\) the character is constant and the phase varies by \(cp^{k-1}t(1-a^2/u_0^2)\). The coefficient after dividing by \(p^{k-1}\) is a unit, so the sum vanishes. For a primitive \(\chi\), square the modulus in (12), putting \(v=u/u'\). The phase of the inner sum over \(u'\) is
$$
c(v-1)\bigl(u'-a^2/(vu')\bigr).
\tag{13}
$$
If \(v\ne1\) and \(d_v=v_p(v-1)\le k-2\), divide the phase by \(p^{d_v}\) and sum the last digit at modulus \(p^{k-d_v}\). The derivative is a unit since \(p\mid a\), and the sum vanishes. At \(v=1+p^{k-1}t\), \(t\not\equiv0\bmod p\), it equals \(-p^{k-1}\) by the additive sum over nonzero residues. At \(v=1\) it equals \(\phi\). The sum of a primitive \(\chi\) on \(1+p^{k-1}A\) is zero, so the sum over its nonidentity points is \(-1\). Thus \(|\mathcal G_b(\chi)|^2=\phi+p^{k-1}=q\). This proves the monomial assertion with unit-modulus multiplier \(\sigma_k q^{-1/2}\mathcal G_b(\chi)\).

The second kernel in (11) is constant on \(p^\ell\)-fibers. In the orthonormal fiber basis its scalar is \(p^{-\ell}\) because a fiber has \(p^{k-\ell}\) lifts. The eigenvalues of the resulting even convolution are
$$
p^{-\ell}\sum_{u\bmod p^\ell}^{\times}\chi(u)^{-1}
e_{p^\ell}(-b\nu(u+u^{-1})),\qquad \chi(-1)=1 .
\tag{14}
$$
Characters of conductor dividing \(p^j\) span \(E_j\) on each class for \(j\ge1\). This proves \(T_b^{\mathrm{hi}}=D_kT_bD_k\), \(T_b^{\mathrm{lo}}=E_\ell T_bE_\ell\), and the entire intermediate zero block. Both summands are self-adjoint. At \(\ell=1\), the eigenvalues in (14) are at most \(2p^{-1/2}\) in modulus. Indeed \(x=-b\nu u,\ y=-b\nu/u\) gives the rank-two sum at \(xy=(b\nu)^2\ne0\), to which [Kat, Theorem 4.1.1] applies.

### 2.3. Root-unipotent mass

Put \(Jx=(x_2,-x_1)\), \(h(u)(x,y)=(x,y+uJx)\), and \(\rho(h(u))f=f\circ h(-u)\). This action preserves \(B\) and \(Q\). Let \(U_c=q^{-1}\sum_{u\in A}e_q(-cu)\rho(h(u))\), the orthogonal additive character projector. For each point in slot \(L\), the unique translation parameter taking it into slot \(M\) under pullback is \(u=(L-M)/(x_1x_2)\). The product \(x_1x_2\) runs through the units with multiplicity \(\phi\). Writing \(\operatorname{Ram}_m(v)=\sum_{d\bmod m}^\times e_m(dv)\), we obtain
$$
(C^*U_c C)(L,M)=\frac{\operatorname{Ram}_q(c(L-M))}{q\phi},\qquad
\operatorname{Ram}_{p^j}(v)=p^j\mathbf1_{p^j\mid v}-p^{j-1}\mathbf1_{p^{j-1}\mid v}.
\tag{15}
$$
The second identity subtracts the sum over multiples of \(p\) from the complete additive sum. If the conductor is \(p^j\), \(j\ge1\), the first Ramanujan sum equals \(p^{k-j}\operatorname{Ram}_{p^j}(L-M)\). Comparing the entries with (2) gives
$$
C^*U_c C=\frac{E_j-E_{j-1}}{\varphi(p^j)}\qquad(2\le j\le k).
\tag{16}
$$
The bottom cases, using the actual unit fiber size \(\phi\) for \(E_0\), are
$$
C^*U_c C=\frac{E_1-E_0}{p-1}+\frac{E_0}{p(p-1)}\quad(j=1),
\qquad C^*U_0 C=(1-1/p)E_0.
\tag{17}
$$
For \(j\ge2\), let \(U^{(j)}\) sum the projections of conductor \(p^j\). Then \(C^*U^{(j)}C=E_j-E_{j-1}\). On the indicated slot subspace \(\|U^{(j)}Cf\|=\|Cf\|\) implies \(U^{(j)}Cf=Cf\), and on its complement that norm is zero. Hence \(U^{(j)}C=C(E_j-E_{j-1})\). Every \(U_c\) commutes with the Weyl transform since the root action preserves \(B\). In particular summing primitive root pairings recovers the primitive Weyl pairing of [P14] at depth two.

## 3. Depth-Three Exact Recovery and Synchronous Window Rigidity

### 3.1. Big cell and diagonal separation

Use the split Weil representation with \(\rho(n(u))f=e_q(uQ)f\), \(\rho(a(b))f(v)=f(bv)\), and \(\rho(w)=\mathcal F_1\), where \(n(u)\) is upper unipotent, \(a(b)=\operatorname{diag}(b,b^{-1})\), and \(w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\). These conventions also follow from partial Fourier transformation in §9. A matrix \(g=\left(\begin{smallmatrix}A_0&B_0\\ C_0&D_0\end{smallmatrix}\right)\) in the big cell has \(C_0\in G\). Direct multiplication gives
$$
g=n(A_0/C_0)a(C_0^{-1})w n(D_0/C_0),\qquad
C^*\rho(g)C=e_q(N(A_0+D_0)/C_0)T_{C_0^{-1}}.
\tag{18}
$$
Thus unit frequencies span the big-cell primitive compressions, with the same coefficient cost, since the shell scalar has modulus one and each frequency itself occurs. Coefficient mass is the sum of absolute values of coefficients, with no positivity restriction.

Let \(N=2p\), \(M=p+2s\), \(L=p+2t\). For each same-sign root pair let \(R=(x+y)/4\). Then \(x-y=p(s+t)/R\). Squaring both identities and using \(2(x^2+y^2)=16st+4p^2\) gives
$$
4(4R^2-p^2)(R^2-st)+p^2(s-t)^2=0\qquad\text{in }A .
\tag{19}
$$
If \(R\equiv u\bmod p^2\) for an integer \(|u|<3p/4\), then \(p\nmid u\), and reduction gives \(st\equiv u^2\bmod p^2\). The bound \(|st-u^2|<p^2\) makes this an integer equality. If \(R=u\bmod q\), reduction modulo \(p^3\) then gives \(s=t\bmod p\), hence \(s=t\). On a diagonal \(R\) is exactly \(\pm s\), because one can use \(x=M,\ y=M-N\).

Choose \(m_0\in(\mathbb Z/p)^\times\) with \(-32m_0\) nonsquare and set \(\lambda=1+m_0 p^{k-1}\) in \(A\). No actual high root equals \(\lambda u\) for a unit integer \(|u|<3p/4\). For \(k=3\), the equality \(st=u^2\) and (19) would give \((s-t)^2=-32m_0u^4\bmod p\), which is impossible. For \(k\ge4\), reduction modulo \(p^3\) forces \(s=t\), as before. Then \(s=\pm u\) as integers, so the exact diagonal roots \(\pm u\) would include \(\lambda u\). This is impossible for a unit \(u\) because \(\lambda\ne1\) and \(\lambda\not\equiv-1\bmod p\).

### 3.2. Exact synthesis with bounded Fourier mass

Take an even smooth function \(f_0\) on the real line that is one on \([-1/2,1/2]\) and supported in \((-3/4,3/4)\). On \(A\) put \(B_0(u)=f_0(u/p)\) for the centered integer representative \(u\). Set \(F(u)=B_0(u)-B_0(\lambda^{-1}u)\). By the previous argument \(F\) is one on both signed diagonal roots and zero on every off-diagonal root. Nonunit \(u\) cannot appear as a high root. Define its Fourier coefficients by
$$
\widehat F(v)=q^{-1}\sum_{u\bmod q}F(u)e_q(vu),\quad
F(R)=\sum_{v\bmod q}\widehat F(v)e_q(-vR),\quad
c_b=\frac{q}{2\sigma_k}\widehat F(8b).
\tag{20}
$$
For \(p\mid v\) one has \(\lambda v=v\bmod q\), so \(\widehat F(v)=0\) by the change of variable \(u=\lambda u'\). Equation (8) now gives \(\sum_{b\in G}c_b H_b=I_P\).

To bound the mass, first \(|\widehat B_0(v)|\ll p/q\) by support. The sum of absolute second differences of \(B_0\) is \(O(p^{-1})\), by integrating the bounded second derivative of \(f_0\) over each unit-step difference and using the \(O(p)\) supported terms. Two finite summations by parts and \(|1-e_q(v)|\gg |v|/q\) for centered \(v\) give \(|\widehat B_0(v)|\ll q/(p|v|^2)\) for \(v\ne0\). Splitting the sum at \(q/p\) gives \(\sum_v|\widehat B_0(v)|\ll1\). Dilation permutes Fourier indices and hence \(\sum_b|c_b|\ll q\). Every big-cell primitive kernel at a diagonal has modulus at most \(2/q\) by (8) and (18). Testing a diagonal in an approximation of error \(\varepsilon_0<1\) gives
$$
\sum_g|c_g|\ge (1-\varepsilon_0)q/2.
\tag{21}
$$
The same coefficients annihilate the low block as well. Indeed, its signed root variable \((x-y)/4\) belongs to \(pA\), where \(B_0\) is supported only at zero and the dilation fixes zero, so \(F\) vanishes there. The lower bound is optimal in order for exact primitive recovery. Since the short projection of \(D_k\) is \((1-1/p)I_P\) in the fixed window, exact recovery of that target follows as well. This eliminates the depth-two short primitive obstruction for both normalizations.

### 3.3. Synchronous obstruction and fourth trace

Let \(N=2p^{k-1}\) and use \(s=(M-p^{k-1})/2\), \(t=(L-p^{k-1})/2\). Since \(N^2=0\) in \(A\), the signed high roots \(R=(x+y)/4\) satisfy \(R^2=st\). One way to see this is to replace \(p\) with \(p^{k-1}\) in (19) and divide by \(16R^2\). Both sides have exactly two roots when the class matches. The centered slots \(s=1,2,4\) all occur, since \(p^{k-1}\ge9\). The \((2,2)\) entry and the \((1,4)\) entry of every primitive big-cell matrix coincide. Writing \(v\) for the common entry of a linear combination, the operator-norm error against \(I_P\) is at least \(\max(|1-v|,|v|)\ge1/2\).

For comparison, the comparison target in [P15] is the compressed primitive projector. In the synchronous window it is \(\alpha I_P\), \(\alpha=1-1/p\), because the window is bijective modulo \(p^{k-1}\). The single collision gives \(\alpha/2\) for that target. For \(p\ge5\), the slots \(1,2,4,8\) occur and the two collisions \(h_{22}=h_{14}=u\), \(h_{44}=h_{28}=v\) imply a stronger bound \(\alpha/\sqrt2>1/2\). Indeed the row errors for rows \(2,4\) dominate \((|\alpha-u|^2+|v|^2)^{1/2}\) and \((|\alpha-v|^2+|u|^2)^{1/2}\) by symmetry, and the sum of the two squared quantities is at least \(\alpha^2\). The indices of these entries denote the centered slot values.

The distinction between targets is already necessary for \(p=3,k=3\). The two classes of centered slots are \((1,-2,4)\) and their negatives, with possible products \(1,-2,4,-8,16\). Prescribe primitive entries \(2/3\) at products \(1,16\), \(1/3\) at \(4\), and zero at \(-2,-8\). They are realizable: the corresponding signed roots modulo \(27\) are \(\pm1,\pm5,\pm2,\pm10,\pm4\), and every fiber modulo \(9\) has an unused root residue. Extend the even function of the signed root by using the unused residues to set each fiber sum to zero, choosing paired extensions on opposite fibers and zero on the fiber of zero. Its additive Fourier coefficients are then supported on units. Multiplying those coefficients by \(q/(2\sigma_k)\), with the frequency rescaling in (20), gives the prescribed entries. On either three-slot class the error against \((2/3)I_P\) has a middle diagonal of \(1/3\) and opposing off-diagonal entries \(-1/3\), and its norm is \(1/3\). This attains the one-collision lower bound at these parameters.

For the norm and trace, set \(L_1=PT_1^{\mathrm{lo}}P\). In the short space the subspace constant on each residue modulo \(p\) has orthonormal basis of normalized indicators of cardinality \(p^{k-2}\). The matrix of \(L_1\) there is \(p^{-1}\) times the level-\(p\) convolution of (14), because the ambient fiber has \(p^{k-1}\) points. On its orthogonal complement \(L_1=0\). Let \(K_\chi=\sum_{u\bmod p}^\times\chi(u)^{-1}e_p(-\nu(u+u^{-1}))\), \(\nu=2\). Parseval over the even characters gives
$$
\frac{1}{(p-1)/2}\sum_{\chi\ {\rm even}}|K_\chi|^2
=2\sum_{u\bmod p}^{\times}\cos^2(2\pi\nu(u+u^{-1})/p)
=p-1+\sum_{u\bmod p}^{\times}e_p(2\nu(u+u^{-1})).
\tag{22}
$$
The first equality uses quotienting by \(\pm1\), with kernel \(2\cos(2\pi\nu(u+u^{-1})/p)\). Katz bounds the last sum by \(2\sqrt p\), and the left side is positive even at every small odd prime because no cosine of an integral phase at odd modulus vanishes. Thus the mean is \(\asymp p\) uniformly. The nonzero block eigenvalues are the multiset \(p^{-2}K_\chi\), repeated across the two classes, with possible zero eigenvalues included. By Katz, the norm is \(O(p^{-3/2})\). By (22) and Cauchy–Schwarz on at most \(p-1\) eigenvalues, \(\operatorname{Tr}(L_1^2)\asymp p^{-2}\), \(\|L_1\|\gg p^{-3/2}\), and \(\operatorname{Tr}(L_1^4)\asymp p^{-5}\).

By Theorem 1 the compressed high norm is at most \(q^{-1/2}\), and its entry bound \(2/q\) gives \(\operatorname{Tr}(H_1^2)\ll p^{-2}\) because \(d=\varphi(p^{k-1})\le p^{k-1}\). Consequently
$$
\operatorname{Tr}(H_1^4)\le\|H_1\|^2\operatorname{Tr}(H_1^2)\ll p^{-k-2}.
\tag{23}
$$
The forward and reverse triangle inequalities for the operator and Schatten \(4\)-norms now give (4) for all \(k\ge4\) except possibly finitely many pairs \(p,k\). In fact the high-to-low ratios are bounded by constants times \(p^{(3-k)/2}\) and \(p^{(3-k)/4}\), respectively. To include the exceptional finite set, each diagonal of \(PT_1P\) by (8) is \(2/q\) times \(\sigma_k\cos(4\pi(2M-N)/q)+\cos(4\pi N/q)\). If \(\sigma_k=1\), two cosines at odd modulus cannot sum to zero, by the cosine sum identity. If \(\sigma_k=-1\), equality would force \(2M-N\equiv\pm N\bmod q\), impossible since \(p\nmid M\). The norm and fourth trace are positive for each remaining pair, and a finite minimum completes the uniform claim.

## 4. Balanced Even-Depth Supercontraction via Valuation-Reduced Root Differences

Put \(H=p^h\), \(q=H^2\), \(N=2H\). For each square class \(\kappa\) of the centered slots \(s=(M-H)/2\), take
$$
S_\kappa=\{u\bmod q:\ \kappa u^2=s\bmod q\text{ for some }0<|s|\le(H-1)/2,\ p\nmid s\}.
\tag{24}
$$
The set is symmetric under sign. Reduction \(S_\kappa\to(\mathbb Z/H)^\times\) is bijective: any unit \(u_0\bmod H\) determines the sole representative \(s\), and its root lifts uniquely. Since \(N^2=0\bmod q\), the signed roots of \((x+y)/4\) are \(\pm\kappa uv\) on the respective class and there are no entries between classes. As in §2, the even lift with factor \(1/\sqrt2\) identifies the short high block with \(q^{-1/2}\) times the even restriction of
$$
B_\kappa(u,v)=q^{-1/2}e_q(-8b\kappa uv),\qquad u,v\in S_\kappa .
\tag{25}
$$

### 4.1. A valuation-reduced root count

Fix \(S=S_\kappa\) and \(\Delta\ne0\bmod q\). Write \(R(\Delta)=|\{u\in S:u+\Delta\in S\}|\). If \(v=v_p(\Delta)\ge h\), injectivity modulo \(H\) gives \(R(\Delta)=0\). Otherwise take \(\Delta=p^vD\) with \(D\) a unit. For a counted pair let \(s,s'\) be the centered representatives of \(\kappa u^2,\kappa(u+\Delta)^2\). Then \(p^v\mid s'-s\). Put \(X=(s'-s)/p^v\), \(Y=2(s+s')\), \(\lambda_0=\kappa D^2\), \(m=p^{2h-2v}\). Expansion yields
$$
X\equiv2\kappa Du+p^v\lambda_0\bmod p^{2h-v},
\qquad
X^2+p^{2v}\lambda_0^2\equiv\lambda_0Y\bmod m,\qquad
|X|\ll H/p^v,\quad |Y|\ll H .
\tag{26}
$$
For the second congruence, start with \((s'-s-\kappa\Delta^2)^2=4\kappa\Delta^2s\bmod q\), then expand and divide by \(p^{2v}\). By the first congruence \(X\) fixes \(u\bmod p^{2h-v}\), hence fixes \(u\in S\) by injectivity modulo \(H\). In particular we only count the pairs constructed from roots, even if \(Y\)'s range is longer than the reduced modulus.

Subtract the second congruence of (26) between two solutions. The differences \((X_1^2-X_2^2,Y_1-Y_2)\) belong to \(\mathcal L=\{(a,b)\in\mathbb Z^2:a\equiv\lambda_0 b\bmod m\}\), whose index is \(m\). They lie in a centered box of dimensions \(O(m)\times O(H)\). If this box contains two linearly independent lattice vectors, rescale it to a unit square. The lattice then has determinant \(\delta\asymp H^{-1}\). A shortest nonzero vector has length \(l=O(1)\) and is primitive, hence extends to a basis. Lines parallel to it and meeting the lattice have spacing \(\delta/l\), which is \(O(1)\) because the square contains a vector independent of the shortest one. The square meets \(O(1+l/\delta)\) such lines, each with \(O(1+1/l)\) points. The product is \(O(\delta^{-1})=O(H)\).

For a nonzero first coordinate \(a\), the factorization \((X_1-X_2)(X_1+X_2)=a\) gives \(O(\tau(|a|))=O_\varepsilon(H^\varepsilon)\) choices, each fixing both pairs. Here \(\tau(n)\ll_\eta n^\eta\) follows from the prime-power formula: for sufficiently large primes \(l\), \(e+1\le l^{\eta e}\), and the finitely many smaller primes each have bounded \((e+1)l^{-\eta e}\). If \(a=0\) there are at most two choices of \(X_2\) for each \(X_1\). Thus the rank-two case gives \(R(\Delta)^2\ll_\varepsilon H^{1+\varepsilon}+R(\Delta)\).

In the other case all points \((X^2,Y)\) lie on one affine line or coincide. A vertical line fixes \(X^2\), leaving at most two pairs. A horizontal line fixes \(Y\) and hence \(X^2\bmod m\); its range is \(O(m)\), giving \(O(1)\) values of \(X\). For a non-axis line take a primitive integral direction \((a,b)\) and a point \((X_0^2,Y_0)\). Then \(A_0=|a|\ll m\) because a nonzero difference is an integer multiple of \((a,b)\). We have \(X^2\equiv X_0^2\bmod A_0\), and the range of \(X^2\) has length \(O(HA_0/|b|)\). Every such \(X\) satisfies \(X\equiv X_0\bmod A_1\), \(X\equiv-X_0\bmod A_2\) for some \(A_1A_2=A_0\): allocate each prime exponent between the two divisible factors \(X-X_0,X+X_0\). For each allocation \(X\) runs in at most one class with spacing \(\operatorname{lcm}(A_1,A_2)\ge\sqrt{A_0}\). For each sign of \(X\) its available interval has length \(O(\sqrt{HA_0/|b|})\), since \(\sqrt{y+z}-\sqrt y\le\sqrt z\) for \(y,z\ge0\). Summing over \(O_\varepsilon(H^\varepsilon)\) allocations gives \(R(\Delta)\ll_\varepsilon H^{1/2+\varepsilon}\). In both ranks, with exponents relabeled, we obtain
$$
R(\Delta)^2\ll_\varepsilon H^{1+\varepsilon}+R(\Delta)\qquad(\Delta\ne0).
\tag{27}
$$

### 4.2. Fourth trace and the low convolution

Let \(\widehat{\mathbf1_S}(\xi)=\sum_{v\in S}e_q(-\xi v)\). Directly computing the entries of \(BB^*\), using \(R(0)=|S|\) and unnormalized Plancherel, gives
$$
\begin{aligned}
\|B_\kappa\|^4&\le\operatorname{Tr}((B_\kappa B_\kappa^*)^2)
=q^{-2}\sum_{\Delta\bmod q}R(\Delta)
|\widehat{\mathbf1_S}(8b\kappa\Delta)|^2\\
&\le q^{-2}\bigl(|S|^3+\max_{\Delta\ne0}R(\Delta)\,q|S|\bigr)
\ll_\varepsilon H^{-1/2+\varepsilon}.
\end{aligned}\tag{28}
$$
The restriction to even functions can only reduce the norm, and (25) contributes \(q^{-1/2}\) to the fourth root. Since \(H=q^{1/2}\), the high block is \(O_\varepsilon(q^{-9/16+\varepsilon})\).

Here \(\ell=h\). There is one selected representative per fiber modulo \(H\), so compressing the low block contributes an additional \(H^{-1}\) to its norm. If \(h=1\), Katz gives \(O(H^{-3/2})\) after this compression. If \(h\ge2\), put \(m_1=\lfloor h/2\rfloor\) and \(n_1=h-m_1\). In an unnormalized sum from (14) write \(u=u_0(1+p^{n_1}t)\), \(t\bmod p^{m_1}\). On that subgroup the character factor equals \(e_{p^{m_1}}(ct)\) for some \(c\), since multiplication induces addition of \(t\). The phase variation is \(-b\nu p^{n_1}t(u_0-u_0^{-1})\). The inner sum restricts \(u_0\) to a monic quadratic modulo \(p^{m_1}\) because \(b\nu\) is a unit. Completing a square gives at most \(2p^{\lfloor m_1/2\rfloor}\) roots. Indeed, a square equal to zero forces divisibility by \(p^{\lceil m_1/2\rceil}\). For a nonzero square of valuation \(2v_1\), \(v_1<m_1/2\), divide by \(p^{2v_1}\), lift at most two unit roots, and count \(p^{v_1}\) lifts for each. There are \(p^{n_1-m_1}\) representatives per root and each contributes at most \(p^{m_1}\). After division by \(p^h\), the bound is \(2p^{-\lceil m_1/2\rceil}\le2H^{-1/5}\), since \(\lceil\lfloor h/2\rfloor/2\rceil\ge h/5\) for \(h\ge2\). Thus the short low norm is at most \(2H^{-6/5}\). This is smaller in order than \(H^{-9/8}\). Combining the two blocks proves Theorem 3.

## 5. Top-Two-Digit Frequency Averaging and the Marchenko–Pastur Second Moment

Take \(N=2p\), \(k\ge3\), and abbreviate \(L_b=PT_b^{\mathrm{lo}}P\). The average on \(b=b_0+p^{k-2}t\) is over exactly \(p^2\) choices of \(t\), all giving units. For every phase \(F\in A\),
$$
\mathbb E_b e_q(bF)=e_q(b_0F)\mathbf1_{F\equiv0\bmod p^2}.
\tag{29}
$$
In (9), \(z^2=(M-p)/\kappa\bmod p^2\) since \(2\kappa a=p\) and \(a^2=0\bmod p^2\). In each class the two signed roots for each short slot give a set \(S_\kappa\) of size \(d=p-1\) in \(A\) whose reduction modulo \(p\) is bijective onto the units. We use the same notation for its image modulo \(p^2\). The high phase, with multiplier \(b\) omitted, is \(F(z,w)=-4\kappa(zw+a^2/(zw))\). It reduces to \(-4\kappa zw\bmod p^2\) and changes sign when precisely one argument changes sign.

### 5.1. A multiplicative energy bound

Write \(s_M=(M-p)/2\). The number of quadruples of integers \(0<|s_i|\le(p-1)/2\) with \(s_1s_2=s_3s_4\) is \(O(p^2\log p)\). To see this, write \(s_1/s_3=u/v\) in lowest terms with \(v>0\), and let \(a=\max(|u|,v)\). There are \(O(a)\) reduced ratios of height \(a\), and there are \(O(p/a)\) solutions for each of the pairs \((s_1,s_3)\), \((s_4,s_2)\) with that ratio. Summing \(O(a(p/a)^2)\) proves the bound.

For \(t\in(\mathbb Z/p^2)^\times\), let \(m_\kappa(t)\) count ordered pairs of roots of ratio \(t\bmod p^2\). Equality of two ratios implies, on squaring and clearing denominators, equality of the corresponding centered products modulo \(p^2\). The difference of the signed integer products has modulus less than \(p^2\), so the equality is exact. Each centered slot has only two roots. It follows that
$$
\sum_t m_\kappa(t)^2\ll p^2\log p .
\tag{30}
$$

### 5.2. Exact paired part of the high fourth trace

Expand the four kernels of a trace cycle. The expansion per square class after removing \(q^{-4}\) has a sum over four slots and four signs. It is equivalently \(1/16\) times the sum over \(S_\kappa^4\) and the same signs, since changing signs of vertex lifts only permutes the sign patterns. The factor \(\sigma_k^4\) is one. By changing signs at vertices, the eight patterns with positive product can each be put into the alternating pattern on edges. The other eight can each be put into a pattern with just one negative edge: the action flips the two incident edge signs and can realize every change with even total number of flips.

For the positive product patterns, (29) requires
$$
(z_1-z_3)(z_2-z_4)\equiv0\bmod p^2 .
\tag{31}
$$
A product vanishing modulo \(p^2\) has a factor divisible by \(p\). Root injectivity modulo \(p\) forces \(z_1=z_3\) or \(z_2=z_4\) as chosen lifts at depth \(k\), so the cycle phase cancels at modulus \(q\) by symmetry of \(F\). Inclusion–exclusion gives \(2d^3-d^2\) choices per pattern and class.

For negative sign product we may use the constraint
$$
(z_1-z_3)z_2+(z_1+z_3)z_4\equiv0\bmod p^2 .
\tag{32}
$$
Neither \(z_1-z_3\) nor \(z_1+z_3\) can be divisible by \(p\), as reduction would force a unit to be zero. For \(t=z_1/z_3\), this says \(z_4/z_2=(1-t)/(1+t)\). The fractional linear map is injective on this domain, since cross-multiplication gives \(2(t-t')=0\bmod p^2\). By Cauchy–Schwarz the number of solutions is at most \(\sum_t m_\kappa(t)^2\). Each surviving phase in (29) has modulus one. Counting both classes and the eight positive patterns yields
$$
q^4\,\mathbb E_b\operatorname{Tr}(H_b^4)=2d^3-d^2+O(p^2\log p).
\tag{33}
$$

### 5.3. The low fourth trace and the full operator

The low phase on each class is \(-N(z/w+w/z)\) at modulus \(q\). Since \(N=2p\), (29) for a signed cycle imposes the vanishing of the signed Laurent sum modulo \(p\). Fix the first three root residues. The terms involving the fourth \(z\) are \(A_1 z+B_1/z\), where \(A_1=\epsilon_3/z_3+\epsilon_4/z_1\) and \(B_1=\epsilon_3 z_3+\epsilon_4 z_1\), and \(\epsilon_i=\pm1\). Unless both coefficients vanish, multiplying by \(z\) gives at most two unit roots. Both coefficients vanish only when \(z_3=-\epsilon_3\epsilon_4 z_1\); there are then \(O(p^2)\) initial triples and at most \(p-1\) fourth roots. Root injectivity and the fixed number of patterns give \(O(p^3)\) cycles after the mean. As the low entries have prefactor \(q^{-1}\), \(\mathbb E_b\operatorname{Tr}(L_b^4)\ll p^3/q^4\).

For a self-adjoint matrix \(X\), \(\|X\|^4\le\|X\|_{S_4}^4=\operatorname{Tr}(X^4)\). Apply the triangle inequality for the Schatten \(4\)-norm and \((x+y)^4\le8(x^4+y^4)\) for \(x,y\ge0\) to \(H_b+L_b\). This proves the first two estimates in (5).

### 5.4. The random Frobenius denominator

Set \(X_b=q^2\operatorname{Tr}(H_b^2)\) and \(Y_b=q^4\operatorname{Tr}(H_b^4)\). The square of each rescaled entry, within one class, has the form \(2+e_q(2bF(z,w))+e_q(-2bF(z,w))\), for any one choice of signed lifts. The nonconstant terms have mean zero by (29) because \(F(z,w)\) is a unit. There are \(2(d/2)^2\) ordered entries. For the variance of \(X_b\), a surviving term forces \(F(z,w)\equiv\pm F(z',w')\bmod p^2\). On squaring, the equality gives \(s_Ms_L=s_{M'}s_{L'}\) as integers, even between different square classes, because \(F(z,w)^2\equiv64s_Ms_L\bmod p^2\). The energy bound therefore gives
$$
\mathbb E_b X_b=d^2,\qquad
\operatorname{Var}_b X_b\ll p^2\log p,\qquad 0<X_b\le2d^2 .
\tag{34}
$$
The strict positivity follows from a diagonal cosine at odd modulus. Put \(A_b=X_b/d^2\), \(R_b=dY_b/X_b^2\), \(Z_b=dY_b/d^4\). Then \(Z_b=A_b^2R_b\), \(0\le R_b\le d\) by the eigenvalue formula for \(H_b^2\), and \(\mathbb E Z_b=2+O(\log p/p)\) by (33). Since \(0<A_b\le2\), Cauchy–Schwarz gives
$$
|\mathbb E R_b-\mathbb E Z_b|
\le3\sqrt{d\,\mathbb E R_b\,\mathbb E(A_b-1)^2}
\ll\sqrt{\log p/p}\sqrt{\mathbb E R_b}.
\tag{35}
$$
Here we used \(R_b^2\le dR_b\). First (35) bounds \(\mathbb E R_b\) absolutely by solving the resulting quadratic inequality in its square root. Then it gives the error term in (5). If \(s_i\) are the singular values of \(H_b\), the empirical distribution of \(d s_i^2/\sum_j s_j^2\) has mean one and second moment \(R_b\). The aspect-ratio-one Marchenko–Pastur density is \(\sqrt{x(4-x)}/(2\pi x)\) on \((0,4)\) [MP]. Its second moment is \(2\): after \(x=u+2\), the integral is \((2\pi)^{-1}\int_{-2}^{2}(u+2)\sqrt{4-u^2}\,du=2\) by symmetry and the area of a semicircle. Theorem 4 is a statement about this second moment. Higher moments and the distribution of individual spacings require distinct arguments.

## 6. Fixed-Frequency Power Saving at Depth Three

Throughout §§6.1–6.6, \(N=2p\), \(q=p^3\), and \(d=p-1\). For a subset \(V\) of a finite abelian group define \(E_3(V)\) to be the number of ordered solutions of \(v_1+v_2+v_3=v_4+v_5+v_6\) in \(V^6\). We prove Theorem 7 in each of the two square classes. The proof separates a lattice bound for this energy from the finite operator inequality that uses it.

### 6.1. Two phase sets and a common projection

Use \(\kappa,a,z\) from (9), so \(a=p/(2\kappa)\) and \(z\) is first taken modulo \(p^3\). The signed roots in one class run once through the unit residues \(r=z\bmod p\). Denote the corresponding lift modulo \(p^3\) by \(\widetilde z_r\) and its reduction modulo \(p^2\) by \(z_r\). The unique slot with that root has center \(s=(M-p)/2\). Reducing (9) modulo \(p^2\) shows that \(\kappa z_r^2=M-p\). With \(c=\kappa/2\bmod p^2\) and \([u]_p\) the integer representative of \(u\bmod p\) in \([-(p-1)/2,(p-1)/2]\), we obtain
$$
c z_r^2\equiv s(r)=[c r^2]_p\pmod{p^2}.
\tag{36}
$$
Here \(z_r\bmod p=r\), which also gives uniqueness in (36) by root lifting. Both signs are included, so \(\widetilde z_{-r}=-\widetilde z_r\). Put
$$
\begin{aligned}
V_{\mathrm h}&=\{(\widetilde z_r,r^{-1}):r\in\mathbb F_p^\times\}
 \subset G_{\mathrm h}=(\mathbb Z/p^3)\times\mathbb F_p,\\
V_{\mathrm l}&=\{(z_r,z_r^{-1}):r\in\mathbb F_p^\times\}
 \subset G_{\mathrm l}=(\mathbb Z/p^2)^2,\\
W&=\{(z_r,r^{-1}):r\in\mathbb F_p^\times\}
 \subset(\mathbb Z/p^2)\times\mathbb F_p .
\end{aligned}\tag{37}
$$
The group maps to the last product reduce the first coordinate on \(G_{\mathrm h}\) and the second coordinate on \(G_{\mathrm l}\). They induce bijections from each phase set onto \(W\) because the first coordinate modulo \(p\) labels its element. Each additive sextuple maps injectively to one counted by \(E_3(W)\). Both source groups have order \(p^4\).

### 6.2. Opposite pairs and dilation orbits

Negating the last three labels turns the energy equation for \(W\) into the zero sum of six graph points. In particular
$$
\sum_{i=1}^6 r_i=0,\qquad \sum_{i=1}^6 r_i^{-1}=0
\quad\text{in }\mathbb F_p,\qquad
\sum_{i=1}^6 z_{r_i}=0\quad\text{in }\mathbb Z/p^2 .
\tag{38}
$$
Suppose any of the \(\binom62=15\) pairs of indices has opposite labels. The four remaining labels \(x,y,u,v\) have zero sum and zero reciprocal sum. If \(x+y=0\), then \(u+v=0\). Otherwise \(x+y=-(u+v)\ne0\), and the reciprocal equation gives \(xy=uv\). The pair \((u,v)\) is therefore a permutation of \((-x,-y)\), by the sum and product. Thus every sextuple with any opposite pair consists of three opposite pairs, with multiplicities. Conversely those sextuples satisfy the zero-sum equations in all three symmetric sets in (37).

Count these tuples by the multiplicities of the unordered sign classes \(\{r,-r\}\). For \(m=d/2\) the three patterns have counts \(6!\binom m3\), \(6!m(m-1)/(2!)^2\), and \(6!m/(3!)^2\), respectively. Hence the exact common count is
$$
D(d)=15d^3-45d^2+40d .
\tag{39}
$$
We call the other tuples nonpaired. If the first four labels have been fixed in a nonpaired sextuple satisfying the first two equations in (38), the last two \(u,v\) have prescribed sum \(U\) and reciprocal sum \(B\). The absence of an opposite pair makes \(U\ne0\), and \(B=U/(uv)\ne0\). Hence \(uv=U/B\); a prescribed sum and product give at most two ordered completions. There are \(O(p^4)\) such sextuples over \(\mathbb F_p\). The action of a common scalar \(t\in\mathbb F_p^\times\) on these tuples is free since every coordinate is a unit. It follows that their dilation orbits number \(O(p^3)\). The last congruence in (38) selects the contributing points within each orbit. In the counting argument we may assume \(p>5\). The omitted odd primes have bounded \(d\), so the asserted energy bounds hold there after enlarging the absolute constant.

### 6.3. An integral lattice and its five-dimensional quotient

Fix a nonpaired dilation orbit, with representative \((r_1,\ldots,r_6)\). Choose integer lifts \(R_i\) of these residues with \(\sum_i R_i=0\); shifting one lift by a multiple of \(p\) achieves this. For a unit integer lift of \(t\), put \(s_i=s(tr_i)\). Because \(z_{tr_i}-tR_i\) is divisible by \(p\), its square vanishes modulo \(p^2\), and (36) gives
$$
2ct\,z_{tr_i}\equiv ct^2 R_i+s_iR_i^{-1}\pmod{p^2}.
\tag{40}
$$
All inverses in this congruence are modulo \(p^2\). Summing with \(\sum_i R_i=0\) makes the last equation of (38) equivalent to \(\sum_i s_i R_i^{-1}=0\bmod p^2\).

Let \(\beta=(r_i^{-1})_{i=1}^6\), take an integer lift of \(c\), and write \(\mathbf a=(c R_i^2)_{i=1}^6\). The vector \(\mathbf s=(s_i)\) is congruent to \(t^2\mathbf a\bmod p\). Since \(\sum_i a_iR_i^{-1}=c\sum_i R_i=0\bmod p^2\), any such vector satisfies the last congruence exactly when it belongs to \(\Lambda\) below:
$$
H_\beta=\{\mathbf x\in\mathbb Z^6:\bar{\mathbf x}\cdot\beta=0\},\qquad
\Lambda=\mathbb Z\mathbf a+pH_\beta,\qquad L=p^{-1}\Lambda .
\tag{41}
$$
In fact writing \(\mathbf s=m\mathbf a+p\mathbf x\) for an integer \(m\equiv t^2\bmod p\) reduces the congruence to \(\bar{\mathbf x}\cdot\beta=0\). The index of \(H_\beta\) is \(p\) since \(\beta\ne0\). Also \(\bar{\mathbf a}\cdot\beta=c\sum_i r_i=0\), while \(\bar{\mathbf a}\ne0\), so the added generator has order \(p\) modulo \(pH_\beta\). Thus \(\det\Lambda=p^6\) and \(\det L=1\). The lattice depends only on the orbit. If another choice of lifts with zero sum is \(R_i+p b_i\), the change in \(\mathbf a\), divided by \(p\), has \(\beta\)-dot product \(2c\sum_i b_i=0\bmod p\). Under a common dilation we may take the dilated integer lifts as lifts, which scale \(\mathbf a\) by a square unit modulo \(p\) and leave \(H_\beta\) unchanged.

The dual \(L^*\) is taken for the ordinary dot product. Since \(p^2\mathbb Z^6\subset\Lambda\), a vector of \(pL^*=p^2\Lambda^*\) is integral. Pairing it with \(pH_\beta\) and \(\mathbf a\) gives the exact description
$$
pL^*=\{\mathbf y\in\mathbb Z^6:\ \bar{\mathbf y}\in\mathbb F_p\beta,\
\mathbf y\cdot\mathbf a\equiv0\bmod p^2\}.
\tag{42}
$$
Let \(\mathbf e=(1,1,1,1,1,1)\). Since \(\sum_i\beta_i=0\), \(p\mathbf e\in pH_\beta\), and hence \(\mathbf e\in L\). If the line lattice \(L\cap\mathbb R\mathbf e\) were bigger than \(\mathbb Z\mathbf e\), the inclusion \(L\subset p^{-1}\mathbb Z^6\) and primality of \(p\) would force \(\mathbf e/p\in L\). Then \(\bar{\mathbf e}\in\mathbb F_p\bar{\mathbf a}\) and all \(r_i^2\) would coincide. In a nonpaired tuple this forces all six \(r_i\) equal, contradicting \(\sum_i r_i=0\) for \(p>5\). Thus the line lattice is exactly \(\mathbb Z\mathbf e\). Define
$$
\pi(\mathbf x)=(x_2-x_1,\ldots,x_6-x_1),\qquad
L'=\pi(L),\qquad
\rho'=\min(1,\lambda_1(L'),\lambda_1((L')^*)),
\tag{43}
$$
where \(\lambda_1\) denotes the least positive max norm. The map \(\mathbf x\mapsto (x_1,\pi\mathbf x)\) has determinant one. Extending the primitive vector \(\mathbf e\) to a basis of \(L\) in these coordinates proves that \(L'\) is a five-dimensional lattice with determinant one. Its dual identifies via \(\pi^{\mathsf T}\) with \(L^*\cap\mathbf e^\perp\).

Each contributing \(\mathbf s/p\) projects to a point of \(L'\cap[-1,1]^5\). For fixed projected point there is at most one \(\mathbf s/p\) with all coordinates in the prescribed centered interval of length less than one, because two preimages differ by an integer multiple of \(\mathbf e\). Each \(\mathbf s\) determines \(t^2\bmod p\) and hence gives at most two values of \(t\).

We bound the number of lattice points in a fixed cube of a determinant-one five-dimensional lattice \(\Gamma\) using \(\rho=\min(1,\lambda_1(\Gamma),\lambda_1(\Gamma^*))\). Let \(U\) be the real span of the points in the cube, with dimension \(j\), and \(\Delta=\Gamma\cap U\). The case \(j=0\) contributes one point. The \(j\) independent bounded vectors in the cube generate a sublattice of \(\Delta\) with bounded covering radius in \(U\): round the coefficients in that basis to the nearest integers. Thus each Voronoi cell of \(\Delta\) lies within a bounded radius of its center. The cells centered at the points being counted have disjoint interiors, volume \(\det_U\Delta\), and lie inside a bounded region in \(U\). The number of points is \(O(1/\det_U\Delta)\). Packing balls of radius proportional to \(\rho\) at the points of \(\Delta\) gives \(\det_U\Delta\gg\rho^j\). To use the dual, extend a basis of the primitive sublattice \(\Delta\) to a basis of \(\Gamma\). In orthonormal coordinates for \(U\) and \(U^\perp\), the basis matrix is block triangular, with diagonal determinants \(\det_U\Delta\) and \(1/\det_U\Delta\). The second is the determinant of the orthogonal projection of \(\Gamma\) to \(U^\perp\), whose dual is \(\Gamma^*\cap U^\perp\). Hence \(\det_{U^\perp}(\Gamma^*\cap U^\perp)=\det_U\Delta\). Packing in this dual lattice gives the additional bound \(\det_U\Delta\gg\rho^{5-j}\), with determinant one in dimension zero. Since \(\min(j,5-j)\le2\), the desired count is \(O(\rho^{-2})\). This argument supplies the fixed-box estimate used here directly. Tointon [Toi] treats general bounds for discrete analogues of Minkowski's second theorem.

### 6.4. Short orbits from algebraic completion

Let \(\mathcal N(H)\) count the nonpaired dilation orbits for which \(\rho'\le H/p\). The two quotient lattices lie in \(p^{-1}\mathbb Z^5\): this is immediate for \(L'\), and for the dual it follows by applying (42) to \(p\pi^{\mathsf T}\xi\), whose last five coordinates are \(p\xi\). Thus \(\rho'\ge1/p\). We count for \(1\le H\le c_0 p\) with a fixed small absolute \(c_0>0\). For \(H\) comparable to \(p\), the bound \(O(p^3)\) for all orbits suffices, including the terminal threshold \(H=p\).

Suppose first that \(L'\) contains a nonzero vector of max norm at most \(H/p\). Lift it to \(\mathbf m/p\in L\) and let \(d_i=m_i-m_1\), \(d_1=0\). Then \(d_2,\ldots,d_6\) are integers of absolute value at most \(H\), and \(\bar{\mathbf m}=\theta\bar{\mathbf a}\) for some \(\theta\ne0\). Indeed \(\theta=0\) would make all the short differences divisible by \(p\), hence zero. Fix \(d_2,d_3,d_4,d_5\), and put \(y=\bar m_1\). After adjoining a square root of \(\theta c\), the first five roots, rescaled by this common factor, have squares \(y+d_i\). If two shifts coincide modulo \(p\), their rescaled roots are equal because no two can be opposite. Denote the distinct shifts by \(D_j\), their multiplicities by \(m_j\), and the associated roots by \(u_j\). The sixth rescaled root is \(-\sum_j m_j u_j\) by the sum equation. The reciprocal equation therefore requires
$$
\left(\sum_j m_j u_j\right)\!\left(\sum_j m_j/u_j\right)-1=0,
\qquad u_j^2=y+D_j .
\tag{44}
$$
Here the actual values of \(y\) avoid all poles. In \(\overline{\mathbb F}_p(y)\), the linear polynomials \(y+D_j\) have independent square classes, since the valuation at their distinct zeros detects each parity. They generate a multiquadratic extension with basis the squarefree products of their square roots. This last assertion follows inductively: if an element of the base field is a square in a smaller multiquadratic extension, its square root transforms by a sign under each sign automorphism. In the existing squarefree-product basis each character occurs once, so that root is a base-field multiple of one basis monomial. The class of its square is then generated by the adjoining classes, which excludes the next independent class.

For at least two distinct shifts the coefficient of \(u_i u_j\), \(i\ne j\), in the left side of (44) is \(m_i m_j((y+D_i)^{-1}+(y+D_j)^{-1})\). It is nonzero because \(1\le m_i,m_j\le5<p\) and \(p\) is odd. With one distinct shift the left side is \(5^2-1=24\ne0\). Multiply by \(\prod_j(y+D_j)\) and take the product over all sign conjugates. The result is a nonzero polynomial in \(y\): the product is sign invariant, and even powers of the square roots are polynomials. Giving \(y\) degree one and each \(u_j\) degree \(1/2\), each cleared factor has degree at most the number of distinct shifts. Thus the degree of the product is at most \(5\cdot2^5\). Every admissible \(y\) is a zero, so there are \(O(1)\) choices. There are also only \(O(1)\) sign choices. They determine the six rescaled roots and hence the ratios with the first root. These ratios recover the original \(\mathbb F_p^\times\)-orbit, even if the common square root was taken in an extension field. The four short integers give \(O(H^4)\) primal orbits.

Now suppose \((L')^*\) has a nonzero vector \(\xi\) of max norm at most \(H/p\). Put \(\mathbf y=p\pi^{\mathsf T}\xi\), so \(\sum_i y_i=0\) as integers and \(|y_i|\le5H\). By (42), \(\bar{\mathbf y}=v\beta\) for \(v\ne0\), since otherwise all its small coordinates would be zero. Its residues also satisfy \(\sum_i\bar y_i^{-1}=0\), and they determine the original orbit by reciprocation. Fix the first four bounded integers \(y_i\). The remaining pair has a prescribed sum and reciprocal sum modulo \(p\), both nonzero by the nonpaired condition, and hence at most two ordered completions modulo \(p\). The size bound allows only \(O(1)\) lifts per residue. This proves the dual bound, and hence \(\mathcal N(H)\ll\min(p^3,H^4)\). Summing \(O((\rho')^{-2})\) over dyadic shells up to \(H=p\) bounds the nonpaired contribution by a constant times \(p^2\sum_H H^{-2}\mathcal N(H)\). Split the sum at \(p^{3/4}\). Below it the summands after the factor \(p^2\) are bounded by \(H^2\), and above it by \(p^3/H^2\). The two geometric sums are bounded by their endpoint scales. Together with (39) this proves \(E_3(W)\ll p^{7/2}\) using the algebraic and lattice estimates alone.

### 6.5. The stronger short-box estimate

For an interval \(I\) of \(L_0\) consecutive residues of \(\mathbb F_p\), let \(w=L_0^{-1}\mathbf1_I*\mathbf1_{-I}\), with counting convolution. This triangular weight is between zero and one. It equals \(1-|x|/L_0\) for \(|x|<L_0\) on centered representatives if \(2L_0<p\), and it vanishes outside that interval. Its normalized additive Fourier coefficients \(\widehat w(t)=p^{-1}\sum_x w(x)e_p(-tx)\) are nonnegative and sum to \(w(0)=1\), by the convolution identity. Choose \(L_0\asymp H\), large enough for the intervals used below, and use \(H\le c_0p\) to ensure \(2L_0<p\).

A short primal vector has \(\bar m_i=\theta c r_i^2\) and \(|d_i|\le H\). Choose \(c'\) from two representatives of the square classes in \(\mathbb F_p^\times\) and write \(\theta c=c'\tau^2\). The scaled labels \(v_i=\tau r_i\) then satisfy both sum equations, and the six \(c'v_i^2\) lie within \(H\) of \(c'v_1^2\) in cyclic distance. For at least a constant times \(H\) centers \(\mu\) around \(c'v_1^2\), all six weights \(w(c'v_i^2-\mu)\) exceed a fixed positive constant. We can thus bound the number of such orbits by \(O(H^{-1})\) times the total weighted number of tuples over both \(c'\) and all \(\mu\), counting each orbit by at least one of its scaled tuples.

For a fixed \(c',\mu\) set
$$
S_\mu(A,B)=\sum_{v\in\mathbb F_p^\times}
       w(c'v^2-\mu)e_p(Av+B/v).
\tag{45}
$$
It is real by \(v\mapsto-v\), and the weighted simultaneous zero count is \(p^{-2}\sum_{A,B}|S_\mu(A,B)|^6\) by additive orthogonality. The support in \(v\) has \(O(H)\) points since each square has at most two roots. To bound the fourth moment, a pair \((v,u)\) with \(v+u\ne0\) is recovered up to order from \(v+u\) and \(v^{-1}+u^{-1}\), by the same product formula as in §6.2. The only remaining pair sum in the hyperbola graph \((v,v^{-1})\) is \((0,0)\), with at most the support size in representations. Since the weights are at most one, the fourth moment divided by \(p^2\) is \(O(H^2)\): for nonzero sums the sum of squared multiplicities is at most twice the number of ordered pairs, and the zero sum contributes \(O(H^2)\).

For \((A,B)\ne(0,0)\), Fourier expansion of \(w\) completes (45) to sums with phase \(t c'v^2+Av+B/v\). When \(B\ne0\), the pole at zero is simple, and the rational function cannot be \(h^p-h+\text{constant}\), since a pole of \(h\) of order \(m>0\) would give a pole of order \(pm\) in \(h^p-h\). The poles have bounded number and order, so the rational-function Weil bound gives \(O(\sqrt p)\), uniformly in \(t,A,B\). If \(B=0\), then \(A\ne0\); the polynomial is nonconstant of degree at most two and the same estimate follows from the linear or quadratic complete sum, with the omitted \(v=0\) changing it by one. We use the rational-function form recorded in [CP, §1]. The sum of the absolute normalized Fourier coefficients of \(w\) is one, so the completed bound is also \(O(\sqrt p)\). At \((0,0)\) the trivial bound is \(O(H)\). Combining these bounds with the fourth moment shows that the weighted six-count is \(O(H^6/p^2+pH^2)\) per center. Summing over \(\mu\) and dividing by the multiplicity \(\gg H\) yields \(O(H^5/p+p^2H)\) primal orbits.

For a short dual vector the six labels \(\bar y_i\) lie in a centered interval of length \(O(H)\) and obey the sum and reciprocal-sum equations. Use an enlarged triangle \(w(v)\) about zero, bounded below on \(|y_i|\le5H\), and \(S(A,B)=\sum_{v\ne0}w(v)e_p(Av+B/v)\). Its fourth moment is bounded by the very same two-root count. On the frequencies \(B\ne0\), completion gives \(O(\sqrt p)\) since \((A+t)v+B/v\) always has a simple pole. The part \(B=0\) of \(p^{-2}\sum_{A,B}|S(A,B)|^6\) is \(O(H^5/p)\), by the bound \(\sup_A|S(A,0)|\ll H\) and one-dimensional Parseval, which gives \(\sum_A|S(A,0)|^2\ll pH\). Thus the dual orbit count is \(O(H^5/p+pH^2)\), which is at most the corresponding primal bound for \(H\le p\). We have proved
$$
\mathcal N(H)\ll\min\!\left(p^3,H^4,\frac{H^5}{p}+p^2H\right).
\tag{46}
$$
For \(H\) comparable to \(p\), including the terminal dyadic shell, the same assertion follows from the trivial \(O(p^3)\) bound. In \(p^2\sum_H H^{-2}\mathcal N(H)\), use \(H^4\) up to \(p^{2/3}\), the Fourier bound from \(p^{2/3}\) to \(p^{4/5}\), and \(p^3\) above \(p^{4/5}\). The first range contributes \(O(p^{10/3})\). The middle range has summands bounded by \(pH^3+p^4/H\), whose geometric sums are \(O(p^{17/5}+p^{10/3})\). The last range is bounded by the geometric sum of \(p^5/H^2\), which is \(O(p^{17/5})\). Adding the paired contribution proves \(E_3(W)\ll p^{17/5}=p^{4-3/5}\), with absolute constants and no logarithm.

The essential precision of the lattice conditions can be seen by considering the primal condition only modulo \(p\). The number of nonpaired projective sextuples satisfying the two hyperbola equations is \(\gg p^3\) for all sufficiently large \(p\). Indeed, the third additive energy of the full hyperbola graph is at least \((p-1)^6/p^2\) by Cauchy–Schwarz on triple sums, and the paired count is \(D(d)=O(p^3)\). For any such orbit, its five differences \(r_i^2-r_1^2\), \(2\le i\le6\), form a nonzero vector in \(\mathbb F_p^5\). Partition \([0,p)^5\) into fewer than \(p\) boxes of side \(O(p^{4/5})\). Two among the \(p\) scalar multiples of that vector lie in the same box. Subtracting gives a nonzero scalar multiple whose five entries are all small modulo \(p\). Thus the purely modulo-\(p\) condition holds at \(H\asymp p^{4/5}\) for \(\gg p^3\) orbits upon allowing the two square classes. This rules out a uniform \(O(H^3)\) bound for that relaxed condition. On the dual side the second digit is genuinely restrictive: if \(y_i\equiv v R_i^{-1}\bmod p\) for a common unit \(v\), expansion of \(y_i^{-1}\bmod p^2\) and \(\sum_iR_i=0\) give
$$
\sum_i y_i^{-1}\equiv-\frac{\mathbf y\cdot\mathbf a}{c v^2}\pmod{p^2}.
\tag{47}
$$
The proof of (46) uses just the first digit of this vanishing. Keeping the second digit is a possible route toward \(p^{10/3}\) or \(p^{3+\varepsilon}\) energy bounds. Neither improvement is asserted here.

### 6.6. From six-variable energy to the operator norm

We record the normalization of the two Hölder steps. Let \(X,Y\) be nonempty subsets of a finite abelian group \(A_0\) with a perfect character pairing \(\mathcal E(x,y)\). Let \(|f(x)|,|g(y)|\le1\) on their respective supports, write \(m=|X|\), \(n=|Y|\), and put \(S=\sum_{x\in X,y\in Y}f(x)g(y)\mathcal E(x,y)\). Define \(A(x)=\sum_{y\in Y}g(y)\mathcal E(x,y)\). Hölder with exponents \(3/2,3\) gives \(|S|^3\le m^2\sum_{x\in X}|A(x)|^3\). Choose \(h(x)\) of modulus at most one, supported on \(X\), with \(h(x)A(x)^3=|A(x)|^3\). Expanding the cube and using pairing multiplicativity gives
$$
\sum_{x\in X}|A(x)|^3
=\sum_{v\in A_0}(g*g*g)(v)B(v),\qquad
B(v)=\sum_{x\in X}h(x)\mathcal E(x,v).
\tag{48}
$$
Let \(r_Y(v)=(\mathbf1_Y*\mathbf1_Y*\mathbf1_Y)(v)\), so the right side in absolute value is at most \(\sum_v r_Y(v)|B(v)|\). The second Hölder inequality, with the same exponents, bounds the cube of this last sum by \((\sum_v r_Y(v))^2\sum_v r_Y(v)|B(v)|^3=n^6\sum_v r_Y(v)|B(v)|^3\). Cauchy–Schwarz and counting Plancherel now give
$$
|S|^9\le m^6n^6 E_3(Y)^{1/2}\!\left(\sum_v|B(v)|^6\right)^{1/2}
\le m^6 n^6 |A_0|^{1/2}\big(E_3(X)E_3(Y)\big)^{1/2}.
\tag{49}
$$
Indeed \(\sum_v|B(v)|^6=|A_0|\sum_x|(h*h*h)(x)|^2\le |A_0| E_3(X)\). In particular, for \(X=Y=V\) of size \(d\) and the flat-coefficient normalization \(J=S/d^2\), this proves the exact inequality \(|J|^9\le d^{-6}|A_0|^{1/2}E_3(V)\).

For general unit \(\ell^2(V)\) vectors in the operator norm, decompose each modulus into its superlevel sets and keep its complex phase fixed. Apply (49) to a pair of level sets, bound each energy by \(E_3(V)\), and integrate. For a unit vector \(f\), \(\#\{|f|>t\}\le\min(d,t^{-2})\) and \(\int_0^\infty\min(d,t^{-2})^{2/3}\,dt=4d^{1/6}\). This yields the bound
$$
\big\|\big(\mathcal E(x,y)\big)_{x,y\in V}\big\|
\le16 d^{1/3}|A_0|^{1/18}E_3(V)^{1/9}.
\tag{50}
$$
The layer integral uses only finite sums and absolutely integrable scalar functions. In particular the passage to arbitrary vectors adds no logarithm.

In the high block the first kernel in (11) is \(\sigma_3/q\) times the matrix of the perfect pairing
$$
\mathcal E_{\mathrm h}((x,u),(y,v))
 =e_{p^3}(-4b\kappa xy)e_p(-4b\kappa(a/p)^2uv),\qquad
\mathcal E_{\mathrm l}((x,u),(y,v))
 =e_{p^2}(-2b(xv+yu)).
\tag{51}
$$
For the first phase \(a^2=p^2(a/p)^2\) and the inverse of the product of roots reduces to \(r^{-1}s^{-1}\). Both coefficients in the high pairing are units in their respective rings since \(a/p=(2\kappa)^{-1}\) is a unit. The second pairing follows from \(N=2p\) in the other kernel of (11), and is perfect because it is a unit multiple of the coordinate swap. The even lift \(f(M)\mapsto f(M(z))/\sqrt2\) sends each class isometrically to the even functions on its signed root set. Summing over the two input signs builds exactly the two terms of the slot kernel, with the common prefactor \(q^{-1}\) in both branches. Each character matrix preserves the even subspace, since changing the sign of the output can be offset by changing the sign of the summation variable. Thus (at worst) its full norm bounds the restricted norm. There are no entries between square classes, so take the maximum of the two class norms and use the triangle inequality between the high and low terms of a class. Using \(|G_{\mathrm h}|=|G_{\mathrm l}|=p^4\), (50) gives
$$
\begin{aligned}
\|PT_bP\|&\ll p^{-3}p^{1/3}p^{2/9}p^{(7/2)/9}
       =\frac{p^{\,1-1/18}}{p^3}
       &&\text{by the algebraic and lattice bound},\\
\|PT_bP\|&\ll p^{-3}p^{1/3}p^{2/9}p^{(17/5)/9}
       =\frac{p^{\,1-1/15}}{p^3}
       &&\text{by the rational-function estimate}.
\end{aligned}\tag{52}
$$
All constants are independent of the unit \(b\), including \(b=1\). This proves Theorem 7.

### 6.7. A sharp obstruction when depth and frequency can vary

**Proposition 7.1 (Even-depth varying-frequency sharp limit).** Fix any odd prime \(p\) and the window \(N=2p\). Then
$$
\lim_{\substack{k\to\infty\\2\mid k}}
p^k\max_{b\in(\mathbb Z/p^k)^\times}\|PT_bP\|=2(p-1).
\tag{53}
$$

**Proof.** For each class choose compatible signed root coordinates in \(\mathbb Z_p^\times\) by unique root lifting. Use the same fixed integer slots at every depth. The two stationary phases at any pair of slots in one class are given by (10); take one sign choice per phase and collect their exponents, with the factor \(b\) omitted, into a finite vector \(\boldsymbol\alpha\in\mathbb Z_p^m\). The other sign is its negative in each entry. Thus when \(k\) is even the rescaled entries of the short matrix, within each class, are twice the sum of two cosines with the corresponding phases \(b\alpha_i/p^k\), using the representative of \(\alpha_i\bmod p^k\). The sign \(\sigma_k\) in (8) is one. Each class has \(d/2\) slots and entries have modulus at most \(4/p^k\), so the row-sum bound for a real symmetric matrix gives \(p^k\|PT_bP\|\le 2d\).

Give the vector of phases \((b\alpha_i\bmod p^k)/p^k\in(\mathbb R/\mathbb Z)^m\) the distribution induced by uniform unit \(b\bmod p^k\). Its Fourier coefficient at \(\mathbf n\in\mathbb Z^m\) is
$$
\frac{\operatorname{Ram}_{p^k}(\mathbf n\cdot\boldsymbol\alpha)}
{\varphi(p^k)}
=\frac{p^k\mathbf1_{p^k\mid \mathbf n\cdot\boldsymbol\alpha}
       -p^{k-1}\mathbf1_{p^{k-1}\mid \mathbf n\cdot\boldsymbol\alpha}}
      {p^k-p^{k-1}} .
\tag{54}
$$
For each fixed \(\mathbf n\), this converges to one if \(\mathbf n\cdot\boldsymbol\alpha=0\) in \(\mathbb Z_p\), and to zero otherwise. Let \(K\) be the closed subgroup of the torus annihilated by all exact integer relations \(\mathbf n\cdot\boldsymbol\alpha=0\). All the phase vectors belong to \(K\). Every \(\mathbf n\) with \(\mathbf n\cdot\boldsymbol\alpha\ne0\) is nontrivial on \(K\), as one sees by taking a phase vector with \(b=1\) at depth greater than its finite valuation. Consequently the limits in (54) are exactly the coefficients of Haar probability on \(K\). Density of trigonometric polynomials among continuous torus functions gives weak convergence.

Every neighborhood of zero in \(K\) has positive Haar measure, since its translates cover \(K\) and a finite subcover exists. Given \(\epsilon>0\), choose a torus neighborhood of zero where all corresponding cosines exceed \(1-\epsilon\). The weak limit assigns positive mass to this neighborhood. For all sufficiently large even depths it follows that some unit \(b\) has all its phase cosines above \(1-\epsilon\). Each entry within either class then exceeds \(4(1-\epsilon)/p^k\). Testing on the unit vector constant on one class gives \(p^k\|PT_bP\|\ge2d(1-\epsilon)\). This and the row-sum bound give (53). \(\square\)

In particular, a bound \(C p^{1-\delta}/p^k\) with absolute \(C\) and fixed \(\delta>0\) cannot hold uniformly in all odd \(p\), even \(k\), and unit \(b\): for every \(p\) one can first take a sufficiently large even \(k\) in (53). This argument allows the maximizing frequency and depth to depend on \(p\). It leaves open the analogous pointwise power saving at fixed depth \(k=4\) as \(p\to\infty\), and the behavior with \(b=1\) fixed along a depth sequence. The square-root scale \(p^{1/2+\varepsilon}/p^3\) at depth three also remains open.

## 7. Quantum-Chaos Spectral Diagnostics

The experiment uses the full compression at \(b=1\) and \(k=3\). Theorem 7 supplies a uniform upper bound in that setting. The computations below concern smaller finite-prime scales and statistics of the resolved spectra.

### 7.1. Exact symmetries and statistical observables

Besides the square-class split, let \(J_P\delta_M=\delta_{2p-M}\). Interchanging the two hyperbolic planes in (1) shows that \(J_P\) commutes with the compression. For \(p\equiv3\bmod4\) it exchanges the classes, whose matrices are conjugate by slot permutation, and we retain one class. For \(p\equiv1\bmod4\) it preserves each class and we resolve \(J_P=+1\) and \(J_P=-1\) in the orthonormal basis \((\delta_M\pm\delta_{2p-M})/\sqrt2\) with \(M<p\). Every sector is real symmetric. The spectral norm is the maximum of the absolute eigenvalues over sectors. The numbers below use these sectors for spacings and eigenvectors, and never count a gap between different sectors.

If \(\lambda_i\) is the nondecreasing eigenvalue sequence of a sector of dimension \(D\), let \(s_i=\lambda_{i+1}-\lambda_i\) for consecutive eigenvalues retained after the stated trim. For each interior adjacent pair record the ratio \(\widetilde r_i=\min(s_i,s_{i+1})/\max(s_i,s_{i+1})\). For a real unit eigenvector \(v\) in the sector basis, put
$$
\operatorname{IPR}(v)=\sum_{\alpha=1}^D v_\alpha^4,\qquad
\operatorname{IPR}_{\rm rel}(v)=\frac{D+2}{3}\operatorname{IPR}(v),\qquad
\Sigma^2(L)=\left\langle(\mathcal N_L-\langle\mathcal N_L\rangle)^2\right\rangle .
\tag{55}
$$
Here \(\mathcal N_L\) counts levels in a length-\(L\) interval in the unfolded spectrum. The mean in \(\Sigma^2\) is over the pooled intervals prescribed in Appendix B. The real Haar benchmark is \(\mathbb E\operatorname{IPR}=3/(D+2)\). To derive it when \(D\ge2\), let \(a=\mathbb E v_1^4\), \(c=\mathbb E v_1^2v_2^2\). Rotation by \(\pi/4\) gives \(a=(2a+6c)/4\), and the square of \(\sum v_j^2=1\) gives \(Da+D(D-1)c=1\). The same formula gives one for \(D=1\). This is the finite real-coordinate analogue of the Gaussian intensity benchmark suggested by the random-wave model [Ber]. The arithmetic eigenfunction results of [KR, RS] illustrate why the symmetries and the chosen coordinates matter.

### 7.2. Observed values

The complete norm run uses the first 71 primes from 5 through 367. An ordinary least-squares fit of \(\log\|PT_1P\|\) on \(\log p\) gives the following slopes. There is one datum per prime.

| Minimum prime | Number of primes | Slope against \(\log p\) |
|---:|---:|---:|
| 5 | 71 | −2.446700 |
| 29 | 64 | −2.475447 |
| 53 | 58 | −2.490338 |
| 101 | 48 | −2.489203 |

Representative norm values and the pooled within-prime diagnostics follow. The dimension shown is the common dimension of the retained sectors at that prime. Blank diagnostics fall outside the spacing and IPR cutoff.

| \(p\) | \(D\) | \(\|PT_1P\|\) | Mean \(\widetilde r\) | Mean relative IPR |
|---:|---:|---:|---:|---:|
| 5 | 1 | \(4.88482032\cdot10^{-2}\) | | |
| 13 | 3 | \(7.51011528\cdot10^{-3}\) | | |
| 29 | 7 | \(6.92912247\cdot10^{-4}\) | 0.484849 | 0.863513 |
| 53 | 13 | \(1.55243202\cdot10^{-4}\) | 0.547758 | 0.907408 |
| 101 | 25 | \(3.09467340\cdot10^{-5}\) | 0.604631 | 0.933175 |
| 199 | 99 | \(4.78522110\cdot10^{-6}\) | 0.511350 | 0.979742 |
| 293 | 73 | \(2.13883633\cdot10^{-6}\) | 0.516918 | 0.973367 |
| 367 | 183 | \(1.06690065\cdot10^{-6}\) | 0.559212 | 0.981685 |

The 6,861 spacing ratios give mean \(0.528592\). The large-matrix GOE reference reported by Atas et al. is \(0.5307\) [ABGR]; Poisson gives \(2\log 2-1=0.386294\), by integrating the ratio of two independent exponential gaps. For an independent numerical check of the GOE reference, the protocol below gives \(0.530570\) with Monte Carlo standard error \(0.001303\) across 192 draws. The 8,755 sector eigenvectors give mean relative IPR \(0.967292\), against the exact real Haar value one.

| \(L\) | Contributing sectors | Intervals | Mean count | \(\Sigma^2(L)\) |
|---:|---:|---:|---:|---:|
| 1 | 142 | 56,041 | 0.988276 | 0.445911 |
| 2 | 142 | 54,621 | 1.985280 | 0.575276 |
| 4 | 142 | 51,781 | 3.976381 | 0.702808 |
| 8 | 134 | 46,083 | 7.975414 | 0.754099 |
| 16 | 111 | 35,738 | 15.976160 | 0.773957 |

The observed spacing ratio is close to the large-matrix GOE reference, and the variances are below the unit-rate Poisson values \(L\) on this range. Intervals overlap, and a smooth fit is removed separately from each finite spectrum, which can suppress longer-range fluctuations. The IPR is basis-dependent, and the normalization in (55) pertains to the resolved sector coordinates. The limiting spectral law and the square-root norm scale remain open.

## 8. Squarefree Composite CRT Tensor Skeleton

Let \(Q>1\) be odd and squarefree, \(N=2Q\), and write \(m=Q^2\). Coordinates at \(p\mid Q\) are taken modulo \(m_p=p^2\). Let \(\alpha_p\) be the inverse of \(m/m_p\) modulo \(m_p\). Then for \(x\in\mathbb Z/m\mathbb Z\) with components \(x_p\),
$$
e_m(x)=\prod_{p\mid Q}e_{p^2}(\alpha_p x_p),\qquad
C_Q=\bigotimes_{p\mid Q}C_p,\qquad
T_{Q,b}=\bigotimes_{p\mid Q} T_{p,\alpha_p b_p}.
\tag{56}
$$
Indeed the CRT representative is \(\sum_p (m/m_p)\alpha_p x_p\bmod m\). Counting measure factors, \(\varphi(m)=\prod_p\varphi(p^2)\), and the two shell constraints split componentwise, giving the factorization of \(C_Q\). The Fourier factors have normalization \(\prod_p p^{-4}=m^{-2}\), so compression gives the last identity. The local valuation of \(N\) is one, with local \(\nu_p=N/p\bmod p\) a unit. The big-cell shell phase has the form (18) at modulus \(m\), and \(b\mapsto(\alpha_p b_p)_p\) ranges independently over the local unit multipliers.

For \(S\subset\{p:p\mid Q\}\) let \(\Gamma_S\) be the tensor of the local primitive projector \(I-E_1\) for \(p\in S\) and the local low projector \(E_1\) otherwise. Let \(P_Q\) be the coordinate projection to the odd integers \(1\le M<2Q\) prime to \(Q\). Since \(Q\) is odd, this is one representative of every unit modulo \(Q\). Each local projector has zero entries between different residues modulo \(p\), and diagonal \(1-1/p\) or \(1/p\), respectively. Thus
$$
P_Q\Gamma_S P_Q=w_S I_{P_Q},\qquad
w_S=\prod_{p\in S}(1-1/p)\prod_{p\mid Q,\ p\notin S}p^{-1}.
\tag{57}
$$
In particular the all-high mass of each short vector is exactly \(\varphi(Q)/Q\) times its squared norm. More generally the mass in a mixture of orthogonal sectors is the sum of their weights. The short space need not be a tensor product of locally chosen windows. Equation (57) follows from the global transversal to the residue fibers.

Let \(s=\omega(Q)\), let \(S_*\) be the set of all prime factors, and let \(K=\sum_g c_g C_Q^*\rho(g)C_Q\) use unit big-cell elements. If \(\|I_{P_Q}-P_Q K P_Q\|\le\varepsilon_0<1\), the diagonal entry bound \(4^s/Q^2\) from (8) and (56) gives the first inequality in (58) for every odd squarefree \(Q>1\). Whenever \(Q\ge11\) is odd squarefree (in particular, for every composite odd squarefree \(Q\), since the smallest such integer is \(15\)), the centered slots \(t\in\{1,2,4\}\) defined by \(M=Q+2t\) all satisfy \(1\le M<2Q\) and \((M,Q)=(2t,Q)=1\), so they occur in \(P_Q\). The two positions \((2,2)\) and \((1,4)\) have identical all-high entries, by \(N^2=0\bmod Q^2\) and the equality of their centered products. In the full approximation, the difference of these entries has modulus at least \(1-2\varepsilon_0\). All other sectors are bounded entrywise by \(2^s/Q^2\), and there are \(2^s-1\) of them. Moreover an entry of \(P_Q\Gamma_S K\Gamma_S P_Q\) is bounded by \(w_S\|\Gamma_S K\Gamma_S\|\) by (57) and Cauchy–Schwarz. Writing \(x_+=\max(x,0)\), we obtain
$$
\begin{gathered}
\sum_g|c_g|\ge (1-\varepsilon_0)Q^2/4^s\qquad (Q>1),\\
\sum_g|c_g|\ge (1-2\varepsilon_0)_+Q^2/[2(4^s-2^s)],\qquad
\sum_{S\ne S_*}w_S\|\Gamma_S K\Gamma_S\|\ge (1-2\varepsilon_0)_+/2\qquad (Q\ge11).
\end{gathered}\tag{58}
$$
For odd squarefree \(Q\ge11\), if sectors may instead have independent coefficients, the same collision shows that the total coefficient mass outside the all-high sector is at least \((1-2\varepsilon_0)_+Q^2/2^{s+1}\), and in particular all-high recovery alone retains the full short-identity obstruction \(1/2\). By contrast, the third inequality of (58) does not extend to \(Q=3\): at \(Q=3\), \(N=6\), modulus \(9\), and short window \(P_3=\{1,5\}\), the frequencies \(1\) and \(4\) share the same low-conductor block while \(P_3(T_1-T_4)P_3=\alpha I_{P_3}\) with \(\alpha=\tfrac29(\cos\tfrac{2\pi}{9}+\cos\tfrac{\pi}{9})>0\), so \(K=(T_1-T_4)/\alpha\) gives exact short recovery with \(E_1KE_1=0\).

For exact recovery, at \(p\mid Q\) set \(J_\nu=\{-\nu_p(z+z^{-1}):z\in\mathbb F_p^\times\}\). The relation \(z+z^{-1}=w+w^{-1}\) is equivalent to \(w=z\) or \(w=z^{-1}\), so \(|J_\nu|=(p+1)/2<p\). Its complement is invariant under sign. Take \(r_0\notin J_\nu\) and, for local unit frequencies \(b\), define
$$
c^{(p)}_b=\cos(2\pi(2\nu_p)b/p)-\cos(2\pi r_0 b/p).
\tag{59}
$$
Its value at \(b=0\bmod p\) is zero. The sum over the \(p\) lifts of any nonzero \(b\bmod p\) annihilates the local high block, since its additive phase is a unit. For the low term in (11), additive orthogonality in \(b\bmod p\) yields \(p^2/2\) precisely at the phases \(\pm2\nu_p\) and zero on every other point of \(J_\nu\). The values \(\pm r_0\) are outside \(J_\nu\). The phases \(\pm2\nu_p\) require \(z/w=\pm1\), by the two repeated-root equations \(u+u^{-1}=\pm2\), so both signed roots give \(p^2/2\) on pairs congruent modulo \(p\) and neither does otherwise. The factor \(p^{-2}\) from (8) shows \(\sum_b c^{(p)}_b T_{p,b}=pE_1\) on the ambient slots.

If \(r_0=0\), the sum of absolute values of the coefficient function over \(b\bmod p\) is \(p\), since \(1-\cos\) is nonnegative with mean one. If \(r_0\ne0\), orthogonality of distinct nonzero cosine frequencies modulo sign gives a sum of squares \(p\), so the sum of absolute values is at most \(p\) by Cauchy–Schwarz. Including lifts, the local mass is at most \(p^2\). Tensor these coefficients using (56); the mass is at most \(\prod_p p^2=Q^2\) and the ambient result is \(Q\Gamma_\varnothing\). Equation (57) compresses it to \(I_{P_Q}\).

## 9. Adelic Congruence Depth Bridge and Ramified Hecke Operators

### 9.1. Finite mixed model and principal idempotents

On the \(y\)-variables use the partial transform \((\mathcal M f)(x,\xi)=q^{-1}\sum_y e_q(y\cdot\xi)f(x,y)\). The normalization is unitary by additive orthogonality on \(A^2\). It sends the finite split Weil action to pullback by right multiplication on \(X=[x,\xi]\): the actions of \(n(u)\), \(a(t)\), and \(w\) become \((x,\xi+ux)\), \((tx,t^{-1}\xi)\), and \((\xi,-x)\), respectively. For the first action this follows by moving the quadratic phase into the additive transform, and for the second by substituting \(ty\) for \(y\). For the Weyl action the \(y\)-sum fixes the input coordinate \(x'=\xi\); its remaining phase is \(e_q(-x\cdot y')\). These matrices generate \(\mathrm{SL}_2(A)\): if the lower-left entry is a unit use (18), and otherwise the top-left is a unit and a lower unipotent clears the lower-left entry. Lower unipotents are conjugate to upper unipotents by \(w\). This proves the claimed model on the entire compact finite action.

Let \(K_0=\mathrm{SL}_2(\mathbb Z_p)\) and \(K_j=\ker(K_0\to\mathrm{SL}_2(\mathbb Z/p^j\mathbb Z))\) for \(j\ge1\). Let \(e_j\) denote normalized Haar probability measure on \(K_j\), acting as the orthogonal projection to its fixed subspace. Under compact averaging the finite action factors through level \(k\). For \(j<\ell\), the element \(n(p^j)\in K_j\) acts on \(Cf\) by the scalar \(e_q(p^j N)\ne1\). Right invariance of Haar measure implies \(e_j C=0\).

Suppose \(j\ge\ell\), so \(j\ge1\). On \(x_1,x_2\) units set \(u_i=\xi_i/x_i\). Directly applying \(\mathcal M\) to the slot embedding gives
$$
(\mathcal M C f)(x,\xi)
=q^{-1}\phi^{-1}\mathbf1_{\{x_1,x_2\in G\}}
e_q(Nu_2)\sum_{M\in G} f(M)e_q(M(u_1-u_2)).
\tag{60}
$$
For \(f=E_j f\) the sum vanishes unless \(u_1-u_2\in p^{k-j}A\), by orthogonality on each fiber in (2). For \(g=\left(\begin{smallmatrix}a_0&b_0\\c_0&d_0\end{smallmatrix}\right)\in K_j\), right multiplication preserves the unit status of both \(x_i\), since \(x_i'=a_0x_i+c_0\xi_i\equiv x_i\bmod p\). When both are units,
$$
u_i'=\frac{b_0+d_0u_i}{a_0+c_0u_i},\qquad
u_1'-u_2'=\frac{u_1-u_2}{(a_0+c_0u_1)(a_0+c_0u_2)} .
\tag{61}
$$
The support condition is invariant, and on that support the second frequency in (60) is unchanged modulo \(q\), because the denominator is one modulo \(p^j\). Also \(u_2'-u_2=0\bmod p^j\), so the first phase is unchanged by \(r+j\ge k\). Thus \(CE_j f\) is \(K_j\)-invariant.

For the reverse equality, average first over diagonal matrices \(a(t)\) with \(t\in1+p^j\mathbb Z_p\). As \(t^2 N=N\bmod q\), their pullbacks permute the slots by \(M\mapsto t^{-2}M\). Squaring on \(1+p^j A\) is bijective by unique root lifting from \(1\bmod p\); this subgroup acts transitively and uniformly on every fiber modulo \(p^j\). The diagonal average of \(Cf\) is \(CE_j f\). The Haar average over \(K_j\) absorbs the diagonal average on the right, so
$$
e_j C=
\begin{cases}
0,&0\le j<\ell,\\
CE_j,&\ell\le j\le k .
\end{cases}\tag{62}
$$

### 9.2. Local-to-global normalization

Take \(V=\mathbb Q^2\oplus\mathbb Q^2\) with the same split form. Use the global additive character obtained from a standard character of \(\mathbb A/\mathbb Q\) by scaling the argument by \(q^{-1}\), choosing the sign so that it restricts to \(e_q\) on \(\mathbb Z_p\) in the residue coordinates. Relative to the standard self-dual scalar measure this multiplies the local measure by \(q^{1/2}\) at \(p\) and by \(q^{-1/2}\) at the real place. Each residue cell modulo \(p^k\) in \(\mathbb Z_p^4\) has volume \(q^{-2}\), so
$$
(i_p F)(v)=q\,\mathbf1_{\mathbb Z_p^4}(v)F(v\bmod q)
\tag{63}
$$
is an isometry from the finite counting-measure cell. On this cell the \(p\)-adic Weil operators for \(K_0\) intertwine with the finite ones. For the unipotent and unit diagonal this follows by their formulas. For \(w\), the annihilator of \(p^k\mathbb Z_p^4\) with this character is \(\mathbb Z_p^4\); integrating the finite phase over each residue coset gives the \(q^{-2}\) Fourier normalization. These elements generate \(K_0\) by the same elimination argument as over \(A\).

Fix a Schwartz factor at infinity and the lattice indicators at other finite places. The local character has conductor \(\mathbb Z_v\) there, and their lattice vectors are spherical under \(\mathrm{SL}_2(\mathbb Z_v)\): the unipotent phase is trivial on the lattice, the unit diagonal preserves it, and the lattice is self-dual under the split form. The tensor embedding \(\mathcal C f=(i_p C f)\otimes\Phi^{(p)}\) satisfies (62) with \(\mathcal C\) in place of \(C\), where \(e_j\) is inserted at \(p\). The same identity holds after theta summation. For fixed adelic translates the rational points meeting the finite-place compact supports lie in a lattice of bounded denominators, while the archimedean Schwartz factor makes the sum absolutely convergent. On the embedded cell the compact \(p\)-adic action has only finitely many distinct translates, so Haar averaging can be interchanged with this sum. The group action in the theta variable is right translation, giving the claimed local-to-global intertwining.

### 9.3. Spheres, ramified Weyl operators and the arithmetic boundary

A spherical \(p\)-adic Hecke operator has \(e_0\) as a right convolution factor, so it annihilates \(\mathcal C f\) by (62). Since \(w\in K_0\) normalizes each \(K_j\), the successive differences satisfy, for \(1\le j\le k\),
$$
\rho((e_j-e_{j-1})*\delta_w)\mathcal C=
\begin{cases}
0,&j<\ell,\\
\rho(w)\mathcal C E_\ell,&j=\ell,\\
\rho(w)\mathcal C(E_j-E_{j-1}),&j>\ell .
\end{cases}\tag{64}
$$
The base term uses the whole space \(E_\ell\). This agrees with the low-conductor cutoff of Theorem 1; the vanishing middle block of the compression is a separate statement about pairing with the slot image after applying \(w\).

For the tree interpretation, the vertex of the standard lattice is the center. A vertex at distance \(j\ge1\) has a unique representative lattice between \(p^j\mathbb Z_p^2\) and \(\mathbb Z_p^2\) with elementary divisors \((0,j)\). In elementary-divisor coordinates the chain of lattices with exponents \((0,i)\), \(0\le i\le j\), has length \(j\). An index-\(p\) step changes the difference of the two exponents by one, so no shorter chain connects the vertex to the center. Its reduction modulo \(p^j\) is a free rank-one direct summand generated by a primitive vector, and all such lines occur. Edges toward the center are reduction to the corresponding line modulo the preceding power, as follows by adjoining \(p^{j-1}\mathbb Z_p^2\) to the lattice. A member of \(K_0\) fixing every line at radius \(j\) is scalar modulo \(p^j\), by testing the lines of the two coordinate vectors and their sum. Its determinant is one and \(p\) is odd, hence it is \(\pm I\bmod p^j\). Conversely these scalar congruences fix each vertex of the sphere and its predecessors. The pointwise sphere and ball fixer is therefore \(\{\pm I\}K_j\). The central element \(-I\) fixes \(C f\) and its cyclic translates at \(p\). On that representation, \(e_j\) is exactly projection to vectors fixed by the pointwise sphere fixer. The difference \(e_j-e_{j-1}\) is the orthogonal increment; (64) applies \(w\) to this increment. Radial averaging on the tree concerns a different action on vertices.

For the original Goldbach weights let \(a_M=\Lambda(M)\), \(v_M=\Lambda(N-M)\) on \(I_N\). Let \(G(N)=\sum_{m+n=N,\ m,n\ge1}\Lambda(m)\Lambda(n)\), and let \(\mathcal E(N)\) be the contribution of pairs whose first entry is outside \(I_N\). If \(\mathfrak S(N)\) denotes the usual Goldbach singular series, the exact decomposition is
$$
\begin{aligned}
G(N)-N\mathfrak S(N)
&=\langle v,PT_1P a\rangle+\mathcal D(N),\\
\mathcal D(N)&=\langle v,(I_P-PT_1P)a\rangle+\mathcal E(N)-N\mathfrak S(N).
\end{aligned}\tag{65}
$$
The first term is the compressed Weyl pairing. The second is the centered complementary period identified for the depth-two model in [P14, P15]. Cancellation in this centered period for the unchanged weights is an external arithmetic problem left open here. The exact local depth identities and the two-digit operator average do not estimate the centered period.

## Appendix A. Lean 4.36.0 Finite-Core Certificate and Kernel Audit

### A.1. Verified modules, fingerprints, and line allocation

The finite algebraic core of this paper is formalized and kernel-verified in Lean 4.36.0 across two main library modules imported by `lean/FareyGoldbach.lean` (83 modules total) and two standalone audit files:

| File | Lines | Env decls / thms | Audited `#check` decls / thms | Owned consts | `#check` manifest SHA-256 | File SHA-256 |
|:---|---:|---:|---:|---:|:---|:---|
| `lean/FareyGoldbach/PrimePowerWeilCompressions.lean` | 2,205 | 222 / 186 | — | 381 | — | `185e31d2e3c0f534696a90f79b430c6179c5cd68ddb9aa110956166c51ea50d8` |
| `lean/tests/RouteP24Audit.lean` | 259 | 0 / 0 | 134 checks | — | `8999eb81207d365cf80d09476f447d588cfaa1a99781c55952ff0d076ec7baf9` | `fc8ac440094d0d908545818ee44534470960eaae3e7988b8fb875614a93d9968` |
| `lean/FareyGoldbach/PrimePowerWeilPointwise.lean` | 2,097 | 240 / 143 | 140 / 87 | 422 | — | `3a6e2774b58705fda7a88e3ef0f661d3d2f3ce786813a363892e2ef7c0ea7bf2` |
| `lean/tests/RouteP24PointwiseAudit.lean` | 374 | 0 / 0 | 140 checks | — | `1236bf29ef2e37f35b27ac60e027a5691903d8c7b8fc65a19a2ae48d8b9d51f6` | `970e265bf5a6bd19c599de43de81af1a79b1113fdbd9972e45c926f9139abb0d` |

Under the uniform non-private, non-internal environment filter `!(isPrivateName name || (privateToUserName name).isInternal)` of `RouteP24Audit.lean` (which retains public structure projections), `PrimePowerWeilCompressions.lean` exports `222` public declarations (`186` theorems) and `PrimePowerWeilPointwise.lean` exports `240` public declarations (`143` theorems, including `20` public projections, `11` of which are theorem projections; also excluding `env.isProjectionFn` gives `220` declarations and `132` theorems). The explicit authored audit manifest in `RouteP24PointwiseAudit.lean` covers `140` explicitly authored top-level public declarations (`87` theorems), while `RouteP24Audit.lean` checks `134` key public declarations. Each `#check` manifest hash is the SHA-256 digest of the trimmed `#check` lines in file order joined by LF with no trailing newline.

#### Primary module section map (`PrimePowerWeilCompressions.lean`)

| Section block | Line range | Formalized finite content | Paper equations |
|:---|:---|:---|:---|
| Fibers, Ramanujan cut, fiber cardinalities | 23–393 | `SameFiber`, `E`, `Q`, orthogonality (`E_mul`, `sum_Q_top`), `ramanujan_eq`, `fiber_card` | (1)–(3), (15) |
| Stationary phase, hyperbolic chart, Mellin & two-digit average | 394–837 | `hyperbolic_chart_forward`/`backward`, `mellin_gram`, reduced differences, signed-cycle gauge | (6)–(14), (26)–(35) |
| Exact digit/Gauss sums, root mass, recovery & synthesis | 838–1404 | Gauss magnitude, nilpotent digit cancellation, conductor-$p$ root-mass correction, Fourier synthesis | (16)–(25) |
| CRT tensor projectors, principal depth, mixed model, divisor & cube-root lift | 1405–2205 | `TensorCRT`, `PrincipalDepth`, `mixedSlope_E_cutoff`, `principal_mixedSlope_E_invariant`, `square_difference_divisor_budget`, `cube_root_short_window_separation` | (56)–(64) |

#### Pointwise extension section map (`PrimePowerWeilPointwise.lean`)

| Section block | Line range | Formalized finite content | Paper equations |
|:---|:---|:---|:---|
| 1. Energy and opposite pairs | 16–622 | Exact ordered paired-sextuple count $D(d)=15d^3-45d^2+40d$, opposite-pair transport and words | (36)–(39) |
| 2. Stationary phase and quotient coordinates | 623–761 | Hensel linearization, orbit linearization, quotient-lattice coordinate transfer | (40)–(43), (47) |
| 3. Height and saving exponents | 762–863 | Exact algebraic/Weil exponent balance identities ($\delta=1/18$ and $\delta=1/15$) | (46), (52) |
| 4. Finite Hölder and counting norm | 864–1719 | Double Hölder bridge, tensor-power constant elimination (`normalized_pointwise_ninth`, constant $1$) | (48)–(50) |
| 5. Unit-frequency Weyl matrix | 1720–1856 | `unitWeylMatrix`, `unitWeylMatrix_one`, counting-space test-vector norm transfer, `allUnit_implies_fixed` | (6), (51) |
| 6. Depth-three Theorem 7 assembly | 1857–2097 | `Theorem7EnergyInputs`, `theorem7_algebraic_seven_halves`, `theorem7_weil_seventeen_fifths` into `FixedWeylPowerSaving` | (36)–(52) |

### A.2. Executed kernel verification record

All four files contain zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or `native_decide`, and zero local path leaks. The full local Lean 4.36.0 verification suite passed with exit code `0` on every command:

| Verification command | Result |
|:---|:---|
| `lake --log-level=error build +FareyGoldbach:olean` (83 modules, 19,392 jobs) | Exit `0` |
| `lake env lean -DwarningAsError=true --trust=0 -o .lake/build/audit/RouteP24Audit.olean tests/RouteP24Audit.lean` | Exit `0` |
| `lake env lean -DwarningAsError=true --trust=0 -o .lake/build/audit/RouteP24PointwiseAudit.olean tests/RouteP24PointwiseAudit.lean` | Exit `0` |
| `lake env leanchecker FareyGoldbach.PrimePowerWeilCompressions` (381 owned constants) | Exit `0` |
| `lake env leanchecker FareyGoldbach.PrimePowerWeilPointwise` (422 owned constants) | Exit `0` |
| Direct `leanchecker RouteP24Audit` with `LEAN_PATH=".lake/build/audit;<lake LEAN_PATH>"` | Exit `0` |
| Direct `leanchecker RouteP24PointwiseAudit` with `LEAN_PATH=".lake/build/audit;<lake LEAN_PATH>"` | Exit `0` |

Because Lake 4.36.0's `lake env` prepends `.lake/build/lib/lean` ahead of any inherited `LEAN_PATH`, the two audit checks invoke the `leanchecker` binary directly in a child process whose `LEAN_PATH` begins with `.lake/build/audit` followed by `lake env printenv LEAN_PATH`, guaranteeing resolution of the freshly compiled audit artifacts `.lake/build/audit/RouteP24Audit.olean` (SHA-256 `f7587fb67b4dfa64c35f4a0a18ce68e56b154227e9fd969f255995bcef56214e`) and `.lake/build/audit/RouteP24PointwiseAudit.olean` (SHA-256 `1d92792289a8df330d014aa7e914e64c78515f2fd95a5b167afdc700cd481abd`). Because the two audit files contain verification commands (`#check`, `#print axioms`, and metaprogramming checks) rather than replayable theorem declarations, kernel verification of their assertions rests on elaborating and executing both audit sources under `-DwarningAsError=true --trust=0`, while `leanchecker` independently replays all `381` and `422` owned declarations of the two library modules. Transitive axiom inspection across all `381` owned constants of `PrimePowerWeilCompressions.lean` and all `422` owned constants of `PrimePowerWeilPointwise.lean` reports exclusively the standard Lean core axioms `[propext, Classical.choice, Quot.sound]`.

### A.3. Analytic, finite-instantiation, and geometric boundary

The Lean modules formalize the finite algebraic, combinatorial, character-orthogonality, finite Hölder/tensor-power, and assembly reductions without axiomatizing any final theorem or introducing circular norm hypotheses. The uniform Fourier \(\ell^1\)-mass hypothesis for the sampled cutoff has a named Lean proposition (`SampledCutoffMassBound` in `PrimePowerWeilCompressions.lean`, checked in `RouteP24Audit.lean`), while the smooth cutoff construction and its analytic verification are proved in prose. For Theorem 7, the structure `Theorem7EnergyInputs` (specifically `Theorem7EnergyInputs.windows`) packages both the analytic common-projection energy bound and the finite branch/matrix instantiation data — namely the four branch sets with their fiber/injectivity hypotheses and the exact matrix identity connecting `unitWeylMatrix` to the four branch test terms corresponding to (36)–(37) and (51); accordingly, `theorem7_algebraic_seven_halves` and `theorem7_weil_seventeen_fifths` formally verify the conditional implication from those explicit inputs to `AllUnitWeylPowerSaving` and `FixedWeylPowerSaving`. The remaining analytic and geometric arguments are proved in prose or cited from the literature without Lean interfaces in the current modules: specifically, Katz's level-\(p\) bound, the five-dimensional quotient-lattice point count and rational-function Weil energy estimate in §§6.3–6.5, the compact-group Haar limit in Proposition 7.1, and the adelic Schwartz-space and Bruhat–Tits tree geometric identification in §9. Both the floating-point spectral diagnostics in Appendix B.1 and the exact integer six-variable energy counts in Appendix B.2 remain strictly independent of the Lean kernel.

## Appendix B. Reproducible Numerical Verification Protocol

### B.1. Norm, spacing and eigenvector verification

The verifier below ran in memory with Python 3.14.7, NumPy 2.4.4 and SciPy 1.17.1. The phase and sector checksums are exact SHA-256 hashes of integer data. For phase data, append the prime, then for each class the dimension, ordered slots, high exponent matrix, and low exponent matrix. Every integer is unsigned 32-bit little-endian, and matrices are serialized in row-major order. The class representatives are \(1\) and the least positive nonsquare, in that order. The root residue modulo \(p\) is chosen by the ascending enumeration in the code, which keeps the larger of the two roots. The sector digest appends the prime and sector count, then for each retained sector its class index, its sign (signed 32-bit little-endian), its dimension, and its ordered slot representatives.

| Exact data | SHA-256 |
|:---|:---|
| Integer phases and slot lists | `02f7c19d2d6745f13dd66c532d9bf27dd040d9cf9b8ff132b63647a702730a42` |
| Symmetry-sector decomposition | `a2631158c2094f089a0b2ab71156bc4cb569876c32462220e114033db9575fdf` |

Every matrix in the run was checked by reconstructing \(x,y\) from the two integer exponents and testing both root equations and the same-sign congruence. An independent evaluation of the complete sums in (6) was performed at \(p=3,5,7\); the maximum absolute discrepancies on matrices scaled by \(q\) were \(1.70\cdot10^{-15}\), \(2.65\cdot10^{-15}\), and \(1.52\cdot10^{-15}\), respectively. That check tests the phase signs and normalization independently of the chart. Cross-class entries vanish by the nonsquare criterion in §2.

The eigensolver receives the sector matrices multiplied by \(q\) and the norms are rescaled back. Spacing ratios for \(p\ge29\) use the spectrum after removing \(\lfloor D/10\rfloor\) eigenvalues from each end; the reported sample pooled all individual ratios with equal weight. The retained gaps were above \(10^{-10}\) in the scaled matrices. IPR uses every eigenvector of these sectors, each with equal weight, in the orthonormal sector basis. For number variance use \(p\ge53\): divide energies by their maximal absolute value, fit rank \(i+1/2\) as a degree-five Chebyshev polynomial in scaled energy, and retain indices from \(\lceil0.15D\rceil\) up to, and excluding, \(\lfloor0.85D\rfloor\). Use consecutive starting points separated by \(0.1\) in unfolded coordinates beginning at the first retained level, counting levels in \((x,x+L]\) only when the interval remains in the retained range. Omit sectors whose fitted unfolded values are not strictly increasing on the retained discrete levels `ev[lo:hi]` (matching `np.any(np.diff(y)<=0)` in `unfolded_counts` below, which rejects both decreases and equal consecutive values on `ev[lo:hi]` while not testing continuous monotonicity elsewhere on the polynomial fit interval), and omit sectors with retained length less than \(L+1\). Pool the interval counts and use the population variance. The GOE check uses the \(\beta=1\) tridiagonal Hermite model [DE] with independent samples, using the same fractional trim. Its quoted error is computed from the replicate means.

```python
import hashlib, math, struct, sys
import numpy as np
from scipy import linalg
from scipy.version import version as scipy_version

def prime(n):
    return n > 1 and all(n % j for j in range(2, math.isqrt(n)+1))

def block_data(p):
    q = p**3
    slots = [m for m in range(1,2*p,2) if m != p]
    sq = {x*x % p: x for x in range(1,p)}
    kap = next(x for x in range(2,p) if x not in sq)
    out = []
    for c in (1,kap):
        inv = pow(c,-1,q)
        ms = [m for m in slots if m*inv % p in sq]
        def root(D):
            x = sq[D%p]
            for m in (p,p*p):
                x += m*((D-x*x)//m*pow(2*x,-1,p)%p)
            assert x*x % q == D%q
            return x
        a = p*pow(2*c,-1,q)%q
        z = []
        for m in ms:
            s = root(m*inv)
            D = ((m-2*p)*inv)%q
            t = root(D)
            z.append((s+t)*pow(2,-1,q)%q)
        prod = np.multiply.outer(np.array(z,dtype=np.int64),z)%q
        rat = np.multiply.outer(np.array(z,dtype=np.int64),
                                [pow(x,-1,q) for x in z])%q
        high = 4*c*(prod+a*a%q*np.vectorize(
            lambda x: pow(int(x),-1,q),otypes=[np.int64])(prod))%q
        low = 2*p*(rat+rat.T)%q
        quarter = pow(4,-1,q)
        x = ((high+low)*quarter)%q
        y = ((high-low)*quarter)%q
        assert np.all(x%p == y%p)
        assert np.array_equal(x*x%q,np.multiply.outer(ms,ms)%q)
        ns = [2*p-m for m in ms]
        assert np.array_equal(y*y%q,np.multiply.outer(ns,ns)%q)
        return_sign = (-1)**((p-1)//2)
        mat = (2/q)*(return_sign*np.cos(2*np.pi*high/q)+np.cos(2*np.pi*low/q))
        out.append((ms,high,low,mat))
    return out

def verify_direct(p, data):
    q = p**3
    u = np.array([j for j in range(1,q) if j%p], dtype=np.int64)
    iv = np.array([pow(int(x),-1,q) for x in u], dtype=np.int64)
    def kl(D):
        return np.exp(-2j*np.pi*((u+D*iv)%q)/q).sum()
    err = 0.
    for ms, hi, lo, mat in data:
        for i,m in enumerate(ms):
            for j,n in enumerate(ms):
                x = kl(m*n%q)*kl((2*p-m)*(2*p-n)%q)/q**2
                err = max(err,abs(q*(x-mat[i,j])))
                for h,l in ((int(hi[i,j]),int(lo[i,j])),):
                    r = (h+l)*pow(4,-1,q)%q
                    s = (h-l)*pow(4,-1,q)%q
                    assert r*r%q == m*n%q and s*s%q == (2*p-m)*(2*p-n)%q
    return err

def unfolded_counts(ev, ell):
    n = len(ev)
    i = np.arange(n)+.5
    x = ev / max(abs(ev))
    fit = np.polynomial.Chebyshev.fit(x,i,5)
    y = fit(x)
    lo, hi = int(np.ceil(.15*n)), int(np.floor(.85*n))
    y = y[lo:hi]
    if np.any(np.diff(y)<=0) or y[-1]-y[0]<ell+1:
        return np.array([],dtype=int)
    starts = y[0]+.1*np.arange(1+int(np.floor((y[-1]-ell-y[0])/.1)))
    return np.searchsorted(y,starts+ell,side='right')-np.searchsorted(y,starts,side='right')

def symmetry_blocks(p, data):
    if p%4==3:
        assert np.allclose(data[0][3], data[1][3][np.ix_(
            [data[1][0].index(2*p-m) for m in data[0][0]],
            [data[1][0].index(2*p-m) for m in data[0][0]])],atol=1e-12)
        yield 0,0,data[0][0],p**3*data[0][3]
        return
    for cls,(ms,_,_,mat) in enumerate(data):
        i = [j for j,m in enumerate(ms) if m<p]
        j = [ms.index(2*p-ms[k]) for k in i]
        A=mat[np.ix_(i,i)]
        B=mat[np.ix_(i,j)]
        assert np.allclose(A,mat[np.ix_(j,j)],atol=1e-12)
        assert np.allclose(B,mat[np.ix_(j,i)],atol=1e-12)
        for sign in (1,-1):
            yield cls,sign,[ms[k] for k in i],p**3*(A+sign*B)

ps = [p for p in range(5,500) if prime(p)][:71]
digest=hashlib.sha256()
sector_digest=hashlib.sha256()
norms, ratios, ipr = [], [], []
numbers={L:[] for L in (1,2,4,8,16)}
counts_blocks={L:0 for L in numbers}
reps=[]
for p in ps:
    q=p**3
    norm, rr, ii = 0., [], []
    data=block_data(p)
    digest.update(struct.pack('<I',p))
    for ms, hi, lo, mat in data:
        digest.update(struct.pack('<I',len(ms)))
        for ar in (ms,hi,lo):
            digest.update(np.asarray(ar,dtype='<u4').tobytes(order='C'))
    sectors=list(symmetry_blocks(p,data))
    sector_digest.update(struct.pack('<II',p,len(sectors)))
    for cls,sign,ms,mat in sectors:
        n=len(ms)
        sector_digest.update(struct.pack('<IiI',cls,sign,n))
        sector_digest.update(np.asarray(ms,dtype='<u4').tobytes(order='C'))
        ev,v=linalg.eigh(mat,driver='evd')
        norm=max(norm,max(abs(ev))/q)
        if p>=29:
            trim=n//10
            spac=np.diff(ev[trim:n-trim])
            if np.any(spac<=1e-10):
                raise ValueError('Unresolved eigenvalue gaps in retained spectrum')
            rr.extend(np.minimum(spac[:-1],spac[1:])/np.maximum(spac[:-1],spac[1:]))
            ii.extend(np.sum(v**4,axis=0)*(n+2)/3)
            if p>=53:
                for L in numbers:
                    cc=unfolded_counts(ev,L)
                    if len(cc):
                        numbers[L].extend(cc)
                        counts_blocks[L]+=1
    norms.append(norm)
    ratios.extend(rr)
    ipr.extend(ii)
    if p in [5,13,29,53,101,199,293,ps[-1]]:
        reps.append((p,n,norm, np.mean(rr) if len(rr) else float('nan'),
                     np.mean(ii) if len(ii) else float('nan')))
print('versions',sys.version.split()[0],np.__version__,scipy_version)
print('prime run',len(ps),ps[0],ps[-1])
print('input SHA-256',digest.hexdigest())
print('sector SHA-256',sector_digest.hexdigest())
print('direct errors', [(p,verify_direct(p,block_data(p))) for p in (3,5,7)])
print('slopes',[(l,len([p for p in ps if p>=l]),
                np.polyfit(np.log([p for p in ps if p>=l]),
                np.log([v for p,v in zip(ps,norms) if p>=l]),1)[0])
                for l in (5,29,53,101)])
print('spacing',len(ratios),np.mean(ratios), 'Poisson',2*math.log(2)-1)
print('ipr relative Haar',len(ipr),np.mean(ipr))
for L, c in numbers.items():
    print('number',L,counts_blocks[L],len(c),np.mean(c),np.var(c))
print('representatives')
for row in reps: print(*row)

rng=np.random.default_rng(2415)
goe=[]
for _ in range(192):
    n=384
    ev=linalg.eigvalsh_tridiagonal(rng.normal(0,np.sqrt(2),n),
                                  np.sqrt(rng.chisquare(np.arange(n-1,0,-1))))
    gaps=np.diff(ev[n//10:n-n//10])
    goe.append(np.mean(np.minimum(gaps[:-1],gaps[1:])/
                       np.maximum(gaps[:-1],gaps[1:])))
print('GOE simulated',len(goe),np.mean(goe),np.std(goe,ddof=1)/np.sqrt(len(goe)))
```

### B.2. Exact six-variable energy diagnostics

The entries below subtract the common paired contribution \(D(p-1)\) in (39). The two triples of columns refer to the square-class representatives \(\kappa=1\) and \(\kappa=\nu\), where \(\nu\) is the least positive nonsquare modulo \(p\). The code constructs the signed roots from the two Hensel-lifted square roots in (9). It verifies the fiber congruence (36), compares the two group projections onto \(W\), and counts ordered triple sums over the respective product groups in (37). The weighted enumeration uses multiplicities \(1,3,6\) for a triple with one, two, or three distinct elements. At \(p=11\) and \(p=59\), all three energies in each class are checked again by enumerating the ordered triples directly.

| \(p\) | \(\nu\) | High, \(1\) | Low, \(1\) | \(W\), \(1\) | High, \(\nu\) | Low, \(\nu\) | \(W\), \(\nu\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 2 | 0 | 0 | 60 | 0 | 0 | 60 |
| 13 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 17 | 3 | 0 | 720 | 720 | 0 | 720 | 720 |
| 19 | 2 | 360 | 0 | 2,400 | 360 | 0 | 2,400 |
| 23 | 5 | 0 | 0 | 5,760 | 0 | 0 | 5,760 |
| 29 | 2 | 0 | 720 | 12,720 | 0 | 720 | 11,280 |
| 31 | 3 | 0 | 360 | 15,720 | 0 | 360 | 15,720 |
| 37 | 2 | 1,440 | 3,600 | 40,320 | 0 | 0 | 29,520 |
| 41 | 3 | 0 | 4,320 | 27,600 | 0 | 720 | 41,040 |
| 43 | 2 | 1,680 | 4,680 | 58,920 | 1,680 | 4,680 | 58,920 |
| 47 | 5 | 2,880 | 2,160 | 85,320 | 2,880 | 2,160 | 85,320 |
| 53 | 2 | 2,880 | 2,160 | 89,760 | 2,880 | 1,440 | 120,240 |
| 59 | 2 | 5,040 | 0 | 170,580 | 5,040 | 0 | 170,580 |

The 26 records are ordered first by prime, then by square class in the order \(1,\nu\). Their SHA-256 digest is `ab6e7f6388ff66a460e046643c2e1697074610ae0c58dc40233b3433c229a93e` after compact ASCII JSON serialization as in the script. At \(p=59\) the actual low set has no nonpaired sextuples, whereas the projection has 170,580 in each square class. This is an exact finite comparison between the branch energy and the upper bound obtained by projection.

```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import isqrt
import hashlib
import json

PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)

def signed_vectors(p, kappa):
    q = p**3
    a = p * pow(2*kappa, -1, q) % q
    c = kappa * pow(2, -1, p*p) % (p*p)
    slots = {(m*pow(kappa, -1, p))%p: m
             for m in range(1, 2*p, 2) if m != p}
    out = [[], [], []]
    for r in range(1, p):
        m = slots[r*r % p]
        def lift(target):
            z = r
            for base in (p, p*p):
                z += base * (((target-z*z)//base) *
                             pow(2*z, -1, p) % p)
            assert z*z % q == target % q
            return z
        s = lift(m*pow(kappa, -1, q))
        t = lift((m-2*p)*pow(kappa, -1, q))
        z = (s+t)*pow(2, -1, q) % q
        assert (z+a*pow(z,-1,q)) % q == s
        assert (z-a*pow(z,-1,q)) % q == t
        center = (m-p)//2
        assert -(p//2) <= center <= p//2
        assert (c*z*z-center) % (p*p) == 0
        out[0].append((z, pow(r, -1, p)))
        out[1].append((z % (p*p), pow(z, -1, p*p)))
        out[2].append((z % (p*p), pow(r, -1, p)))
    return out

def exact_energy(points, mod):
    counts = Counter()
    for i, j, k in combinations_with_replacement(range(len(points)), 3):
        x,y,z = points[i],points[j],points[k]
        key = ((x[0]+y[0]+z[0])%mod[0], (x[1]+y[1]+z[1])%mod[1])
        counts[key] += 1 if i == k else (3 if i == j or j == k else 6)
    assert sum(counts.values()) == len(points)**3
    return sum(v*v for v in counts.values())

def run():
    rows = []
    for p in PRIMES:
        assert p%2 and all(p%i for i in range(2,isqrt(p)+1))
        nu = next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
        d = p-1
        paired = 15*d**3-45*d**2+40*d
        for kappa in (1,nu):
            sets = signed_vectors(p,kappa)
            moduli = ((p**3,p),(p*p,p*p),(p*p,p))
            for points,(m,n) in zip(sets,moduli):
                assert len(set(points)) == d
                assert set(points) == {((-x)%m,(-y)%n) for x,y in points}
            for before in sets[:2]:
                assert [(x%(p*p),y%p) for x,y in before] == sets[2]
            checks = [exact_energy(v,m) for v,m in zip(sets,moduli)]
            h,l,w = [n-paired for n in checks]
            assert 0 <= h <= w and 0 <= l <= w
            if p in (11, 59):
                for v,(m,n),expected in zip(sets,moduli,checks):
                    brute = Counter(((a[0]+b[0]+c[0])%m,
                                     (a[1]+b[1]+c[1])%n)
                                    for a,b,c in product(v,repeat=3))
                    assert sum(f*f for f in brute.values()) == expected
            rows.append((p,kappa,h,l,w))
    assert [row for row in rows if row[0]==59] == [
        (59,1,5040,0,170580), (59,2,5040,0,170580)]
    return rows

rows=run()
for row in rows:
    print(*row)
print('rows',len(rows))
print('SHA-256',hashlib.sha256(json.dumps(
    rows,separators=(',',':')).encode('ascii')).hexdigest())
print('all assertions passed')
```

## References

- [ABGR] Y. Y. Atas, E. Bogomolny, O. Giraud and G. Roux, *Distribution of the ratio of consecutive level spacings in random matrix ensembles*, Phys. Rev. Lett. 110 (2013), 084101. [Publisher](https://doi.org/10.1103/PhysRevLett.110.084101)
- [Bai] S. Baier, *On certain bilinear sums with modular square roots and applications*. [Author preprint](https://arxiv.org/abs/2601.15448)
- [Ber] M. V. Berry, *Regular and irregular semiclassical wavefunctions*, J. Phys. A 10 (1977), 2083–2091. [Author copy](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/07/berry064.pdf)
- [BP] V. Blomer and A. Pascadi, *Bilinear forms with Kloosterman sums via quadratic characters*. [Author preprint](https://arxiv.org/abs/2607.24311)
- [CMS] G. Cliff, D. McNeilly and F. Szechtman, *Weil representations of symplectic groups over rings*, J. London Math. Soc. 62 (2000), 423–436. [Publisher](https://doi.org/10.1112/S0024610700001381)
- [Coh] T. Cochrane, *Exponential sums modulo prime powers*, Acta Arith. 101 (2002), 131–149. [Publisher](https://doi.org/10.4064/aa101-2-5)
- [CP] T. Cochrane and C. Pinner, *Using Stepanov's method for exponential sums involving rational functions*, J. Number Theory 116 (2006), 270–292. [Publisher](https://doi.org/10.1016/j.jnt.2005.04.001)
- [DE] I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002), 5830–5847. [Publisher](https://doi.org/10.1063/1.1507823)
- [Kat] N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Annals of Mathematics Studies 116, Princeton University Press, 1988. [Author copy](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf)
- [KR] P. Kurlberg and Z. Rudnick, *Hecke theory and equidistribution for the quantization of linear maps of the torus*, Duke Math. J. 103 (2000), 47–78. [Author preprint](https://arxiv.org/abs/chao-dyn/9901031)
- [KSSZ] B. Kerr, I. D. Shkredov, I. E. Shparlinski and A. Zaharescu, *Energy bounds for modular roots and their applications*, J. Inst. Math. Jussieu 24(5) (2025), 1765–1806. [Publisher](https://doi.org/10.1017/S1474748023000397)
- [MP] V. A. Marchenko and L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*, Math. USSR-Sb. 1 (1967), 457–483. [Publisher](https://doi.org/10.1070/SM1967v001n04ABEH001994)
- [MZ] D. Milićević and S. Zhang, *Distribution of Kloosterman paths to high prime power moduli*, Trans. Amer. Math. Soc. Ser. B 10 (2023), 636–669. [Publisher](https://doi.org/10.1090/btran/98)
- [P14] *Short-Support Seesaw Compression Modulo \(p^2\)*, companion repository manuscript (relative link resolves inside the repository layout; accompany or replace with a stable URL in standalone distribution). [Repository note](PAPER14_MOD_P2_SEESAW_CONTRACTION_DRAFT.md)
- [P15] *Supercontraction for the Split Seesaw Modulo \(p^2\)*, companion repository manuscript (relative link resolves inside the repository layout; accompany or replace with a stable URL in standalone distribution). [Repository note](PAPER15_MOD_P2_SEESAW_SUPERCONTRACTION_DRAFT.md)
- [RR] G. Ricotta and E. Royer, *Kloosterman paths of prime powers moduli*, Comment. Math. Helv. 93(3) (2018), 493–532. [Publisher](https://doi.org/10.4171/CMH/442)
- [RS] Z. Rudnick and P. Sarnak, *The behaviour of eigenstates of arithmetic hyperbolic manifolds*, Comm. Math. Phys. 161 (1994), 195–213. [Author copy](https://www.math.tau.ac.il/~rudnick/papers/Rudnick-Sarnak-eigenstates.pdf)
- [Toi] M. Tointon, *New bounds in the discrete analogue of Minkowski's second theorem*, Discrete Analysis (2024), Paper No. 7. [Author preprint](https://arxiv.org/abs/2303.07384)
