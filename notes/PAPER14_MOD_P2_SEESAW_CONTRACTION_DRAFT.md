# Paper 14. Short-Support Seesaw Compression Modulo \(p^2\)

**Proof draft for independent review**

## Abstract

We compute a compression of the split four-dimensional Weil Fourier operator on the norm shell \(Q=N\) modulo \(p^2\), where \(p\) is odd and \(v_p(N)=1\). In the basis indexed by the two hyperbolic-plane norm slots, the operator splits into a high-digit block equal to \(p^{-1}\) times an explicit unitary monomial matrix and a zero-digit block isometric to a twisted Kloosterman convolution on even functions. The decomposition gives a short-support norm bound \(p^{-1}+4p^{-3/2}\), improved to \(p^{-1}+2p^{-3/2}\) on odd short slots. We identify the high block through the primitive characters of an orthogonal root unipotent and construct an exact adelic two-frequency theta coefficient for \(N=2p\). Summing the primitive frequencies recovers an arbitrary weighted diagonal on the odd slots. The projected Weyl version recovers the corresponding compressed pairing, with explicit self-dual measures and Schwartz norms. Any uniform arbitrary-input recovery of the diagonal through this short compression costs a factor of order at least \(p\). The exact inverse on the ambient high block attains that order in the enlarged transport problem. For the unchanged von Mangoldt weights, the full Goldbach counting error is the difference of the two periods, plus the explicit exceptional pairs and minus the singular-series main term, together with a Weyl pairing of size \(O(\log p)\). A power saving for that centered period difference remains open.

## 1. Introduction and main results

Fix an odd prime \(p\), write \(m=p^2\), \(A=\mathbb Z/m\mathbb Z\), and \(\phi=|A^\times|=p(p-1)\). Put \(e_d(t)=\exp(2\pi i t/d)\). All complex inner products are conjugate-linear in the first argument. All finite Hilbert spaces use counting measure unless a normalization is explicitly specified.

Use \(V_A=A^2\oplus A^2\), with \(z=(x,y)\), norm \(Q(z)=x_1y_1+x_2y_2\), and polar form \(B(z,z')=x\cdot y'+x'\cdot y\). The two hyperbolic planes \(V_1,V_2\) are given by the pairs \((x_i,y_i)\). The norm \(u v+d a b\) with \(p\nmid d\) gives the same model after the invertible coordinate change \(x=(u,a)\), \(y=(v,db)\).

The split seesaw comes from the diagonal copy of \(\mathrm{SL}_2\) and \(\mathrm O(V_1\perp V_2)\), and from \(\mathrm{SL}_2^2\) and \(\mathrm O(V_1)\times\mathrm O(V_2)\), in the symplectic space of dimension eight obtained by tensoring the split four-space with a symplectic two-space. The Fourier calculation is in the Schrödinger cell of functions supported on \(\mathbb Z_p^4\) and constant modulo \(p^2\mathbb Z_p^4\). With an additive character of conductor \(p^2\mathbb Z_p\), this cell has the \(m^{-2}\)-normalized finite Weyl kernel below. Section 4 specifies the adelic normalization.

Let \(N=p\nu\in A\), with \(\nu\in\mathbb F_p^\times\). Define
\[
\begin{gathered}
(\mathcal F f)(z)=p^{-4}\sum_{z'\in V_A}e_m(-B(z,z')) f(z'),\\
c_M=\phi^{-1}\mathbf 1_{\{x_1y_1=M,\ x_2y_2=N-M\}},
\qquad M\in A^\times,\\
C:\ell^2(A^\times)\longrightarrow \ell^2(V_A),\quad C\delta_M=c_M,
\qquad T=C^*\mathcal F C .
\end{gathered} \tag{1}
\]
Each of the two factors in a unit slot has \(\phi\) decompositions, so \(C\) is an isometry. The ambient shell projection is multiplication by \(\mathbf1_{Q=N}\). In the Weil model it is also the \(N\)-character projection for the diagonal upper unipotent by finite additive orthogonality.

Write each unit as \(a+pu\), with \(1\le a\le p-1\) and \(u\in\mathbb F_p\). The digit Fourier transform is
\[
(Uf)(a,\alpha)=p^{-1/2}\sum_{u\in\mathbb F_p}e_p(-\alpha u)\, f(a+pu).
\]
Let \(\Pi_0\) project to the zero digit frequency and \(\Pi_{\rm hi}=1-\Pi_0\). For \(I\subset A^\times\), \(P_I\) is the coordinate projection and \(L(I)=\max_{a\ne0}|\{M\in I:M\equiv a\bmod p\}|\). For \(N=2p\), use the integer representatives
\[
I_{\rm short}=\{1\le M<2p:p\nmid M\},\qquad
I_{\rm odd}=\{M\in I_{\rm short}:M\text{ is odd}\}.
\]
Their maximal lift counts are \(2\) and \(1\), respectively. Identify \(\mathcal H_o=\ell^2(I_{\rm odd})\) with its zero extension in \(\ell^2(A^\times)\). Write \(T_o=P_{I_{\rm odd}}T P_{I_{\rm odd}}\) as an operator on \(\mathcal H_o\).

**Theorem 1 (Exact block decomposition and short-support compression).** For every odd \(p\) and every \(\nu\ne0\), \(T=T_{\rm hi}\oplus T_0\) for the decomposition into nonzero and zero digit frequencies. On the \((p-1)^2\)-dimensional high space, \(T_{\rm hi}\) is \(p^{-1}\) times the explicit unitary monomial matrix in (4). The zero block is, on each of the two square classes, isometric to a multiplicative convolution restricted to even functions. Its exact norm is \(\beta_{p,\nu}\) in (5), and \(\beta_{p,\nu}\le2p^{-1/2}\). For all \(I_1,I_2\subset A^\times\),
\[
\|P_{I_2}T P_{I_1}\|\le p^{-1}
         +2\sqrt{L(I_1)L(I_2)}\,p^{-3/2}.
\]
In particular the bounds for a double-sided compression to \(I_{\rm short}\) and \(I_{\rm odd}\) are \(p^{-1}+4p^{-3/2}\) and \(p^{-1}+2p^{-3/2}\). The trivial scalar character-sum bound alone gives \(3/p\) for the full short support.

**Theorem 2 (Digit mass and primitive root characters).** Equation (6) gives the exact high-frequency mass of every nonzero slot vector. On \(I_{\rm short}\) this mass is at least \(1-2/p\), and on \(I_{\rm odd}\) it is exactly \(1-1/p\). For the orthogonal root unipotent \(h(r)(x,y)=(x,y+rJx)\), with \(J(x_1,x_2)=(x_2,-x_1)\), let \(U_b\) be the character projector in (7). If \(b\) is a unit then \(C^*U_bC=\phi^{-1}\Pi_{\rm hi}\). If \(v_p(b)=1\) then \(U_bC\Pi_{\rm hi}=0\). The direct sum of all primitive projections is an isometry on the high space and transports the high Fourier pairing exactly as in (9).

**Theorem 3 (Adelic extraction and projected Weyl comparison).** For \(N=2p\), let \(\mathscr B_{N,b}\) be the double Fourier coefficient in (10). For any \(a,v\in\mathcal H_o\), the explicit Schwartz data of Section 4 give
\[
p^2\sum_{b\bmod p^2}^{*}\mathscr B_{2p,b}(\Phi_{b;a,v})=\langle v,a\rangle,
\qquad
p^2\sum_{b\bmod p^2}^{*}\mathscr B_{2p,b}(\Phi^{\rm Weyl}_{b;a,v})
=\langle v,T_o a\rangle.
\]
The star denotes unit residues. The untransformed input norm is \(C_0p^{-3}\|a\|\|v\|\) and equals the pre-Weyl input norm. The post-Weyl, post-projection norm is \(C_0p^{-3}\|T_o a\|\|v\|\), with \(C_0\) specified in Section 4. The difference of the two normalized coefficients is exactly \(\langle v,(I-T_o)a\rangle\). All identities are exact Schwartz integrals.

**Theorem 4 (Sharp order of the inversion cost).** Let \(D:\mathcal H_o\to\mathcal H_o\) have rank less than \(|I_{\rm odd}|\). If a comparison valid on all of \(\mathcal H_o\) has the form
\[
I-D=B_p L^*T_o R+\mathcal R,\qquad \|\mathcal R\|\le\epsilon<1,
\]
then \(|B_p|\|L\|\|R\|\ge(1-\epsilon)/(p^{-1}+2p^{-3/2})\). Here \(L,R\) are bounded maps on \(\mathcal H_o\). For fixed \(\epsilon<1\) the lower bound is of order \(p\). On the ambient high space set \(S=pT_{\rm hi}\). Then \(S\) is unitary there and (16) recovers the unrestricted weighted diagonal on \(\mathcal H_o\) with multiplier \(p/(1-1/p)\) and isometric high-block transport. This sharpness statement is for the ambient high block. A bound for the inverse of every doubly short \(T_o\) is a separate problem.

The arithmetic application, reviewed in Section 5, is limited by the difference in Theorem 3. The finite and adelic identities below are unconditional. The Katz input is used solely for the constant in the zero block. The small-prime calculations in Section 5 are independent checks of the formulas.

## 2. Proof of Theorem 1

### 2.1. Fourier normalization and the compressed kernel

The matrix of \(B\) is the coordinate interchange \((x,y)\mapsto(y,x)\) and is invertible over \(A\). Additive orthogonality on \(V_A\), which has \(p^8\) elements, gives unitarity of \(\mathcal F\) with normalization \(p^{-4}\).

Let
\[
K(a,b;m)=\sum_{t\in A^\times}e_m(at+bt^{-1}).
\]
On one hyperbolic plane the points with norms \(M,M'\) have coordinates \((u,M/u)\) and \((u',M'/u')\). Put \(t=u/u'\). The polar form on the two points is \(M't+Mt^{-1}\). Each \(t\) occurs \(\phi\) times in the double sum, and \(s=M't\) identifies the remaining sum with \(K(-1,-MM';m)\). On the other plane replace \(M,M'\) by \(N-M,N-M'\). The two multiplicities \(\phi\) cancel the two normalization factors \(\phi^{-1}\) from \(c_M,c_{M'}\). Thus
\[
T(M,M')=p^{-4}K(-1,-MM';m)
               K(-1,-(N-M)(N-M');m). \tag{2}
\]

### 2.2. Stationary phase modulo \(p^2\)

For \(D\in A^\times\), write \(t=t_0+pu\) with \(t_0\) a fixed unit lift from \(\mathbb F_p^\times\) and \(u\in\mathbb F_p\). Modulo \(p^2\), \(t^{-1}=t_0^{-1}-pu\,t_0^{-2}\). The \(u\)-dependent part of \(-t-D/t\) is \(pu(-1+D/t_0^2)\). Its complete sum is \(p\) if \(t_0^2\equiv D\bmod p\), and zero otherwise. For each critical residue, the root equation has exactly one lift \(x^2=D\bmod p^2\), because its derivative \(2t_0\) is a unit. The phase is constant over the critical residue's lifts and equals \(-2x\) when evaluated at that root. Therefore
\[
K(-1,-D;p^2)=p\sum_{\substack{x\in A^\times\\x^2=D}}e_m(-2x). \tag{3}
\]
This proves the formula also for nonsquare \(D\bmod p\), where the sum is empty.

For \(D=MM'\) define \(y=x-N(M+M')/(2x)\) for each root \(x^2=D\). Because \(N^2=0\) in \(A\),
\[
y^2=x^2-N(M+M')=(N-M)(N-M'),\qquad y\equiv x\bmod p .
\]
The two roots in the second factor in (2) are \(y\) and \(-y\). Each \(x\) contributes \(p^{-2}e_m(-2(x+y))\) and \(p^{-2}e_m(-2(x-y))\). We call these the same-sign and opposite-sign terms.

### 2.3. The exact high-frequency matrix

Take \(M=a+pu\), \(M'=c+pv\), with the standard low representatives. For \(x_0^2=ac\bmod p\), let \(x_*\) be the root of \(ac\bmod p^2\) reducing to \(x_0\). The root for \(MM'\) with that residue is
\[
x=x_*+p(cu+av)/(2x_0).
\]
The same-sign phase is
\[
e_m(-2(x+y))=
e_m(-4x_*)e_p\!\left(\frac{\nu(a+c)}{x_0}\right)
 e_p\!\left(-\frac{2c}{x_0}u-\frac{2a}{x_0}v\right).
\]
When conjugating by \(U\), the Fourier sums over \(u,v\) are supported on output frequency \(\alpha=-2c/x_0\) and input frequency \(\gamma=2a/x_0\). Both are nonzero. The identities \(x_0^2=ac\) and \(p\ne2\) give \(x_0=-a\alpha/2\), \(c=a\alpha^2/4\), and \(\gamma=-4/\alpha\) in \(\mathbb F_p\). Each prescribed output \((a,\alpha)\) has exactly one input, and conversely \(a=c\gamma^2/4\), \(\alpha=-4/\gamma\). The two Fourier sums contribute \(p^2\), their unitary transforms contribute \(p^{-1}\), and (2) after stationary phase contributes \(p^{-2}\). The sole nonzero entry in that row is
\[
(UT_{\rm hi}U^*)_{(a,\alpha),(a\alpha^2/4,-4/\alpha)}
=p^{-1}e_m(-4x_*)\,e_p\!\left(\frac{\nu(a+c)}{x_0}\right).
\tag{4}
\]
The formula leaves the zero frequency space in the kernel. All phases are specified relative to the displayed choice of low representatives.

### 2.4. The exact zero-frequency norm and the compression bounds

For the opposite-sign term, \(e_m(-2(x-y))=e_p(-\nu(a+c)/x_0)\) is independent of the high digits. Consequently the term acts only on the zero frequency space. Its zero-frequency matrix has entry
\[
\frac1p\sum_{x_0^2=ac}e_p\!\left(-\frac{\nu(a+c)}{x_0}\right).
\]
It vanishes between distinct square classes. Fix a representative \(a_0\) for one square class and write \(a=a_0s^2\), \(c=a_0t^2\). The two summands are the kernel \(k(s/t)\) and \(k(-s/t)\), with \(k(r)=e_p(-\nu(r+r^{-1}))\). The map \(f(a)\mapsto 2^{-1/2}f(a_0s^2)\) is an isometry onto even functions on \(\mathbb F_p^\times\). Under it the matrix becomes the restriction of \(F(s)\mapsto p^{-1}\sum_{t\ne0}k(s/t)F(t)\). The two terms in a quotient matrix element arise from the two lifts \(t,-t\). They introduce no extra factor in the convolution norm.

Multiplicative characters diagonalize the convolution. On the even subspace the characters satisfy \(\chi(-1)=1\). The choice of character or its inverse permutes this index set, so the exact block norm is
\[
\beta_{p,\nu}=\frac1p\max_{\chi(-1)=1}
   \left|\sum_{r\ne0}\chi(r)e_p(-\nu(r+r^{-1}))\right|
   \le 2p^{-1/2}. \tag{5}
\]
For the inequality, use the case \(n=2,\ b_1=b_2=1,\ (\chi_1,\chi_2)=(\chi,1)\) of Katz's Theorem 4.1.1, with additive character \(e_p\). Under \(x=-\nu r\), \(y=-\nu/r\), the product is \(xy=\nu^2\in\mathbb F_p^\times\) and the phase is \(e_p(x+y)\). The multiplicative change is a constant of absolute value one. Katz supplies a rank-two pure weight-one trace at \(\nu^2\), up to a sign, hence a bound \(2\sqrt p\). This includes the trivial multiplicative character and every odd \(p\). [Katz, Theorem 4.1.1](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf#page=29)

In the original digit fibers, \((\Pi_0 f)(a+pu)=p^{-1}\sum_v f(a+pv)\). By Cauchy--Schwarz on the supported lifts,
\[
\|\Pi_0P_I\|=\|P_I\Pi_0\|\le\sqrt{L(I)/p}.
\]
Use \(\|T_{\rm hi}\|=p^{-1}\) and \(T_0=\Pi_0T_0\Pi_0\) to obtain
\[
\|P_{I_2}T P_{I_1}\|\le p^{-1}+
     \frac{\sqrt{L(I_1)L(I_2)}}p\,\beta_{p,\nu}.
\]
Equation (5) proves the asserted bound. Replacing it by \(\beta_{p,\nu}\le(p-1)/p\) gives \(p^{-1}+2(p-1)/p^2\le3/p\) when both lift counts are at most two. This completes the proof of Theorem 1.

## 3. Proof of Theorem 2

### 3.1. Mass in the nonzero digit frequencies

Since \(\Pi_0\) replaces each fiber by its mean and \(\Pi_{\rm hi}\) is the complementary orthogonal projection, for \(f\ne0\)
\[
\frac{\|\Pi_{\rm hi}f\|^2}{\|f\|^2}
=1-\frac{\displaystyle\sum_{a=1}^{p-1}
  \left|\sum_{u\in\mathbb F_p}f(a+pu)\right|^2}
  {p\displaystyle\sum_{M\in A^\times}|f(M)|^2}. \tag{6}
\]
If \(f\) is supported on \(I\), the subtracted quantity is at most \(L(I)/p\). On \(I_{\rm odd}\) each nonzero residue has a single representative, because the two representatives in \(I_{\rm short}\) differ by the odd number \(p\). In this case the subtracted quantity is exactly \(1/p\), for arbitrary complex weights. In particular the result applies to arithmetic weights, smooth or Mellin weights, and diagonal phase modulations on that support. On unrestricted supports, a nonzero vector constant on each digit fiber has zero high mass.

For the full short-support weight \(f_M=\Lambda(M)\Lambda(2p-M)\), a nonzero even entry forces the pair \(\{2,2p-2\}\) and hence \(p=1+2^j\) with \(j\ge1\), and (6) differs from \(1-1/p\) exactly when an even entry shares its fiber with a nonzero odd entry from the complementary pair \((p-2,p+2)\). The only such prime with \(f\ne0\) is \(p=5\), where the odd pair is \((3,7)\), because \(p-2=1\) at \(p=3\) and for \(p>5\) primality forces \(j\) to be a power of two (each odd divisor \(d>1\) of \(j\) gives the proper factor \(2^{j/d}+1\)), hence \(4\mid j\) and \(15\mid p-2=2^j-1\), excluding a prime power.

### 3.2. A single orthogonal root character

Let \(Jx=(x_2,-x_1)\), set \(h(r)(x,y)=(x,y+rJx)\), and act by pullback \((\rho(h(r))f)(z)=f(h(-r)z)\). The group law is addition of \(r\), and \(h(r)\) preserves \(Q\) and \(B\) since \(J\) is skew-symmetric. Define the Ramanujan sum \(\mathrm{Ram}_m(t)=\sum_{d\in A^\times}e_m(dt)\). The orthogonal character projector is
\[
U_b=p^{-2}\sum_{r\in A}e_m(-br)\rho(h(r)),\qquad
(C^*U_b C)(M',M)=\frac{\mathrm{Ram}_m(b(M'-M))}{p^2\phi}. \tag{7}
\]
To verify the matrix identity, fix a target point in the \(M'\) slot with given \(x_1,x_2\). Both \(x_i\) are units, and there is exactly one \(y\) with this \(x\) in the target slot. For the source to belong to the \(M\)-slot after the pullback, one needs \(M'-rx_1x_2=M\). This determines \(r=(M'-M)/(x_1x_2)\). Each unit product \(x_1x_2\) occurs \(\phi\) times as the \(x_i\) vary. Inserting the two factors \(\phi^{-1}\) and the average \(p^{-2}\) gives (7), since a minus sign in the Ramanujan argument makes no difference.

The difference of the complete sum modulo \(p^2\) and the sum over multiples of \(p\) gives
\[
\mathrm{Ram}_{p^2}(t)=p^2\mathbf 1_{t=0\bmod p^2}-p\mathbf 1_{t=0\bmod p}.
\]
If \(p\nmid b\), (7) is the matrix of \(\phi^{-1}\Pi_{\rm hi}\), as can be seen on each fiber from its diagonal and off-diagonal entries. Since \(U_b\) is self-adjoint and idempotent by additive character orthogonality,
\[
C^*U_b C=\phi^{-1}\Pi_{\rm hi},\qquad
\|U_b C f\|^2=\phi^{-1}\|\Pi_{\rm hi}f\|^2
\quad (b\in A^\times). \tag{8}
\]
For \(v_p(b)=1\), (7) is constant in both high digits, and kills the high space. In the orthonormal basis of zero modes indexed by the low digits, the diagonal is \(1/p\) and the off-diagonal is \(-1/[p(p-1)]\). Its eigenvalues on the global constant and the complementary mean-zero space are \(1/\phi\) and \(1/(p-1)\), respectively. On \(I_{\rm odd}\) the fraction of the total squared norm retained by one primitive projector is \((1-1/p)/\phi=p^{-2}\).

### 3.3. The complete primitive family

Let \(U_*=\sum_{b\in A^\times}U_b\), an orthogonal projection. Summing (8) gives \(C^*U_*C=\Pi_{\rm hi}\). For \(f\) in the high space, equality of norms for \(U_*Cf\) and \(Cf\) implies \(U_*Cf=Cf\). For \(f\) in the zero space the projected norm is zero. Thus \(U_*C=C\Pi_{\rm hi}\). Since \(h(r)\) preserves \(B\), every \(U_b\) commutes with \(\mathcal F\). It follows that
\[
\begin{aligned}
\sum_{b\in A^\times}\|U_b Cf\|^2&=\|\Pi_{\rm hi}f\|^2,\\
\sum_{b\in A^\times}\langle U_b Cg,\mathcal F U_b Cf\rangle
 &=\langle Cg,\mathcal F U_*Cf\rangle
   =\langle g,T_{\rm hi}f\rangle .
\end{aligned} \tag{9}
\]
In the second line, \(T_{\rm hi}\) denotes the high block extended by zero. Each summand in the pairing has the same value. Indeed \(d_D(x,y)=(Dx,D^{-{\rm t}}y)\) for diagonal \(D\in\mathrm{GL}_2(A)\) fixes every \(c_M\), commutes with \(\mathcal F\) under pullback, and conjugates \(h(r)\) to \(h(r/\det D)\). Its action on the primitive characters is transitive. This also gives the fixed-\(b\) normalized comparison \(f\mapsto\sqrt\phi\,U_bCf\), an isometry on the high space with exact compressed matrix \(T_{\rm hi}\).

## 4. Proof of Theorem 3

### 4.1. Character, Haar measures, and the theta coefficient

Let \(V=\mathbb Q^4\) have the same \(Q,B\), and hence be split. Let \(\mathbb A\) denote the adeles of \(\mathbb Q\). Use the standard global character \(\psi\) with real component \(t\mapsto e^{-2\pi i t}\) and finite components \(t\mapsto e^{2\pi i\{t\}_\ell}\), where \(\{t\}_\ell\) is the rational \(\ell\)-adic fractional part modulo integers. Set \(\Psi(t)=\psi(p^{-2}t)\). For the scalar self-dual measures relative to \(\Psi\), the factors are \(p^{-1}dt_{\rm Leb}\) at infinity, \(p\,dt_{\rm std}\) at \(p\), and \(dt_{\rm std}\) at the other finite places, with \(\mathbb Z_\ell\) of standard measure \(1\). The scalings cancel globally. A fundamental domain built from a unit real interval and \(\prod_\ell\mathbb Z_\ell\) has measure \(1\) on \(\mathbb Q\backslash\mathbb A\). The measures on \(V\) are the products of four scalar measures, because the matrix of \(B\) is a coordinate permutation with determinant of absolute value one everywhere.

Let \(N=2p\), and take an integer representative \(b\) of each primitive residue. Define
\[
\mathscr B_{N,b}(\Phi)=
\int_{(\mathbb Q\backslash\mathbb A)^2}
 \sum_{(x,y)\in V(\mathbb Q)}
  \Phi(x,y-rJx)\,\Psi\bigl(u(Q(x,y)-N)-br\bigr)\,du\,dr.
\tag{10}
\]
The transformation law for the upper \(\mathrm{SL}_2\) unipotent is multiplication by \(\Psi(uQ)\), and the orthogonal root group acts by the indicated pullback. These actions commute. Thus (10) is the stated double Fourier coefficient of the split theta kernel, with its action given directly by the formula. The quotient actions are well defined by rational invariance. Rational translations of \(u\) leave the characters unchanged, and a rational translation of \(r\) reindexes the rational \(y\)-sum without changing \(Q\). The local Weil interpretation uses the standard Schrödinger model. [Kudla, Notes on the Local Theta Correspondence](https://www.math.toronto.edu/~skudla/castle.pdf)

For the tensors used below, one may interchange the rational sum and integrals. On compact representatives for \(u,r\), the character factors have modulus one. Finite supports constrain the rational points to a fixed rational lattice. At infinity a bounded family of linear shears preserves uniform Schwartz decay in \((x,y)\), so the rational lattice sum is uniformly absolutely convergent. The same argument applies to the Schwartz real input before the Weyl step. Additive orthogonality in \(u\) gives \(Q(x,y)=N\), which forces \(x\ne0\). For each rational \(x\ne0\) choose a rational \(y_0(x)\) with \(x\cdot y_0(x)=N\). All rational solutions are \(y_0(x)+sJx\) with \(s\in\mathbb Q\). Substitute \(t=s-r\). Since \(\Psi(-bs)=1\) for rational \(s\), the sum in \(s\) unfolds the quotient in \(r\) and leaves the phase \(\Psi(bt)\). Hence
\[
\mathscr B_{N,b}(\Phi)=
\sum_{x\in\mathbb Q^2\setminus\{0\}}
   \int_{\mathbb A}\Phi(x,y_0(x)+tJx)\Psi(bt)\,dt. \tag{11}
\]
For the data in the next subsection the support and absolute convergence of every local orbital integral are explicit. Changing \(y_0(x)\) by a rational multiple of \(Jx\) does not change (11).

### 4.2. The Schwartz data and exact extraction

Take \(a,v\in\mathcal H_o\), extended by zero to the other slots. Put \(x_M=(M,N-M)\) for \(M\in I_{\rm odd}\) and \(y_*=(1,1)\). At \(p\), let
\[
(i_p f)(z)=p^2 f(z\bmod p^2)\,\mathbf1_{\mathbb Z_p^4}(z)
\]
be the isometric lift from the finite model. Indeed each coset of \(p^2\mathbb Z_p^4\) has volume \(p^4p^{-8}=p^{-4}\). Use \(\Phi_p=i_p(Ca)\). At each other finite place use \(\mathbf1_{\mathbb Z_\ell^4}\), of norm one. Its Fourier transform is itself.

Choose real smooth compactly supported functions \(\rho\) on \(\mathbb R^2\), and \(\beta,\gamma\) on \(\mathbb R\), with \(\rho(0)=\beta(0)=1\), \(\int_{\mathbb R}\gamma(t)\,dt=1\), and \(\rho\) supported in \((-1/4,1/4)^2\). For \(x\ne0\), put
\[
\xi=x\cdot(y-y_*),\qquad \tau=\frac{Jx\cdot(y-y_*)}{|x|^2},\qquad
h_{b,v}(x,y)=\sum_{M\in I_{\rm odd}}\overline{v_M}\,
 \rho(x-x_M)\,\beta(\xi)\,\gamma(p^2\tau)\,e_m(b\tau).
\]
Define it to be zero near \(x=0\), where all summands vanish. This is a compactly supported smooth function. Set \(\Phi_{b;a,v}=h_{b,v}\otimes i_p(Ca)\otimes_{\ell\ne p,\infty}\mathbf1_{\mathbb Z_\ell^4}\).

In (11), the finite places force \(x\) to be integral, and the real bumps then force \(x=x_M\). Since \(x_M\cdot y_*=N\), take \(y_0(x_M)=y_*\). Its two coordinates are coprime: any common divisor divides \(2p\), while both coordinates are odd and neither is divisible by \(p\). For \(\ell\ne p,\infty\), the condition \(y_*+tJx_M\in\mathbb Z_\ell^2\) is therefore exactly \(t\in\mathbb Z_\ell\). The phase \(\Psi_\ell(bt)\) is trivial on this set and its measure is \(1\). At infinity \(\xi=0,\ \tau=t\), and \(e_m(bt)\Psi_\infty(bt)=1\). The integral of the remaining \(\gamma(p^2 t)\) against \(p^{-1}dt_{\rm Leb}\) is \(p^{-3}\). Thus the real factor is \(p^{-3}\overline{v_M}\).

At \(p\) both entries of \(x_M\) are units. Write \(u_M=M(N-M)\), also a unit. The first slot of \(y_*+tJx_M\) is \(M+tu_M\bmod p^2\). Its admissible \(t\) are integral, and each scalar residue class modulo \(p^2\) has measure \(p\cdot p^{-2}=p^{-1}\). As \(t\) ranges over residues, \(L=M+tu_M\) ranges over all residues. The \(p\)-integral is exactly
\[
\frac p\phi\sum_{L\in I_{\rm odd}} a_L\,
        e_m\!\left(\frac{b(L-M)}{u_M}\right).
\]
In particular every local orbital integral converges absolutely. In the primitive sum over \(b\), its phase has sum \(\mathrm{Ram}_{p^2}((L-M)/u_M)\). Distinct \(L,M\in I_{\rm odd}\) have distinct residues modulo \(p\). The sum is then zero for \(L\ne M\), and \(\phi\) for \(L=M\). Multiplying the real and finite measures gives
\[
p^2\sum_{b\bmod p^2}^{*}\mathscr B_{N,b}(\Phi_{b;a,v})=\langle v,a\rangle .
\tag{12}
\]
Although a global character in (10) uses an integer lift of \(b\), the archimedean phase matches that lift and the evaluated formula depends only on its residue.

### 4.3. The projected Weyl comparison and exact norms

Let \(\mathcal F_{\mathbb A}\) be the global \(B\)-Fourier transform with kernel \(\Psi(-B)\) and the stated self-dual measures. We use this convention for the split Weyl action. The four-dimensional split form is a sum of hyperbolic planes, for which the Weyl scalar can be taken to be one in this model. The following identities can equivalently be read as identities for the directly specified Fourier transform.

At \(p\), the annihilator of \(p^2\mathbb Z_p^4\) for \(\Psi_p(B)\) is \(\mathbb Z_p^4\). The Fourier transform of a cell function is supported there and is constant modulo \(p^2\). Integration over a coset gives the finite normalization \(p^{-4}\), so \(\mathcal F_p i_p=i_p\mathcal F\).

Let \(K'_p=\mathrm O(V_1)(\mathbb Z_p)\times\mathrm O(V_2)(\mathbb Z_p)\) in the split integral model. Its unit diagonal subgroup acts by \((x_i,y_i)\mapsto(\lambda_i x_i,\lambda_i^{-1}y_i)\) with \(\lambda_i\in\mathbb Z_p^\times\). On each unit slot, the target \(x_i\) coordinates determine unit ratios \(\lambda_i\bmod p^2\), which lift to \(\mathbb Z_p^\times\) and also match the \(y_i\) coordinates since the two products \(x_i y_i\) are fixed. Thus each selected slot is one \(K'_p\)-orbit. The input \(Ca\) is \(K'_p\)-invariant, and \(\mathcal F\) commutes with this action because the \(K'_p\) action preserves \(B\). On the finite cell, the orthogonal projection onto the \(K'_p\)-invariant functions supported on the selected unit slots is \(CP_{I_{\rm odd}}C^*\), since the normalized orbit indicators in (1) form its orthonormal basis. This invariance argument is confined to the \(p\)-adic cell.

First define \(\Phi^{\rm pre}_{b;a,v}\) from \(\Phi_{b;a,v}\) by replacing its real factor \(h_{b,v}\) by \(\mathcal F_\infty^{-1}h_{b,v}\) and retaining its finite factors. With \(\widetilde P_p=i_p(CP_{I_{\rm odd}}C^*)i_p^{-1}\) on the \(p\)-adic cell, define the second step by
\[
\Phi^{\rm Weyl}_{b;a,v}=(\widetilde P_p\otimes I_{\ell\ne p})\,
                  \mathcal F_{\mathbb A}\Phi^{\rm pre}_{b;a,v}.
\]
The real inverse Fourier pre-processing makes the transformed real factor exactly \(h_{b,v}\). The explicit \(p\)-adic output projection makes the transformed \(p\)-factor \(i_p(C T_o a)\). Every other factor is Fourier invariant. Equation (12) with these two factors in place gives
\[
p^2\sum_{b\bmod p^2}^{*}\mathscr B_{N,b}(\Phi^{\rm Weyl}_{b;a,v})
=\langle v,T_o a\rangle .
\tag{13}
\]

For the norm calculation, \(y\mapsto(\xi,\tau)\) has matrix with rows \((x_1,x_2)\) and \((x_2,-x_1)/|x|^2\). Its determinant is \(-1\). The translates of \(\rho\) are disjoint in \(x\), and the complex exponential has modulus one. Therefore, writing \(C_0=\|\rho\|_{2,\rm Leb}\|\beta\|_{2,\rm Leb}\|\gamma\|_{2,\rm Leb}\),
\[
\|h_{b,v}\|_{2,\infty}^2
 =p^{-4}p^{-2}C_0^2\|v\|^2,
\]
where \(p^{-4}\) is the self-dual real four-dimensional density and \(p^{-2}\) comes from the \(\tau\) integral. The \(p\)-adic lift is isometric. Consequently the untransformed and pre-Weyl inputs both have norm \(C_0p^{-3}\|a\|\|v\|\). The post-Weyl, post-projection tensor has norm \(C_0p^{-3}\|T_o a\|\|v\|\). If the recovery factor \(p^2\) is absorbed into the real function, the Hilbert direct sum over the \(\phi\) primitive characters has norm \(C_0\sqrt{1-1/p}\|a\|\|v\|\) before the output projection, and the same expression with \(\|T_o a\|\) after it.

Subtracting (13) from (12) gives the exact normalized difference
\[
\langle v,(I-T_o)a\rangle . \tag{14}
\]
Rational Weyl invariance of the full theta sum follows by Poisson summation. In a coefficient along the upper unipotent, conjugation by the Weyl element replaces that group by the opposite unipotent, with a parameter sign in the standard matrix convention. In (12) and (13) both coefficients are upper-unipotent, and (13) also includes the output projection. No cutoff error occurs in either evaluation.

## 5. Proof of Theorem 4, arithmetic scope, and numerical checks

### 5.1. A norm floor for arbitrary-input recovery

Let \(D,L,R,\mathcal R\) be as in Theorem 4. For a unit vector \(x\in\ker D\), the left-hand side of the comparison has norm one. The triangle inequality and submultiplicativity give
\[
1\le |B_p|\,\|L\|\,\|T_o\|\,\|R\|+\epsilon .
\]
Using Theorem 1 on the odd support, we find
\[
|B_p|\|L\|\|R\|\ \ge\ \frac{1-\epsilon}{\|T_o\|}
\ \ge\ \frac{1-\epsilon}{p^{-1}+2p^{-3/2}}. \tag{15}
\]
The first inequality involving division applies when \(\|T_o\|>0\). If \(\|T_o\|=0\), the assumed comparison is already impossible for \(\epsilon<1\). The order-\(p\) claim has a uniform constant when \(1-\epsilon\) has a positive uniform lower bound. A fixed scalar main term in an identity valid for arbitrary input weights can instead be removed by taking differences, which restores the diagonal operator.

The sharpness calculation is on the ambient high block. Let \(S=pT_{\rm hi}\) there, extended by zero on the zero space. From (4), \(S\) is unitary on the high space. Because \(I_{\rm odd}\) has one supported lift per low residue,
\[
P_{I_{\rm odd}}\Pi_0P_{I_{\rm odd}}=p^{-1}P_{I_{\rm odd}},
\qquad
\langle\Pi_{\rm hi}v,\Pi_{\rm hi}a\rangle
                =(1-1/p)\langle v,a\rangle
\quad(a,v\in\mathcal H_o).
\]
Consequently
\[
\langle v,a\rangle
 =\frac{p}{1-1/p}
    \langle S\Pi_{\rm hi}v,\ T_{\rm hi}\Pi_{\rm hi}a\rangle. \tag{16}
\]
The inverse of \(T_{\rm hi}\) on its support is exactly \(pS^*\), of norm \(p\). This attains the exponent in the enlarged, norm-preserving high-block transport. The vector \(S\Pi_{\rm hi}v\) may extend beyond the original short support. Equations (15) and (16) leave the invertibility and inverse norm of the doubly short \(T_o\) open.

### 5.2. A genuinely norm-preserving global comparison

There is no intrinsic archimedean norm loss for the mixed Hilbert-space pairing. At infinity take \(G_\infty(z)=2\exp(-\pi|z|^2/p^2)\), which has norm one for \(p^{-4}dz\). The real Fourier transform with kernel \(\Psi_\infty(-B)\) has this same Gaussian as a fixed vector. At other finite places use the unit lattice indicators as above. At \(p\) use the isometric lift \(i_p\) and the primitive character family \(f\mapsto (U_b Cf)_{b\in A^\times}\). The adelic \(L^2\) norms of this family of tensors are exactly \(\|\Pi_{\rm hi}f\|\) by (9) and the unit norm of the remaining factors. Its two-sided Weyl pairing is \(\langle g,T_{\rm hi}f\rangle\), again by (9). Thus the mixed pairing has multiplier \(1\), local contraction exactly \(p^{-1}\) on the high space, and no truncation error. Recovering the arithmetic detector in (12) is the extra operation quantified by (15) and (16).

These norms are Schwartz-space \(L^2\) norms with self-dual measures. The fixed-norm theta coefficient involves lattice sampling or orbital integration. An estimate for that coefficient requiring archimedean derivatives would need its own Sobolev bounds.

### 5.3. Arithmetic application and the right-line budget

For the direct von Mangoldt count use \(a_M=\Lambda(M)\), \(\overline{v_M}=\Lambda(2p-M)\) on \(I_{\rm odd}\). Set
\[
G(2p)=\sum_{\substack{m,n\ge1\\m+n=2p}}\Lambda(m)\Lambda(n),
\qquad
E_p=(\log p)^2+2(\log 2)^2\,\mathbf1_{\{p-1=2^j\text{ for some }j\ge1\}}.
\]
A term with a positive multiple of \(p\) forces the pair \((p,p)\). In a nonzero even pair both arguments are powers of \(2\), and \(v_2(2p)=1\) forces one argument to be \(2\) and the other to be \(2p-2>2\). These cases give exactly \(E_p\), so \(G(2p)=\langle v,a\rangle+E_p\).

Let \(\mathfrak S(2p)\) be the Goldbach singular series, given by \(2\frac{p-1}{p-2}\prod_{\ell>2}(1-(\ell-1)^{-2})\) with the product over primes. Define the centered period difference and the complete counting error by the exact identities
\[
\begin{aligned}
\Delta_p&=\langle v,(I-T_o)a\rangle+E_p-2p\mathfrak S(2p),\\
G(2p)-2p\mathfrak S(2p)&=\Delta_p+\langle v,T_o a\rangle .
\end{aligned}
\]
The centering is the explicit scalar correction \(E_p-2p\mathfrak S(2p)\) to the period difference. The input von Mangoldt weights remain as defined above. By the prime number theorem, \(\sum_{n\le2p}\Lambda(n)^2=O(p\log p)\), so Theorem 1 gives
\[
|\langle v,T_o a\rangle|
 \le (p^{-1}+2p^{-3/2})\|v\|_2\|a\|_2=O(\log p).
\]
Thus any power-saving asymptotic for the complete count reduces in this identity to a power-saving bound for \(\Delta_p\).

For the norm budget, take a fixed \(c\in(0,1)\), restrict both vectors to \(cp\le M\le(2-c)p\), and use the separated weights
\[
a_M=\Lambda(M)M^{-s},\qquad
\overline{v_M}=\Lambda(2p-M)(2p-M)^{-t},
\qquad
\Re s=\Re t=\tfrac12+\eta.
\]
On any fixed nonempty subinterval of this bulk range, the prime number theorem gives \(\sum \Lambda(n)^2\asymp p\log p\). Prime powers of exponent at least two and the omitted even and \(p\)-divisible arguments do not change the order. Therefore \(\|a\|^2\asymp p^{-2\eta}\log p\) and \(\|v\|^2\asymp p^{-2\eta}\log p\), uniformly in the imaginary parts. For isometric transport in an arbitrary-input comparison as in (15), the required budget obeys
\[
|B_p|\,\|a\|\|v\|\ \gtrsim_{\epsilon,c,\eta}\ p^{1-2\eta}\log p.
\]
This is **exponent accounting** for the fixed bulk interval. The order-\(p\) recovery cost in (15) uses up the factor \(p^{-1}\) in the short contraction, so the norm budget alone leaves the \(p^{-2\eta}\) benchmark, up to logarithms. As a benchmark in the separate signed Mellin transfer, Gou--Wang--Xu obtain the counting exponent \(1-\omega+2\eta\) from a normalized saving \(p^{-\omega+\varepsilon}\) with the required uniformity and hypotheses. Taking \(\omega=2\eta+\delta\) with \(\delta>0\) would give a counting error \(O(p^{1-\delta+\varepsilon})\) in that transfer. The restriction of (14) to a fixed bulk has yet to be identified with the signed Mellin error in their Sections 3.3 and 3.5. Control of the endpoint tails needed to recover the full count remains open here as well. The lower bound in (15) concerns isometric recovery valid for arbitrary slot weights. Cancellation specific to the prime-weight vectors remains possible. [Gou--Wang--Xu, Section 3.3](https://arxiv.org/html/2611.18825v1#S3.SS3) · [Section 3.5, equation (3.24)](https://arxiv.org/html/2611.18825v1#S3.SS5)

### 5.4. Exact specifications and small-prime checks

For this check set \(\nu=2\bmod p\), use the full unit short interval \(I_{\rm short}\) in the norm and mass columns, and use \(I_{\rm odd}\) for the two final columns. Let \(f_M=\Lambda(M)\Lambda(2p-M)\) for the mass test, and let \(a_M=\Lambda(M)\), \(v_M=\Lambda(2p-M)\) for the last two columns. Both period columns have already been multiplied by the common recovery factor \(p^2\).

| \(p\) | \(\|P_{I_{\rm short}}TP_{I_{\rm short}}\|\) | \(\|\Pi_{\rm hi}f\|^2/\|f\|^2\) | \(\langle v,a\rangle\) | \(\langle v,T_o a\rangle\) |
|---:|---:|---:|---:|---:|
| 3 | 0.33333333 | 0.66666667 | 0 | 0 |
| 5 | 0.22844749 | 0.71442558 | 4.27560160 | 0.38538790 |
| 7 | 0.16486565 | 0.85714286 | 8.80501096 | -1.07970135 |
| 11 | 0.07180830 | 0.90909091 | 21.22512540 | -0.71488587 |
| 13 | 0.05594265 | 0.92307692 | 24.57381833 | 0.56894269 |
| 17 | 0.04781517 | 0.94117647 | 41.23321988 | 1.16958298 |

The decimals are rounded numerical evaluations. Their exact specifications are as follows.

- For the first column compute the real symmetric matrix (2) on \(I_{\rm short}\), and take the largest absolute eigenvalue. The entries are real because \(t\mapsto-t\) conjugates each Kloosterman sum. For the last column use the same exact cyclotomic kernel restricted to \(I_{\rm odd}\) and the logarithmic weights specified above.
- The exact high masses, in order, are \(2/3\), \(1-(r+s)^2/[5(r^2+s^2)]\) with \(r=(\log 2)^2,\ s=(\log 3)(\log 7)\), then \(6/7,\ 10/11,\ 12/13,\ 16/17\). They follow by substituting in (6).
- The unordered odd unit prime-power pairs for the diagonal column are listed below. The exact value is twice the sum over these pairs of the products of the logarithms of their underlying primes.

| \(p\) | Odd unit prime-power pairs |
|---:|:---|
| 3 | empty |
| 5 | \((3,7)\) |
| 7 | \((3,11),(5,9)\) |
| 11 | \((3,19),(5,17),(9,13)\) |
| 13 | \((3,23),(7,19),(9,17)\) |
| 17 | \((3,31),(5,29),(7,27),(9,25),(11,23)\) |

For reproducibility, the exact stationary-phase check uses \(X=e_{p^2}(1)\), \(\Phi_{p^2}(X)=\sum_{j=0}^{p-1}X^{pj}\), and integer exponent-count vectors of length \(p^2\). For every unit \(D\), add one to coefficient \(-t-Dt^{-1}\bmod p^2\) for each unit \(t\), and subtract \(p\) at coefficient \(-2x\bmod p^2\) for each root \(x^2=D\). The polynomial of differences, with degree less than \(p^2\), vanishes modulo \(\Phi_{p^2}\) exactly when its coefficients are constant within each exponent fiber modulo \(p\). This criterion follows by writing the quotient polynomial of degree at most \(p-1\). This exact check was performed for every unit \(D\) and for all six primes. We also checked (2) against the two phase branches on all \(16,64,144,400,576,1024\) respective full short matrix entries, and used the integer Ramanujan identity for the primitive sum in (12). The comparison of numerical eigensolves is supplementary. The proof of the norm bounds is in Section 2.

## Appendix A. Lean 4.36.0 finite-ring certificate blueprint

The fixed pins are Lean `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`. Mathlib's tagged toolchain file uses that exact Lean version. The proposed finite module is `FareyGoldbach/ModP2Seesaw.lean`. The declarations below are a signature blueprint. No Lean implementation or checker run is part of this draft. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) · [Mathlib v4.36.0 toolchain](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.36.0/lean-toolchain)

### A.1. Finite module interface

The following type aliases fix the scalar, index, and norm choices. In the interface for a fixed prime \(p\), obtain `NeZero p` and `NeZero (p ^ 2)` from `hp : Nat.Prime p` and keep the oddness hypothesis `hodd : Odd p` where needed.

```lean
abbrev ModP2 (p : ℕ) := ZMod (p ^ 2)
abbrev UnitP2 (p : ℕ) := (ModP2 p)ˣ
abbrev LowUnit (p : ℕ) := (ZMod p)ˣ
abbrev CellIndex (p : ℕ) := (Fin 2 → ModP2 p) × (Fin 2 → ModP2 p)
abbrev HighIndex (p : ℕ) := LowUnit p × LowUnit p
abbrev L2 (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι
abbrev End2 (ι : Type*) [Fintype ι] := L2 ι →L[ℂ] L2 ι

def unitInv {p : ℕ} (x : UnitP2 p) : ModP2 p := ↑(x⁻¹)
```

The inverse interface includes `unit_mul_inv (x : UnitP2 p) : (x : ModP2 p) * unitInv x = 1`. In `L2 ι` the inner product is \(\sum_{i:\iota}\overline{x_i}y_i\), with squared norm \(\sum_{i:\iota}|x_i|^2\) and no cardinality factor. For continuous linear maps the notation \(\|A\|\) is their operator norm induced by these \(L^2\) norms. The notation \(A^*\) below specifies the Hilbert adjoint, and \(\circ\) denotes continuous-linear composition. [Mathlib v4.36.0, finite Euclidean spaces](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.36.0/Mathlib/Analysis/InnerProductSpace/PiL2.lean)

For fixed \(p\), write `H` for `L2 (UnitP2 p)`, `Hhi` for `L2 (HighIndex p)`, `H0` for `L2 (LowUnit p)`, and `Hcell` for `L2 (CellIndex p)`. The proposed declaration signatures below suppress the fixed \(p\) and its local instances. They use `eZMod n x` for \(\exp(2\pi i\,x.\mathrm{val}/n)\) and take \(\nu\) to be a unit.

```text
fourierP2 : Hcell →L[ℂ] Hcell
slotEmbed (ν : LowUnit p) : H →L[ℂ] Hcell
digitFourier : H ≃ₗᵢ[ℂ] L2 (LowUnit p × ZMod p)
Pi_hi, Pi_0 : H →L[ℂ] H
T, T_hi, T_0 (ν : LowUnit p) : H →L[ℂ] H
highModel (ν : LowUnit p) : Hhi →L[ℂ] Hhi
highPermutation (ν : LowUnit p) : Hhi ≃ₗᵢ[ℂ] Hhi
zeroModel (ν : LowUnit p) : H0 →L[ℂ] H0

T_def (ν : LowUnit p) :
  T ν = (slotEmbed ν)* ∘ fourierP2 ∘ slotEmbed ν
T_blocks (ν : LowUnit p) :
  T ν = T_hi ν + T_0 ν ∧
  T_hi ν = Pi_hi ∘ T_hi ν ∘ Pi_hi ∧
  T_0 ν = Pi_0 ∘ T_0 ν ∘ Pi_0
highModel_eq_scaledUnitary (ν : LowUnit p) :
  highModel ν = (p : ℂ)⁻¹ • highPermutation ν
evenSubspace : Submodule ℂ H0
lowClass (j : Fin 2) : Submodule ℂ H0
classEvenIso (j : Fin 2) : lowClass j ≃ₗᵢ[ℂ] evenSubspace
zeroClass (ν : LowUnit p) (j : Fin 2) : lowClass j →L[ℂ] lowClass j
evenConvolution (ν : LowUnit p) : evenSubspace →L[ℂ] evenSubspace
zeroModel_eq_evenConvolution (ν : LowUnit p) (j : Fin 2) (x : lowClass j) :
  classEvenIso j (zeroClass ν j x) = evenConvolution ν (classEvenIso j x)

rootCharCompressed (ν : LowUnit p) (b : ModP2 p) : H →L[ℂ] H
rootCharZeroModel (ν : LowUnit p) (b : ModP2 p) : H0 →L[ℂ] H0
Pconst : H0 →L[ℂ] H0
rootChar_primitive (ν : LowUnit p) (b : UnitP2 p) :
  rootCharCompressed ν (b : ModP2 p) = (φ : ℂ)⁻¹ • Pi_hi
rootChar_vp_one_high (ν : LowUnit p) (b : ModP2 p)
    (hb : b ≠ 0 ∧ b.val % p = 0) :
  rootCharCompressed ν b ∘ Pi_hi = 0
rootChar_vp_one_zero (ν : LowUnit p) (b : ModP2 p)
    (hb : b ≠ 0 ∧ b.val % p = 0) :
  rootCharZeroModel ν b = ((p : ℂ) - 1)⁻¹ • (I - Pconst) + (φ : ℂ)⁻¹ • Pconst
```

Here `highModel` and `zeroModel` are the digit-Fourier restrictions to the nonzero and zero frequency coordinates, respectively. The two support subspaces `lowClass j` are invariant for `zeroModel ν`, and `zeroClass ν j` is its restriction to the corresponding subspace. The isometry `classEvenIso` uses the two-lift normalization in §2.4. The map `rootCharZeroModel` is the zero-frequency restriction of the compressed root-character operator. In the final signature, `Pconst` is the orthogonal projection in `H0` onto constants and the scalar inverses are complex scalars. The eigenvalues of that zero-digit matrix are exactly \(1/\phi\) on constants and \(1/(p-1)\) on the constant-orthogonal subspace.

The Katz input is a proposition with every arithmetic parameter quantified. The finite module can accept `hk : KatzEvenKloostermanBound` as an explicit argument to the \(2p^{-1/2}\) bound.

```lean
def KatzEvenKloostermanBound : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (_hodd : Odd p),
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (ν : LowUnit p) (χ : LowUnit p →* ℂˣ), χ (-1) = 1 →
      ‖∑ r : LowUnit p,
        (χ r : ℂ) *
          eZMod p (-(ν : ZMod p) *
            ((r : ZMod p) + ((r⁻¹ : LowUnit p) : ZMod p)))‖
      ≤ 2 * Real.sqrt (p : ℝ)
```

### A.2. Algebraic certificates and exact lemmas

1. **Ring and lift data.** Use `ZMod (p^2)`, `ZMod p`, the unit group of the first ring, and finite functions for the Hilbert spaces. Define the reduction map, representatives from `Fin p`, and digit fibers. Prove that every unit is uniquely represented by a nonzero low representative and a high digit. For \(p\) odd and \(x_0^2=D\bmod p\), construct the unique lift explicitly: change a lift of \(x_0\) by \(pu\) and solve the single linear equation with coefficient \(2x_0\ne0\). Prove the square identity for \(y=x-N(M+M')/(2x)\) using \(N^2=0\).
2. **Finite character sums.** Represent phases by roots of unity in \(\mathbb C\), with the geometric-sum lemma for each additive character. A purely algebraic certificate can use the cyclotomic polynomial model instead. Use the explicit inverse expansion \((t_0+pu)^{-1}=t_0^{-1}-pu\,t_0^{-2}\) to prove (3) as an equality of finite sums. Prove the kernel (2) by the unit-ratio bijection, which has fiber size \(\phi\), on each hyperbolic plane.
3. **High digit matrix.** Expand \(UTU^*\) as a finite sum. The two geometric sums force the two frequencies in Section 2.3. Certify the inverse of the map \((a,\alpha)\mapsto(a\alpha^2/4,-4/\alpha)\), the phase in (4), absence of zero-digit entries, and the fact that each surviving scalar has modulus \(p^{-1}\). The scaled matrix is unitary by the explicit permutation and the unit-modulus diagonal.
4. **Zero digit matrix.** Prove the square-class split and the two-to-one isometry onto even functions. Establish the exact quotient matrix and convolution equality by partitioning the sum into pairs \(t,-t\). Diagonalize finite-group convolution using the character basis to obtain the equality in (5). Separately the elementary bound \((p-1)/p\) follows by the triangle inequality. For the compression prove finite Cauchy--Schwarz on each fiber, giving \(\|\Pi_0P_I\|\le\sqrt{L(I)/p}\), and combine the two blocks. In particular the \(3/p\) bound requires only these finite lemmas.
5. **Mass and root projections.** Certify (6) by the formula for an orthogonal averaging projection. Verify that the skew shear preserves the polar form, that the character projectors are orthogonal, and that they commute with the finite Fourier matrix. The map \((x_1,x_2)\mapsto x_1x_2\) on units has \(\phi\)-element fibers. This gives (7) by eliminating \(r\). Certify the Ramanujan formula by subtracting the sum over multiples of \(p\) from the complete sum. Equation (8), the conductor-\(p\) vanishing on high frequencies, and the two equalities in (9) then follow using finite orthogonal projection. For \(v_p(b)=1\), the zero-digit matrix has diagonal \(1/p\) and off-diagonal \(-1/[p(p-1)]\), giving the two exact eigenvalues \(1/\phi\) and \(1/(p-1)\) from the interface above.
6. **Sharp comparison.** In finite dimension use rank-nullity to choose a unit vector in \(\ker D\), apply the triangle inequality for the operator norm, and derive (15). On the \((p-1)^2\)-dimensional nonzero digit-frequency subspace, \(T_{\rm hi}\) has all singular values equal to \(p^{-1}\), and its inverse on that subspace has all singular values equal to \(p\). These statements and (16) use the unitary matrix from item 3 and the single-lift identity \(P_{I_{\rm odd}}\Pi_0P_{I_{\rm odd}}=p^{-1}P_{I_{\rm odd}}\). The exact symbol-level computations for the small primes can be checked by the integer coefficient test in Section 5.4. Decimal spectral approximations are unnecessary for this certificate.

### A.3. External inputs and checked scope

The sole non-elementary local input is the explicitly quantified scalar inequality in (5), obtained from Katz's Theorem 4.1.1. A finite implementation can expose that inequality as a theorem hypothesis with parameters \(p,\nu,\chi\). The exact decomposition, the character projection identities, the \(3/p\) conclusion, and the high inverse remain separate elementary theorems. The sharp asymptotic exponent in (15) also follows from the elementary short bound.

The adelic argument in Section 4 is outside the finite certificate. It uses self-dual Haar measure, the global character on \(\mathbb Q\backslash\mathbb A\), absolute Schwartz convergence, unfolding of the rational root orbit, real Jacobians, and Fourier inversion. The proof in Section 4 specifies those ingredients analytically. The finite steps depend only on the finite lemmas above. Centered arithmetic cancellation at the fixed target is a further open estimate and is not a certificate input.

## References

- Nicholas M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Annals of Mathematics Studies 116, Princeton University Press, 1988, Theorem 4.1.1. [Author's copy](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf#page=29)
- Stephen S. Kudla, *Notes on the Local Theta Correspondence*, lecture notes, 1996. [Author's copy](https://www.math.toronto.edu/~skudla/castle.pdf)
- Haozhe Gou, Victor Y. Wang, and Max Wenqiang Xu, *Landau's problems through ratios of L-functions*, arXiv:2611.18825, Section 3. [Preprint](https://arxiv.org/html/2611.18825v1#S3)
