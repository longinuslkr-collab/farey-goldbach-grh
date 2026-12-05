# Non-Stationary Odd-Order Chowla Dynamical Extremals: Universal Single-Prime Laws, Exact All-Depth Dyadic Theory, Divisible Exact Values, and Multi-Prime Coupling Gaps

**Author**: KenRui Lin (Guangzhou, China; `longinuslkr@gmail.com`)  
**Program Repository**: `https://github.com/longinuslkr-collab/farey-goldbach-grh` (branch `route-p`)  
**Zenodo Concept DOI**: `10.5281/zenodo.24630114`  
**Formal Verification**: Lean 4.36.0 (`--trust=0`, `-DwarningAsError=true`, dual `leanchecker`, zero `sorry`, zero custom `axiom`, zero `native_decide`; transitive axioms contained in $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$) in `lean/FareyGoldbach/OddChowlaDynamicalExtremals.lean` and `lean/tests/RouteP30Audit.lean`.

*(Canonical source alignment: `notes/PAPER30_ODD_CHOWLA_DYNAMICAL_EXTREMALS_DRAFT.md` and `paper/OddChowlaDynamicalExtremals_Prime.tex` share identical section numbering, `Definition 1`, `Theorems 1–5`, Tables 1–3, and verbatim Appendix Scripts A.1–A.6.)*

---

## Abstract

We introduce and systematically analyze the **non-stationary odd-order Chowla dynamical extremal constants** $\alpha_m(\mathcal S) \in [0, 1]$, defined for every odd integer $m \ge 3$ and every finite nonempty set of primes $\mathcal S$ as the supremum of the $m$-point correlation amplitude $\left|\int_0^1 \mathbb E_{\nu_r}\!\left[\prod_{i=0}^{m-1} z_i\right] dr\right|$ over all weak*-measurable families $(\nu_r)_{r \in (0, 1]}$ of translation-invariant Haar-marked probability laws on $\widehat{\mathbb Z} \times \{\pm 1\}^{\mathbb Z}$ satisfying the signed $\mathcal S$-decimation covariance $\mathscr D_d \nu_r = \nu_{r/d}$ for all $\mathcal S$-smooth integers $d \ge 1$.

Our results are **100% unconditional**—requiring neither GRH, nor Elliott's conjecture, nor any unverified external preprint—and establish five structural pillars (`Theorems 1–5`):

1. **Extraction, Compactness Equivalence, Gating, and Stationary Collapse (Theorem 1).** An all-prime non-stationary continuous-scale random countermodel with non-zero $m$-point correlation exists if and only if $\inf_{\mathcal S} \alpha_m(\mathcal S) > 0$. In particular, proving $\inf_{\mathcal S} \alpha_3(\mathcal S) = 0$ would imply the consecutive-shift $(0, 1, 2)$ full-scale 3-point Chowla conjecture $\lim_{X\to\infty} \frac{1}{X}\sum_{n\le X}\lambda(n)\lambda(n+1)\lambda(n+2) = 0$. At order $m = 3$, any all-prime non-stationary model with positive bias can be modulated by an independent randomized phase mask and a continuous-time block-gating process to satisfy simultaneously **full-scale 2-point orthogonality** and **zero upper logarithmic Banach density** on every non-zero level set of the prefix correlation profile. By contrast, restricting to scale-stationary families forces $\inf_{\mathcal S} \alpha_m^{\rm stat}(\mathcal S) = 0$ for every odd $m \ge 3$ (building on Sawin and Tao–Teräväinen), and neither all-prime measurable deterministic markings $z_j = b(R+j)$ nor pure scalar sign-flip profiles ($s(r/2) = -s(r)$, $s(r/3) = -s(r)$) can sustain non-zero bias.
2. **Universal Odd-Order Single-Prime Law and Sporadic Classification (Theorem 2).** For every odd $m \ge 3$ and every prime $p$, the $\mathbb F_2[X]$ parity-check polynomial $P_m(X) = \sum_{j=0}^{m-1} X^j$ satisfies $P_m(X) \mid P_m(X^p) \iff \gcd(p, m) = 1$. Whenever $\gcd(p, m) = 1$, writing $u = p^{-1} \bmod m \in \{1, \dots, m-1\}$, $a = \min(u, m-u)$, $h(m,p) = \max(u, m-u) = m - a$, and $pa = m N(m,p) + \varepsilon$ ($\varepsilon = \pm 1$), the quotient $Q_{m,p}(X) = P_m(X^p)/P_m(X)$ has exact column weights $\{a, h\}$ modulo $p$ ($N$ columns of weight $h$, $p-N$ columns of weight $a$), yielding the universal bound
   $$\alpha_m(\{p\}) \le \frac{p \cdot h(m,p) - 1}{p \cdot h(m,p) + 1}, \qquad \text{with equality if and only if } N(m,p) \ge h(m,p).$$
   For sufficiently large $p$, $\alpha_m(\{p\})$ bifurcates into exactly $\varphi(m)/2$ explicit rational branches (each realized infinitely often by Dirichlet's theorem). Every coprime sporadic prime ($N(m,p) < h(m,p)$) for odd $m \ge 5$ obeys the parity-sharp ceiling $p \le m(m-3)+1$ (attained at $m = 5 \mapsto 11$, $m = 7 \mapsto 29$, $m = 11 \mapsto 89$, while CRT rules out any uniform $m(m-1) - O(m)$ lower bound for the actual largest sporadic prime), and incurs an explicit positive short-brick quantitative deficit below $(ph-1)/(ph+1)$.
3. **Complete 3-Point Single-Prime Classification and All-Depth Dyadic Theory (Theorem 3).** We determine $\alpha_3(\{p\})$ for **every** prime $p$:
   $$\alpha_3(\{2\}) = \frac{4}{7}, \qquad \alpha_3(\{3\}) = \frac{5}{6}, \qquad \alpha_3(\{p\}) = \frac{2p-1}{2p+1}\quad (p \ge 5).$$
   For $p = 2$, we prove the exact all-depth minimum block-cost laws for **every** $k \ge 1$:
   $$d_k := C_k(1, 0, 0) = \min_{0 \le i < 2^k} C_k(1, i, i) = \left\lfloor \frac{3\cdot 2^k - 3}{7} \right\rfloor, \qquad m_k := \min_{t, x, y} C_k(t, x, y) = d_k - \left\lfloor \frac{k}{3} \right\rfloor, \qquad m_{k+3} = m_k + 3\cdot 2^k - 1,$$
   via two finite $3\times 16$ integer potential tables $U^{(7)}, U^{(21)}$, 8-state envelopes, and 3-step witness trees; we prove exact $7 \mid J_k$ divisibility of every $w = 21$ actual-block residual $J_k$ at every depth $k \ge 3$ and establish the sharp 3-layer constant $4p_0 + 2p_1 + p_2 \ge 4/3$. For $p = 3$, $\alpha_3(\{3\}) = 5/6$ follows from a 32-pattern 5-bit deletion monotonicity theorem for $G = \#01 + \#011$ and $D_3 + G$.
4. **Order $m = 5$: First Divisible Closed Form Beyond $m = 3$, Sporadic Brackets, and First 5-Point Coupling (Theorem 4).** For $m = 5$:
   - Every prime $p \ge 7, p \ne 11$ satisfies $\alpha_5(\{p\}) = \frac{4p-1}{4p+1}$ ($p \equiv \pm 1 \bmod 5$) or $\frac{3p-1}{3p+1}$ ($p \equiv \pm 2 \bmod 5$).
   - We establish the **first exact divisible closed form beyond $m = 3$**:
     $$\alpha_5(\{5\}) = \frac{1847}{1950} = 0.9471794871\ldots,$$
     via a $2^{17}$-state 4-layer 625-block integer potential certifying $F(\mu) \ge \frac{103}{625} + \frac{1}{625}F(\mathscr D_5^4\mu)$ and four explicit 625-bit tiles realizing all eight anchor transitions with equality.
   - For the three coprime sporadic primes $p \in \{2, 3, 11\}$, certified free-boundary DP and multi-layer defect automata yield rigorous brackets:
     $$\alpha_5(\{2\}) \in \left[\frac{1045}{1536}, \frac{1406}{2047}\right], \qquad \alpha_5(\{3\}) \in \left[\frac{3449}{4374}, \frac{1725}{2186}\right], \qquad \alpha_5(\{11\}) \in \left[\frac{922375}{966306}, \frac{15373}{16105}\right]$$
     (width $< 1.12 \times 10^{-5}$ at $p = 11$).
   - We prove the **first strict multi-prime coupling drop at order $m = 5$**:
     $$\alpha_5(\{7, 11\}) \le \frac{10}{11} - \frac{2}{8397081} < \min\{\alpha_5(\{7\}), \alpha_5(\{11\})\},$$
     via a 4-window covering bridge and 28-bit forbidden-prefix empty intersection over 3,462 sites, together with an independent period-44 lower witness $\alpha_5(\{11\}) \ge 685/726 > 10/11$.
5. **Three-Point Four-Tier Certificate Ladder and Refined 3-Band Lower Bounds (Theorem 5).** Coupling the depth-6 and depth-7 $w = 21$ integer-slack languages across 3-, 5-, and 7-decimation seams via a rational scale-slack dual budget yields a strictly descending 1→2→3→4 prime upper-bound certificate ladder alongside auxiliary two-prime bounds and explicit 3-band piecewise-covariant lower bounds:
   $$\frac{1083864971}{2418647040} \le \alpha_3(\{2, 3\}) \le \frac{41395}{72576} < \frac{4}{7}, \qquad \frac{15187}{37500} \le \alpha_3(\{2, 3, 5\}) \le \frac{931307}{1632960}, \qquad \alpha_3(\{2, 3, 5, 7\}) \le \frac{1490087}{2612736}.$$

In Lean 4.36.0 (`--trust=0`, `-DwarningAsError=true`, dual `leanchecker`, zero `sorry`, zero custom `axiom`, zero `native_decide`), we formally verify the odd-order $\mathbb F_2[X]$ divisibility theorem, the sporadic prime ceiling and coprime sporadic 4-tuples for $m \in \{3,5,7,9,11\}$, the dual-weight and short-brick deficit deductions, the exact all-depth dyadic formulas and $7 \mid J_k$ local-slack checks, the 32-pattern 5-bit deletion monotonicity and $p=3, 5$ amplitude deductions, the eight 625-bit anchor transitions for $\alpha_5(\{5\})$, the $\{7,11\}$ 28-bit DFS empty intersection, and the rational/real ledger arithmetic; the $2^{17}$-state $p=5$ Bellman–Ford potential, $p \in \{2,3,11\}$ automata, depth-6/7 multi-prime seam enumerations, and 3-band piecewise lower-bound integrals are independently certified by six self-contained Python/NumPy scripts in Appendix A (with all 37 Lean theorem hypotheses documented in Section 7).

---

## 1. Introduction and Main Results

Chowla's conjecture [1] predicts that for every integer $m \ge 2$ and every tuple of distinct shifts $h_1, \dots, h_m$, the autocorrelation $\frac{1}{X}\sum_{n \le X}\prod_{i=1}^m \lambda(n + h_i)$ of the Liouville function $\lambda(n) = (-1)^{\Omega(n)}$ tends to $0$ as $X \to \infty$. Major unconditional progress includes an averaged form over shifts due to Matomäki, Radziwiłł, and Tao [2], the two-point logarithmically averaged Chowla conjecture proved by Tao [3], and all odd-order cases of the logarithmically averaged Chowla conjecture established by Tao and Teräväinen [4], together with structural classification theorems for logarithmic and almost-all-scale correlations [5, 6]; more recently, 2026 preprints [9, 10] address ordinary (non-logarithmic) two-point correlations of $\lambda$ at every fixed nonzero shift (with [10] obtaining stronger quantitative bounds), directly motivating Theorem 1(3)'s construction of non-stationary 3-point models enforcing exact full-scale 2-point orthogonality. In the dynamical Furstenberg-system approach analyzed by Sawin [7], scale-stationary models face strong obstructions, whereas full-scale (non-logarithmic) limits naturally yield *non-stationary* scale-indexed families of Haar-marked shift-invariant laws. In this paper we introduce and study the exact extremal constants governing such non-stationary odd-order families (with machine-checked Lean 4 proofs and reproducible Python/NumPy scripts accompanying this paper in the program repository [8]).

Let $\Omega := \widehat{\mathbb Z} \times \{\pm 1\}^{\mathbb Z}$ equipped with the compact metrizable product topology, where $\widehat{\mathbb Z} = \varprojlim \mathbb Z/M\mathbb Z$ is the ring of profinite integers with normalized Haar measure $\mu_{\rm Haar}$, and let $T : \Omega \to \Omega$ be the joint unit shift
$$T(R, (z_j)_{j \in \mathbb Z}) := (R + 1, (z_{j+1})_{j \in \mathbb Z}).$$
A Borel probability measure $\mu \in \mathcal P(\Omega)$ is a **Haar-marked shift-invariant law** if $T_*\mu = \mu$ and the first-coordinate marginal of $\mu$ is $\mu_{\rm Haar}$.

For every integer $d \ge 1$, the clopen cylinder $\{d \mid R\} \subset \Omega$ has $\mu$-measure $1/d$, and the map
$$I_d : \{d \mid R\} \to \Omega, \qquad I_d(R, (z_j)_{j \in \mathbb Z}) := \left(\frac{R}{d},\ (\lambda(d) z_{dj})_{j \in \mathbb Z}\right),$$
is continuous, where $\lambda(d) = (-1)^{\Omega(d)}$ is the Liouville function. Define the **signed $d$-decimation operator** $\mathscr D_d$ on positive finite Borel measures $F$ on $\Omega$ by the continuous linear map
$$\mathscr D_d F := d \cdot (I_d)_*\!\left(F\big|_{\{d \mid R\}}\right). \tag{1.1}$$
Restricted to Haar-marked shift-invariant probability laws $\mu$, $\mathscr D_d \mu = \operatorname{Law}_\mu(R/d, (\lambda(d)z_{dj})_j \mid d \mid R)$ is again a Haar-marked shift-invariant probability law; moreover $\mathscr D_{d_1}\mathscr D_{d_2} = \mathscr D_{d_1 d_2}$, and $\mathscr D_d$ is weak*-continuous because $\{d \mid R\}$ is clopen and $I_d$ is continuous.

Let $\mathcal S$ be a finite nonempty set of primes, and let $\langle \mathcal S \rangle \subset \mathbb Z_{\ge 1}$ denote the multiplicative monoid of $\mathcal S$-smooth integers.

**Definition 1 (Scale-increment families and $\alpha_m(\mathcal S)$).** A weak*-measurable family $(\nu_r)_{r \in (0, 1]}$ of Haar-marked shift-invariant probability laws on $\Omega$ is an **$\mathcal S$-covariant scale-increment family** if for every $d \in \langle \mathcal S \rangle$ and Lebesgue-almost every $r \in (0, 1]$,
$$\mathscr D_d \nu_r = \nu_{r/d}. \tag{1.2}$$
Equivalently, its integrated **prefix-measure curve** $F_s := \int_0^s \nu_r \, dr$ ($s \in [0, 1]$, with normalized prefix law $\rho_u := u F_{1/u}$ for $u \ge 1$) consists of Haar-marked shift-invariant positive measures of total mass $s$ satisfying:
- (**Ax1**, signed decimation) $\mathscr D_d F_s = d F_{s/d}$ (equivalently $\mathscr D_d \rho_u = \rho_{ud}$) for all $d \in \langle \mathcal S \rangle$ and $s \in [0, 1]$;
- (**Ax2**, prefix dominance) $0 \le F_t - F_s$ and $\|F_t - F_s\|_{\rm TV} = t - s$ for all $0 \le s \le t \le 1$ (equivalently $\rho_u \ge (u/v)\rho_v$ for all $1 \le u \le v$).

For every odd integer $m \ge 3$, define $T_m(j) := \prod_{i=0}^{m-1} z_{j+i}$ and the **non-stationary odd-order Chowla dynamical extremal constant**
$$\alpha_m(\mathcal S) := \sup_{(\nu_r)} \left|\int_0^1 \mathbb E_{\nu_r}[T_m(0)]\, dr\right| = \sup_{(F_s)} \left|\int_\Omega T_m(0)\, dF_1\right|. \tag{1.3}$$
Because $m$ is odd, the global sign flip $(R, z) \mapsto (R, -z)$ commutes with $T$ and $\mathscr D_d$ and negates $T_m(0)$, so the supremum in (1.3) may be taken without absolute values. Writing $\alpha_m^{\rm stat}(\mathcal S)$ for the supremum restricted to scale-stationary families ($\nu_r \equiv \nu$ independent of $r$), we have $\alpha_m^{\rm stat}(\mathcal S) \le \alpha_m(\mathcal S)$.

---

**Theorem 1 (Extraction, Compactness Equivalence, Gating, and Stationary Collapse).** *Let $m \ge 3$ be odd.*
1. *(Extraction from the Liouville function)* For every odd $m \ge 3$,
   $$\limsup_{X \to \infty} \left|\frac{1}{X} \sum_{n \le X} \prod_{i=0}^{m-1} \lambda(n+i)\right| \le \inf_{\mathcal S \text{ finite}} \alpha_m(\mathcal S).$$
   In particular, $\inf_{\mathcal S} \alpha_3(\mathcal S) = 0$ implies the consecutive-shift $(0, 1, 2)$ full-scale 3-point Chowla conjecture $\lim_{X\to\infty}\frac{1}{X}\sum_{n\le X}\lambda(n)\lambda(n+1)\lambda(n+2) = 0$.
2. *(Compactness equivalence)* For every finite nonempty $\mathcal S$, the space of $\mathcal S$-covariant prefix curves $(F_s)_{s \in [0, 1]}$ is compact in the product weak* topology on $\prod_{s \in [0, 1] \cap \mathbb Q} s\mathcal P(\Omega)$, so the supremum $\alpha_m(\mathcal S)$ is **attained**. Moreover, an all-prime covariant scale-increment family $(\nu_r)_{r \in (0, 1]}$ with $\int_0^1 \mathbb E_{\nu_r}[T_m(0)]\,dr \ne 0$ exists **if and only if** $\inf_{\mathcal S} \alpha_m(\mathcal S) > 0$.
3. *(Order $m = 3$: simultaneous 2-point orthogonality and zero log-Banach density)* If $\inf_{\mathcal S} \alpha_3(\mathcal S) > 0$, then there exists an all-prime covariant family $(\nu_r)_{r \in (0, 1]}$ whose increment correlations $f_{\rm new}(r) := \mathbb E_{\nu_r}[z_0 z_1 z_2]$ and prefix laws $\rho_u = u\int_0^{1/u} \nu_r\,dr$ ($u \ge 1$) satisfy:
   - $\mathbb E_{\nu_r}[z_{j_1} z_{j_2}] = 0$ for a.e. $r \in (0, 1]$ and all $j_1 \ne j_2$ (hence $\mathbb E_{\rho_u}[z_{j_1} z_{j_2}] = 0$ for all $u \ge 1$: exact full-scale 2-point orthogonality);
   - $F_{\rm new}(0) := \mathbb E_{\rho_1}[z_0 z_1 z_2] \ne 0$; and
   - in logarithmic scale $t = \log u \in [0, \infty)$, both biased sets $\{t \ge 0 : f_{\rm new}(e^{-t}) \ne 0\}$ and $\{t \ge 0 : \mathbb E_{\rho_{e^t}}[z_0 z_1 z_2] \ne 0\}$ are bounded subsets of $[0, \infty)$, hence have **zero upper logarithmic Banach density** $\lim_{H\to\infty} \sup_{a \ge 0} \frac{1}{H}|E \cap [a, a+H]| = 0$.
4. *(Stationary collapse and deterministic/scalar obstructions)* For every odd $m \ge 3$, every all-prime stationary law $\rho$ satisfies $\mathbb E_\rho[\prod_{i=0}^{m-1} z_{ia}] = 0$ for all $a \ge 1$, whence $\inf_{\mathcal S} \alpha_m^{\rm stat}(\mathcal S) = 0$. Furthermore, no all-prime covariant family admits deterministic measurable markings $z_j = b_u(R+j)$, and no measurable scalar profile $s : \mathbb R_{>0} \to \mathbb R$ satisfying $s(r/2) = -s(r)$ and $s(r/3) = -s(r)$ a.e. can be non-zero on a set of positive measure.

---

**Theorem 2 (Universal Odd-Order Single-Prime Law, Short-Brick Deficit, and Sporadic Classification).** *Let $m \ge 3$ be odd and let $p$ be a prime. Let $P_m(X) := \sum_{j=0}^{m-1} X^j \in \mathbb F_2[X]$.*
1. *($\mathbb F_2[X]$ divisibility)* $P_m(X) \mid P_m(X^p)$ in $\mathbb F_2[X]$ if and only if $\gcd(p, m) = 1$.
2. *(Exact column weights and universal bound)* Assume $\gcd(p, m) = 1$. Let $u \in \{1, \dots, m-1\}$ be the inverse of $p \bmod m$, set $a := \min(u, m - u)$, $h(m, p) := \max(u, m - u) = m - a$, and $\varepsilon := +1$ if $u = a$ and $\varepsilon := -1$ otherwise, so $pa = m N(m, p) + \varepsilon$ with $N(m, p) := (pa - \varepsilon)/m \in \mathbb Z_{\ge 1}$. Then the residue-class column weights mod $p$ of $Q_{m,p}(X) := P_m(X^p)/P_m(X)$ belong to $\{a, h\}$, with exactly $N$ columns of weight $h$ and $p - N$ columns of weight $a$. Setting $K := ph$,
   $$\alpha_m(\{p\}) \le \frac{ph - 1}{ph + 1} = 1 - \frac{2}{ph + 1}, \tag{1.4}$$
   with equality **if and only if** $N(m, p) \ge h(m, p)$.
3. *(Quantitative short-brick deficit for coprime sporadic primes)* Whenever $\gcd(p, m) = 1$ and $N < h$, let $A$ be the set of maximal-column top indices of $Q_{m,p}$ and let $L \le N$ be the maximum length of a cyclic arc of step $+1$ in $A \bmod h$. Setting $W := Lh + 1 < K$ and $B := W + 2(h - 1) + \lfloor (m-1)(1 - p^{-2})\rfloor \ge W$,
   $$\alpha_m(\{p\}) \le \frac{K - 1}{K + 1} - \frac{2(p-1)}{p}\left(1 - \frac{W}{K}\right)\frac{h - 1}{p^2 h^2 B}. \tag{1.5}$$
4. *(Parity-sharp sporadic ceiling, branch count, and CRT non-uniformity)* For every odd $m \ge 5$, every coprime sporadic prime ($N(m,p) < h(m,p)$) satisfies
   $$p \le m(m - 3) + 1. \tag{1.6}$$
   Whenever $m(m-3)+1$ is prime, it is itself sporadic (attained at $m = 5 \mapsto 11$, $m = 7 \mapsto 29$, $m = 11 \mapsto 89$). For $p > m(m-3)+1$ (and $p \ge 5$ at $m=3$), (1.4) holds with equality and splits primes into exactly $\varphi(m)/2$ rational branches $p \mapsto (hp-1)/(hp+1)$ determined by $\pm p \bmod m$, each realized by infinitely many primes via Dirichlet's theorem. Conversely, for any fixed $J \ge 1$, the Chinese Remainder Theorem yields infinitely many odd $m$ whose $2J$ largest $a = 1$ candidates $m^2 - (2j+3)m \pm 1$ ($0 \le j < J$) are all composite, ruling out any uniform lower bound $m(m-1) - O(m)$ for the actual largest sporadic prime.

---

**Theorem 3 (Complete 3-Point Single-Prime Classification and All-Depth Dyadic Theory).**
1. *(Complete 3-point single-prime law)* For **every** prime $p$,
   $$\alpha_3(\{2\}) = \frac{4}{7}, \qquad \alpha_3(\{3\}) = \frac{5}{6}, \qquad \alpha_3(\{p\}) = \frac{2p-1}{2p+1}\quad (p \ge 5). \tag{1.7}$$
2. *(Exact all-depth dyadic formulas)* Let $C_k(t, x, y)$ denote the minimum depth-$k$ dyadic block cost with top parity $t \in \{0, 1\}$ and $k$-bit endpoint codes $x, y \in \{0, \dots, 2^k - 1\}$ (Section 4.1). For **every** integer $k \ge 1$,
   $$d_k := C_k(1, 0, 0) = \min_{0 \le i < 2^k} C_k(1, i, i) = \left\lfloor \frac{3\cdot 2^k - 3}{7} \right\rfloor, \tag{1.8}$$
   $$m_k := \min_{t \in \{0,1\},\ 0 \le x, y < 2^k} C_k(t, x, y) = d_k - \left\lfloor \frac{k}{3} \right\rfloor, \qquad m_{k+3} = m_k + 3\cdot 2^k - 1. \tag{1.9}$$
3. *(Exact $7 \mid J_k$ slack divisibility and sharp 3-layer constant $4/3$)* Under the $w = 21$ integer potential table $U^{(21)}$ (Section 4.1), the actual-block residual $J_k$ of **every** valid dyadic block derivation at every depth $k \ge 3$ is a nonnegative multiple of $7$, so $e_k := J_k / 7 \in \mathbb Z_{\ge 0}$. Moreover, across all 128 states $(t, \ell, h) \in \{0,1\} \times \{0, \dots, 7\}^2$,
   $$3 C_3(t, \ell, h) + v(\ell) - v(h) \ge 8, \qquad v = (0, -2, -1, -3, 0, -2, -1, -3),$$
   yielding the sharp 3-layer inequality $4p_0 + 2p_1 + p_2 \ge 4/3$ (attained by $f(j) = \mathbf 1_{R+j \equiv 2\,(6)}$).

---

**Theorem 4 (Order $m = 5$: Exact Divisible Constant $\alpha_5(\{5\})$, Sporadic Brackets, and $\{7, 11\}$ Coupling).**
1. *(Regular branches)* Every prime $p \ge 7$ with $p \ne 11$ satisfies
   $$\alpha_5(\{p\}) = \begin{cases} \dfrac{4p-1}{4p+1}, & p \equiv \pm 1 \pmod 5,\ p \ne 11, \\[8pt] \dfrac{3p-1}{3p+1}, & p \equiv \pm 2 \pmod 5,\ p \ge 7. \end{cases}$$
2. *(First exact divisible closed form beyond $m = 3$)*
   $$\alpha_5(\{5\}) = \frac{1847}{1950} = 0.9471794871\ldots \tag{1.10}$$
3. *(Certified brackets for the three coprime sporadic primes)*
   $$\alpha_5(\{2\}) \in \left[\frac{1045}{1536}, \frac{1406}{2047}\right], \qquad \alpha_5(\{3\}) \in \left[\frac{3449}{4374}, \frac{1725}{2186}\right], \qquad \alpha_5(\{11\}) \in \left[\frac{922375}{966306}, \frac{15373}{16105}\right]. \tag{1.11}$$
4. *(First strict 5-point multi-prime coupling drop)*
   $$\alpha_5(\{7, 11\}) \le \frac{10}{11} - \frac{2}{8397081} < \min\{\alpha_5(\{7\}), \alpha_5(\{11\})\}. \tag{1.12}$$

---

**Theorem 5 (Three-Point Four-Tier Certificate Ladder, Auxiliary Gaps, and Refined Lower Bounds).**
1. *(Four-tier strictly descending certificate ladder and refined 3-band lower bounds)*
   $$\begin{aligned}
   \alpha_3(\{2\}) &= \frac{4}{7} = 0.57142857\ldots, \\
   \frac{1083864971}{2418647040} \le \alpha_3(\{2, 3\}) &\le \frac{41395}{72576} = 0.57036761\ldots < \frac{4}{7}, \\
   \frac{15187}{37500} \le \alpha_3(\{2, 3, 5\}) &\le \frac{931307}{1632960} = 0.57031831\ldots < \frac{41395}{72576}, \\
   \alpha_3(\{2, 3, 5, 7\}) &\le \frac{1490087}{2612736} = 0.57031671\ldots < \frac{931307}{1632960}.
   \end{aligned} \tag{1.13}$$
2. *(Auxiliary two-prime upper bounds)*
   $$\alpha_3(\{2, 5\}) \le \frac{4}{7} - \frac{43}{192000}, \qquad \alpha_3(\{2, 7\}) \le \frac{4}{7} - \frac{1}{10752}. \tag{1.14}$$
3. *(Qualitative characterization of true strict monotonicity)* The true extremal values satisfy $\alpha_3(\{2, 3, 5\}) < \alpha_3(\{2, 3\})$ if and only if no positive extremal $\{2, 3\}$-covariant scale-increment family satisfies $\mathscr D_5$-covariance.

---

## 2. Proof of Theorem 1: Model Structure, Compactness, Gating, and Stationary Collapse

### 2.1 Extraction from $\lambda$ and Compactness Equivalence

**Lemma 2.1 (Extraction and Compactness).** *Parts (1) and (2) of Theorem 1 hold.*

*Proof.* Extend $\lambda(n) := 1$ arbitrarily for all integers $n \le 0$. Suppose along a sequence $X_j \to \infty$ we have $\frac{1}{X_j}\sum_{n \le X_j} \prod_{i=0}^{m-1} \lambda(n+i) \to c$. For each rational $s \in (0, 1] \cap \mathbb Q$, define the empirical prefix measure of mass $\lfloor s X_j \rfloor / X_j \to s$ on $\Omega$ by
$$F_{s, j} := \frac{1}{X_j} \sum_{n=1}^{\lfloor s X_j \rfloor} \delta_{(n \in \widehat{\mathbb Z},\ (\lambda(n+k))_{k \in \mathbb Z})}.$$
Fix any cylinder test function $\phi(R, z)$ depending only on $R \bmod M$ and $(z_k)_{|k| \le K}$ ($K \ge 0$). Shifting $n \mapsto n+1$ telescopes to two boundary atoms at $n = 1$ and $n = \lfloor s X_j \rfloor + 1$, giving $|(T_* F_{s, j} - F_{s, j})(\phi)| \le 2\|\phi\|_\infty / X_j = O_{\phi}(1 / X_j) \to 0$ (covering pure-marker tests $K = 0$ as well). Similarly, for any integer $d \ge 1$, complete multiplicativity $\lambda(dn + dk) = \lambda(d)\lambda(n+k)$ for $dn + dk \ge 1$ shows that $(I_d)_*(F_{s, j}|_{\{d \mid R\}})$ coincides with $F_{s/d, j}$ outside at most $O((K + 1)d)$ boundary indices where $dn + dk \le 0$ or $n$ is near $s X_j / d$, hence
$$\left|(\mathscr D_d F_{s, j} - d F_{s/d, j})(\phi)\right| \ll_{\phi} \frac{(K + 1)d}{X_j} \longrightarrow 0 \qquad (j \to \infty).$$
Also, for rational $0 \le s \le t \le 1$, we have $0 \le F_{t, j} - F_{s, j}$ and $(F_{t, j} - F_{s, j})(\Omega) = (\lfloor t X_j \rfloor - \lfloor s X_j \rfloor)/X_j \to t - s$.

For every $s \in [0, 1]$, the set $s\mathcal P(\Omega)$ of positive Borel measures of total mass $s$ on the compact metrizable space $\Omega$ is compact and metrizable in the weak* topology. By Tychonoff's theorem, $\prod_{s \in [0, 1] \cap \mathbb Q} s\mathcal P(\Omega)$ is compact (and sequentially compact since $\mathbb Q \cap [0, 1]$ is countable). Passing to a diagonal subsequence yields a limit $(F_s)_{s \in [0, 1] \cap \mathbb Q}$ such that:
- each $F_s$ is $T$-invariant with first-coordinate marginal $s \mu_{\rm Haar}$;
- $\mathscr D_d F_s = d F_{s/d}$ for all $d \ge 1$ and $s \in [0, 1] \cap \mathbb Q$ (since $\mathscr D_d$ is weak*-continuous);
- $0 \le F_t - F_s$ and $\|F_t - F_s\|_{\rm TV} = t - s$ for all rational $0 \le s \le t \le 1$; and
- $\int_\Omega T_m(0)\,dF_1 = c$.

By total-variation Lipschitz continuity $\|F_t - F_s\|_{\rm TV} = t - s$, $(F_s)$ extends uniquely to a total-variation-continuous curve on all $s \in [0, 1]$ preserving $T$-invariance, Haar marginals, (Ax1), and (Ax2). Since the positive measure $\Lambda(A \times E) := \int_A dF_s(E)$ defined by $\Lambda((s, t] \times E) = (F_t - F_s)(E)$ on $[0, 1] \times \Omega$ has first-coordinate marginal equal to Lebesgue measure $dr$ on $[0, 1]$, disintegration of measures on the compact Polish space $\Omega$ yields a weak*-measurable family $(\nu_r)_{r \in (0, 1]} \subset \mathcal P(\Omega)$ such that $F_s = \int_0^s \nu_r \, dr$ for all $s \in [0, 1]$. For each countable test family of cylinder functions $\phi$, differentiating $T_* F_s = F_s$ and $\mathscr D_d F_s = d F_{s/d} = \int_0^s \nu_{r/d}\,dr$ (after substituting $r = d r'$) with respect to $s$ shows that $T_* \nu_r = \nu_r$, the $R$-marginal of $\nu_r$ is $\mu_{\rm Haar}$, and $\mathscr D_d \nu_r = \nu_{r/d}$ for Lebesgue-almost every $r \in (0, 1]$ and all $d \ge 1$. Restricting to any finite $\mathcal S$ proves $|c| \le \alpha_m(\mathcal S)$, giving Theorem 1(1).

The exact same compactness argument in $\prod_{s \in [0, 1] \cap \mathbb Q} s\mathcal P(\Omega)$ proves that the feasible set of $\mathcal S$-covariant prefix curves $(F_s)_{s \in [0, 1]}$ is compact and that the functional $(F_s) \mapsto \int_\Omega T_m(0)\,dF_1$ is weak*-continuous, so $\alpha_m(\mathcal S)$ is attained. If $\inf_{\mathcal S} \alpha_m(\mathcal S) = \alpha_* > 0$, take an increasing exhaustion $\mathcal S_1 \subset \mathcal S_2 \subset \cdots$ of all primes and pick maximizing prefix curves $(F_s^{(k)})$ with $\int_\Omega T_m(0)\,dF_1^{(k)} = \alpha_m(\mathcal S_k) \ge \alpha_*$. Any weak* cluster point $(F_s)$ in $\prod_{s \in [0,1]\cap\mathbb Q} s\mathcal P(\Omega)$ satisfies $\mathscr D_d F_s = d F_{s/d}$ for **every** integer $d \ge 1$ and $\int_\Omega T_m(0)\,dF_1 \ge \alpha_* > 0$; disintegrating produces an all-prime covariant scale-increment family with correlation $\ge \alpha_* > 0$. Conversely, restricting any all-prime covariant family with correlation $c > 0$ to any finite $\mathcal S$ gives $\alpha_m(\mathcal S) \ge c$, so $\inf_{\mathcal S} \alpha_m(\mathcal S) \ge c > 0$. $\square$

### 2.2 Stationary Collapse for All Odd $m \ge 3$

**Lemma 2.2 (Stationary Collapse).** *Let $m \ge 3$ be odd, and let $\rho \in \mathcal P(\Omega)$ be a Haar-marked shift-invariant law satisfying $\mathscr D_p \rho = \rho$ for every prime $p$. Then $C(a) := \mathbb E_\rho\!\left[\prod_{i=0}^{m-1} z_{ia}\right] = 0$ for every integer $a \ge 1$. Consequently, $\inf_{\mathcal S} \alpha_m^{\rm stat}(\mathcal S) = 0$.*

*Proof.* Such a law $\rho$ is a dynamical model of the Liouville function in the sense of Sawin [7, Definition 1.1] (where Sawin already remarks after Definition 1.4 that odd-order vanishing should follow along the Tao–Teräväinen method), with the division pushforward on $\{p \mid R\}$ rescaling measure by $1/p$ and flipping signs. Because $m$ is odd, $\lambda(p)^m = (-1)^m = -1$, so $\mathscr D_p \rho = \rho$ gives for every prime $p$ and every integer $a \ge 1$:
$$\mathbb E_\rho\!\left[(p \mathbf 1_{p \mid R} - 1)\prod_{i=0}^{m-1} z_{iap}\right] = \mathbb E_\rho\!\left[\prod_{i=0}^{m-1} z_{iap} \,\Big|\, p \mid R\right] - \mathbb E_\rho\!\left[\prod_{i=0}^{m-1} z_{iap}\right] = (-1)^m C(a) - C(ap) = -C(a) - C(ap). \tag{2.1}$$
Because $(\Omega, \rho, T)$ is a fixed stationary measure-preserving system with finite-valued process $(z_n)_{n \in \mathbb Z}$, the entropy-decrement inequality of Tao and Teräväinen [6, Proposition 2.2] applies directly to (2.1): for every $\delta > 0$, the dyadic scales $2^k$ on which the prime average of $|C(a) + C(ap)|$ exceeds $\delta$ satisfy $\sum_{k \in \mathcal M_\delta} 1/k < \infty$. Summing the dyadic prime blocks with weights $1/p$ and normalizing by $\sum_{p \le X} 1/p = \log\log X + O(1)$ directly yields, for every fixed $a \ge 1$,
$$\lim_{X \to \infty} \mathbb E^{\log}_{p \le X} |C(a) + C(ap)| = 0. \tag{2.2}$$
Applying (2.2) twice (using $|C(a) - C(apq)| \le |C(a) + C(ap)| + |C(ap) + C(apq)|$) gives the double-prime representation
$$C(a) = \lim_{X \to \infty} \lim_{Y \to \infty} \mathbb E^{\log}_{p \le X} \mathbb E^{\log}_{q \le Y} C(apq). \tag{2.3}$$
Now apply the structural multicorrelation theorem of Tao and Teräväinen [5, Theorem 4.4 and Proposition 4.5] directly to the fixed measure-preserving system $(\Omega, \rho, T)$: $C(a)$ decomposes as $C(a) = N(a) + E(a)$, where $N$ is a uniform limit of nilsequences of some finite step $s$ and $E$ has vanishing ordinary prime average $\lim_{X\to\infty}\frac{1}{\pi(X)}\sum_{p\le X}|E(ap)| = 0$; by partial summation (Abel summation against $1/p$), this immediately implies $\lim_{X\to\infty}\mathbb E^{\log}_{p\le X}|E(ap)| = 0$. Given $\varepsilon > 0$, approximate $N$ uniformly within $\varepsilon$ by a finite linear combination of nilsequences and evaluate the double logarithmic prime average (2.3) via [5, Proposition 5.6 and Lemma 5.8] (similarly transferring the ordinary prime average in Lemma 5.8 to the $1/p$-weighted average by partial summation, and applying the iterated $\limsup_{X\to\infty}\limsup_{Y\to\infty}$ estimate in the original order since (2.2) already guarantees the inner limit of $C(apq)$): every irrational nilcharacter contributes $0$ in the limit, while the remaining periodic component (say of period $Q$) averages to the $Q$-periodic function
$$H_\varepsilon(a) := \frac{1}{\varphi(Q)^2} \sum_{u, v \in (\mathbb Z/Q\mathbb Z)^\times} H(auv),$$
satisfying $\sup_{a \ge 1} |C(a) - H_\varepsilon(a)| \le \varepsilon$.

For every prime $p \equiv 1 \pmod Q$, we have $H_\varepsilon(ap) = H_\varepsilon(a)$ and hence
$$|C(a) + C(ap)| \ge 2|H_\varepsilon(a)| - |C(a) - H_\varepsilon(a)| - |C(ap) - H_\varepsilon(ap)| \ge 2|C(a)| - 4\varepsilon.$$
By the prime number theorem in arithmetic progressions together with partial summation, the primes $p \equiv 1 \pmod Q$ occupy asymptotic logarithmic density $1/\varphi(Q) > 0$ in (2.2), so
$$0 = \lim_{X \to \infty} \mathbb E^{\log}_{p \le X} |C(a) + C(ap)| \ge \frac{1}{\varphi(Q)} \max(0, 2|C(a)| - 4\varepsilon),$$
whence $|C(a)| \le 2\varepsilon$. Letting $\varepsilon \downarrow 0$ gives $C(a) = 0$ for all $a \ge 1$.

Finally, the stationary prefix curves ($F_s = s\rho$ for a single $\mathcal S$-invariant law $\rho$) form a weak*-closed subset of the compact space in Lemma 2.1. If $\inf_{\mathcal S} \alpha_m^{\rm stat}(\mathcal S) > 0$, passing to a weak* cluster point along an exhaustion $\mathcal S_k \uparrow \mathcal P$ would yield an all-prime stationary law $\rho$ with $C(1) > 0$, contradicting $C(1) = 0$. $\square$

### 2.3 Order $m = 3$: Randomized Phase Mask and Zero Log-Banach Gating

**Lemma 2.3 (Exact 2-Point Orthogonality and Zero Log-Banach Density for $m = 3$).** *Part (3) of Theorem 1 holds.*

*Proof.* Suppose $\inf_{\mathcal S} \alpha_3(\mathcal S) > 0$. By Lemma 2.1, there exists an all-prime covariant scale-increment family $(\nu_r)_{r \in (0, 1]}$ with $\int_0^1 f(r)\,dr \ne 0$, where $f(r) := \mathbb E_{\nu_r}[z_0 z_1 z_2]$. We construct both modulations directly on $r \in (0, 1]$ without leaving the domain of Definition 1.

**Step 1 (Randomized Phase Mask for Exact 2-Point Orthogonality).** Define the real-valued trigonometric polynomial
$$K(t) := \frac{1}{2}\bigl(\cos(2\pi t) + \cos(4\pi t)\bigr) = \frac{1}{4}\bigl(e(t) + e(-t) + e(2t) + e(-2t)\bigr) \in [-1, 1] \qquad (t \in \mathbb T = \mathbb R/\mathbb Z),$$
where $e(t) := e^{2\pi i t}$. Sample $(U, V) \in \mathbb T^2$ uniformly according to Haar measure, and conditionally independently across $j \in \mathbb Z$ draw binary signs $M_j \in \{\pm 1\}$ with conditional mean
$$\mathbb E[M_j \mid U, V] = K(U + jV), \qquad \text{i.e., } \Pr(M_j = +1 \mid U, V) = \frac{1 + K(U + jV)}{2}.$$
- *Shift and unsigned-decimation invariance:* The maps $(U, V) \mapsto (U + V, V)$ and $(U, V) \mapsto (U, dV)$ (for every integer $d \ge 1$) are measure-preserving endomorphisms of the compact abelian group $\mathbb T^2$ with normalized Haar measure. Hence the law of $(M_{j+1})_j$ and the law of $(M_{dj})_j$ both coincide identically with the law of $(M_j)_j$.
- *Exact 2-point orthogonality:* For any two distinct integers $j_1 \ne j_2$, the map $(U, V) \mapsto (U + j_1 V, U + j_2 V)$ has determinant $j_2 - j_1 \ne 0$, hence preserves Haar measure on $\mathbb T^2$. Therefore
  $$\mathbb E[M_{j_1} M_{j_2}] = \mathbb E\!\left[K(U + j_1 V) K(U + j_2 V)\right] = \left(\int_{\mathbb T} K(t)\,dt\right)^2 = 0.$$
- *Exact 3-point moment $1/32$:* For $j = 0, 1, 2$, conditional independence gives
  $$\mathbb E[M_0 M_1 M_2] = \int_{\mathbb T^2} K(U) K(U+V) K(U+2V)\,dU\,dV = \frac{1}{4^3} \sum_{a, b, c \in \{\pm 1, \pm 2\}} \mathbf 1_{a+b+c=0}\mathbf 1_{b+2c=0}.$$
  Since $b = -2c$ and $a = c$ with $a, b, c \in \{\pm 1, \pm 2\}$, the **only** solutions are $(a, b, c) = (1, -2, 1)$ and $(-1, 2, -1)$, yielding
  $$\mathbb E[M_0 M_1 M_2] = 2 \cdot \left(\frac{1}{4}\right)^3 = \frac{1}{32}.$$

**Step 2 (Continuous-Time Block Gating for Zero Upper Logarithmic Banach Density).** Fix a reference scale $r_0 \in (0, 1)$ (selected in Step 3 below) and a width $0 < \varepsilon < 1/4$. Draw $\theta \in [0, 4)$ uniformly at random, partition $\mathbb R$ into blocks $I_k := [4k+\theta, 4k+4+\theta)$ ($k \in \mathbb Z$), and independently for each block $k$ draw independent fair signs $A_k, B_k \in \{\pm 1\}$. Denote the union of the three marked $\varepsilon$-subintervals across all blocks by
$$\begin{aligned} U_\theta &:= \bigcup_{k \in \mathbb Z} \Bigl([4k+\theta,\, 4k+\theta+\varepsilon) \cup [4k+\theta+1,\, 4k+\theta+1+\varepsilon) \\ &\quad {}\cup [4k+\theta+2,\, 4k+\theta+2+\varepsilon)\Bigr), \end{aligned}$$
and define the marked-region sign field $W(t) \in \{\pm 1\}$ for $t \in U_\theta$ to equal $A_k$, $B_k$, and $A_k B_k$ on the three respective subintervals of $I_k$. Independently of $\theta$ and $(A_k, B_k)_{k \in \mathbb Z}$, let $(\xi_j)_{j \in \mathbb Z}$ be a fixed countable family of independent fair $\{\pm 1\}$ bits. For every scale $r > 0$, define the discrete sampled process $(W_r(j))_{j \in \mathbb Z}$ by
$$W_r(j) := \begin{cases} W(r_0 j / r), & \text{if } r_0 j / r \in U_\theta, \\ \xi_j, & \text{if } r_0 j / r \notin U_\theta. \end{cases}$$
- By construction, $(W_r(j))_{j \in \mathbb Z}$ is shift-invariant in $j$ (shifting $j \mapsto j + 1$ shifts $\theta$ by $-r_0/r \bmod 4$, preserving the uniform law of $\theta$ and the i.i.d. laws of $(A_k, B_k)$ and $(\xi_j)$), satisfies $(W_r(dj))_{j \in \mathbb Z} \stackrel{d}{=} (W_{r/d}(j))_{j \in \mathbb Z}$ for every integer $d \ge 1$ (since $r_0(dj)/r = r_0 j/(r/d)$ and $(\xi_{dj})_j \stackrel{d}{=} (\xi_j)_j$), and for every finite cylinder on $|j| \le K$ the map $r \mapsto \operatorname{Law}((W_r(j))_{|j|\le K})$ is piecewise continuous and hence Borel measurable. (Note that $W_r$ itself can have positive 2-point correlation $\frac{3}{4}(\varepsilon - |t|)_+$ with $t := r_0(j_2 - j_1)/r$ when $0 < |t| < \varepsilon$, as both points may enter the same marked subinterval; exact 2-point orthogonality of the combined process is enforced by the independent phase mask $M$ from Step 1.)
- For any step $h > 0$, define $G(h)$ from the joint law of the three distinct sample coordinates $(0, 1, 2)$ at scale $r = r_0 / h$ (sampling positions $0, h, 2h$):
  $$G(h) := \mathbb E\!\left[W_{r_0/h}(0)\,W_{r_0/h}(1)\,W_{r_0/h}(2)\right].$$
  Whenever at least one of $0, h, 2h$ lies outside $U_\theta$, the corresponding factor is an independent mean-$0$ bit $\xi_i$ ($i \in \{0, 1, 2\}$ distinct), so the conditional expectation given $\theta$ and $(A_k, B_k)$ vanishes identically. On the event $\{0, h, 2h\} \subset U_\theta$, the product $W(0)W(h)W(2h)$ has non-zero conditional expectation over $(A_k, B_k)$ if and only if $(0, h, 2h)$ fall into the three distinct marked $\varepsilon$-subintervals of the **same** block $I_k$ (since $A_k, B_k, A_k B_k$ are mean-$0$ and pairwise independent across both subintervals and blocks, and $0 < h < 2h$ forces the increasing order), in which case $A_k \cdot B_k \cdot (A_k B_k) = +1$. Letting $u = -\theta \bmod 4 \in [0, 4)$ be the position of $0$ inside its block, this requires $0 \le u < \varepsilon$, $1 \le u + h < 1 + \varepsilon$, and $2 \le u + 2h < 2 + \varepsilon$, i.e.
  $$\max(0,\, 1 - h,\, 2 - 2h) \le u < \min(\varepsilon,\, 1 + \varepsilon - h,\, 2 + \varepsilon - 2h).$$
  The length of this interval is $(\varepsilon - 2|h - 1|)_+$. Dividing by the block length $4$ gives the exact 3-point kernel
  $$G(h) = \mathbb E\!\left[W_{r_0/h}(0)\,W_{r_0/h}(1)\,W_{r_0/h}(2)\right] = \frac{1}{4}\bigl(\varepsilon - 2|h - 1|\bigr)_+, \tag{2.4}$$
  so $\mathbb E[W_r(0)W_r(1)W_r(2)] = G(r_0/r)$ for every $r > 0$.

**Step 3 (Combining Mask and Gating on $r \in (0, 1]$).** Since $\int_0^1 f(r)\,dr \ne 0$, pick a Lebesgue point $r_0 \in (0, 1)$ of $f(r) = \mathbb E_{\nu_r}[z_0 z_1 z_2]$ with $f(r_0) \ne 0$. Choose $0 < \varepsilon < \min(1/4, 2(1 - r_0))$ small enough that the compact support $[r_0/(1 + \varepsilon/2),\, r_0/(1 - \varepsilon/2)]$ of $r \mapsto G(r_0/r)$ lies strictly inside $(0, 1)$ and, by the Lebesgue differentiation theorem at $r_0$, $\int_0^1 f(r) G(r_0/r)\,dr \ne 0$. At each scale $r \in (0, 1]$, form $\nu_r^{\rm new}$ by multiplying the signs $(z_j)_{j \in \mathbb Z}$ of $\nu_r$ independently by the phase mask $(M_j)_{j \in \mathbb Z}$ and the sampled gating process $(W_r(j))_{j \in \mathbb Z}$:
$$z_j^{\rm new} := z_j \cdot M_j \cdot W_r(j).$$
Because $M$ and $W_r$ are shift-invariant, $\nu_r^{\rm new}$ is a Haar-marked shift-invariant law. Under signed $d$-decimation ($d \ge 1$), we have the distributional identities $(M_{dj})_{j \in \mathbb Z} \stackrel{d}{=} (M_j)_{j \in \mathbb Z}$ and $(W_r(dj))_{j \in \mathbb Z} \stackrel{d}{=} (W_{r/d}(j))_{j \in \mathbb Z}$ (comparing $(\xi_{dj})_j \stackrel{d}{=} (\xi_j)_j$ on unmarked coordinates), so $\mathscr D_d \nu_r^{\rm new} = \nu_{r/d}^{\rm new}$ for every $d \ge 1$ and a.e. $r \in (0, 1]$. By independence of $M$, $\mathbb E_{\nu_r^{\rm new}}[z_{j_1}^{\rm new} z_{j_2}^{\rm new}] = 0$ for a.e. $r \in (0, 1]$ and all $j_1 \ne j_2$, hence $\mathbb E_{\rho_u^{\rm new}}[z_{j_1} z_{j_2}] = 0$ for every $u \ge 1$. Moreover,
$$f_{\rm new}(r) := \mathbb E_{\nu_r^{\rm new}}[z_0 z_1 z_2] = \frac{1}{32}\,f(r)\,G\!\left(\frac{r_0}{r}\right), \qquad F_{\rm new}(t) := \mathbb E_{\rho_{e^t}^{\rm new}}[z_0 z_1 z_2] = \frac{e^t}{32}\int_0^{e^{-t}} f(r)\,G\!\left(\frac{r_0}{r}\right) dr \quad (t \ge 0).$$
By our choice of $\varepsilon$, $F_{\rm new}(0) = \frac{1}{32}\int_0^1 f(r) G(r_0/r)\,dr \ne 0$. For all $t \ge t_+ := \log((1 + \varepsilon/2)/r_0)$, we have $e^{-t} \le r_0/(1 + \varepsilon/2)$, which lies below the support of $G(r_0/r)$, so $f_{\rm new}(e^{-t}) = 0$ and $F_{\rm new}(t) = 0$ identically. Hence both $\{t \ge 0 : f_{\rm new}(e^{-t}) \ne 0\}$ and $\{t \ge 0 : F_{\rm new}(t) \ne 0\}$ are contained in the bounded interval $[0, t_+]$, so their intersection with any sliding window $[a, a+H]$ ($a \ge 0$) has measure at most $t_+$, giving exact zero upper logarithmic Banach density. $\square$

### 2.4 Deterministic Markings and Scalar Sign-Flip Obstructions

**Lemma 2.4 (Obstructions for Deterministic Markings and Scalar Profiles).** *Part (4) of Theorem 1 holds.*

*Proof.*
- *(Deterministic measurable markings)* Suppose an all-prime covariant prefix family $(\rho_u)_{u \ge 1}$ has deterministic measurable markings $\rho_u(dR, dz) = \mu_{\rm Haar}(dR)\,\delta_{(b_u(R+j))_j}(dz)$ for measurable $b_u : \widehat{\mathbb Z} \to \{\pm 1\}$. (Note that for a single prime $\mathcal S = \{p\}$, the stationary deterministic marking $b(R) := (-1)^{v_p(R)}$—defined on the full-Haar-measure set $\{R \in \widehat{\mathbb Z} : v_p(R) < \infty\}$—satisfies $b(pR) = -b(R)$ a.e. and yields a deterministic $\{p\}$-covariant prefix graph $\rho_u \equiv \mu_{\rm Haar}(dR)\,\delta_{(b(R+j))_j}(dz)$, so the all-prime hypothesis is essential.) For any $1 \le u \le v$, prefix dominance $\rho_u \ge (u/v)\rho_v$ forces $\rho_v \ll \rho_u$; since both measures are graphs over the same Haar marginal on $\widehat{\mathbb Z}$, their graphs agree $\mu_{\rm Haar}$-almost everywhere, whence $b_u = b$ is independent of $u$. Signed $p$-decimation $\mathscr D_p \rho = \rho$ then forces $b(pR) = -b(R)$ for $\mu_{\rm Haar}$-a.e. $R$ and every prime $p$. Fix any cylinder function $g : \widehat{\mathbb Z} \to \mathbb R$ depending only on $R \bmod Q$. For every prime $p \equiv 1 \pmod Q$, $g(pR) = g(R)$, so changing variables on $\{p \mid R\}$ gives
  $$\int_{\widehat{\mathbb Z}} b(R) g(R)\,dR = -\int_{\widehat{\mathbb Z}} b(pR) g(pR)\,dR = -\int_{\widehat{\mathbb Z}} b(R) g(R)\, p \mathbf 1_{p \mid R}\,dR.$$
  (indeed, the map $R \mapsto pR$ pushes $\mu_{\rm Haar}$ forward to $p\mathbf 1_{p\mid R}\,dR$, so $\int b(R) g(R) p\mathbf 1_{p\mid R}\,dR = \int b(pR)g(pR)\,dR = -\int b(R)g(R)\,dR$).
  Summing over $p \le X$, $p \equiv 1 \pmod Q$ with weight $1/p$ and dividing by $L_Q(X) := \sum_{p \le X,\, p \equiv 1\,(Q)} 1/p$ yields
  $$\int_{\widehat{\mathbb Z}} b(R) g(R)\,dR = -\int_{\widehat{\mathbb Z}} b(R) g(R)\, Y_X(R)\,dR, \qquad Y_X(R) := \frac{1}{L_Q(X)} \sum_{\substack{p \le X \\ p \equiv 1 \pmod Q}} \mathbf 1_{p \mid R}.$$
  Under $\mu_{\rm Haar}$, the indicators $\mathbf 1_{p \mid R}$ are mutually independent Bernoulli$(1/p)$ variables across distinct primes $p$, so $\mathbb E[Y_X] = 1$ and $\operatorname{Var}(Y_X) = L_Q(X)^{-2}\sum \frac{1}{p}(1 - \frac{1}{p}) \le 1/L_Q(X) \to 0$ as $X \to \infty$ (by Dirichlet's theorem, $L_Q(X) \to \infty$). By Cauchy–Schwarz, $\int b g Y_X \to \int b g$, forcing $\int b g = -\int b g$, hence $\int b g = 0$ for every cylinder function $g$. Since cylinder functions are dense in $L^2(\widehat{\mathbb Z}, \mu_{\rm Haar})$, we obtain $b = 0$ a.e., contradicting $|b| = 1$.
- *(Pure scalar sign-flip profiles)* Suppose $s : \mathbb R_{>0} \to \mathbb R$ is Lebesgue measurable and satisfies $s(r/2) = -s(r)$ and $s(r/3) = -s(r)$ for a.e. $r > 0$. Set $g(t) := s(e^t)$ on $\mathbb R$. Then $g(t - \log 2) = -g(t)$ and $g(t - \log 3) = -g(t)$ a.e., so $g$ is invariant a.e. under translation by $2\log 2$ and by $2\log 3$. Passing to the quotient circle $\mathbb R / (2\log 2)\mathbb Z$, translation by $2\log 3$ is an irrational rotation because $2^a \ne 3^b$ for all $(a, b) \in \mathbb N^2 \setminus \{(0, 0)\}$ (formalized in Lean as `no_scalar_sign_flip_two_three`). By ergodicity of irrational rotations on the circle, $g$ is a.e. constant; combined with $g(t - \log 2) = -g(t)$ a.e., this forces $g = 0$ a.e., hence $s = 0$ a.e. $\square$

### 2.5 Single-Prime Shell Reduction and Exact Finite-Depth Limit

For a single prime $\mathcal S = \{p\}$, averaging $\nu_r$ over the top logarithmic shell $r \in (1/p, 1]$ forms a single Haar-marked shift-invariant **mother law** $\mu := \frac{p}{p-1}\int_{1/p}^1 \nu_r \, dr$. Write $T_m(j) = (-1)^{f(j)}$ with defect bits $f(j) \in \{0, 1\}$, and let $q_n := \Pr_{\mathscr D_p^n \mu}(f(0) = 1)$ be the layer-$n$ defect probability. Because $\int_{p^{-n-1}}^{p^{-n}} dr = \frac{p-1}{p} p^{-n}$ and $\mathbb E[(-1)^f] = 1 - 2\Pr(f=1)$, the objective (1.3) becomes identically
$$\int_0^1 \mathbb E_{\nu_r}[T_m(0)]\, dr = 1 - \frac{2(p-1)}{p}\sum_{n=0}^{\infty} p^{-n} q_n. \tag{2.5}$$
Conversely, any fixed measurable top-shell family $(\nu_r)_{r \in (1/p, 1]}$ extends uniquely up to Lebesgue-null sets (i.e., a.e. in $r \in (0, 1]$, matching Definition 1) downward to a $\{p\}$-covariant scale-increment family, with the formula $\nu_{r/p^n} := \mathscr D_p^n \nu_r$ ($r \in (1/p, 1]$, $n \ge 0$) selecting a canonical pointwise representative (in particular, any Haar-marked shift-invariant mother law $\mu$ realizes (2.5) via the top-shell-constant family $\nu_r := \mathscr D_p^n \mu$ on $(p^{-n-1}, p^{-n}]$), and can be lifted upward from any child law $(R, z)$ by sampling $A \in \{0, \dots, p-1\}$ uniformly and independently, setting $R^* = pR + A$, placing $-z_j$ at positions $pj - A$, and $+1$ elsewhere (preserving shift-invariance and Haar marginals while recovering $(R, z)$ under $\mathscr D_p$).

**Proposition 2.5 (Universal Finite-Depth Limit).** *For every odd $m \ge 3$ and every prime $p \ge 2$, define the free-boundary depth-$k$ minimum cost over binary words $x \in \{0, 1\}^{\mathbb Z}$ by*
$$C_{m, p, k} := \min_{x \in \{0, 1\}^{\mathbb Z}} \sum_{n=0}^{k-1} \sum_{j=0}^{p^{k-n}-1} \left( (n \bmod 2) \oplus \bigoplus_{i=0}^{m-1} x_{p^n (j+i)} \right). \tag{2.6}$$
*Then*
$$\alpha_m(\{p\}) = 1 - \frac{2(p-1)}{p} \lim_{k\to\infty} \frac{C_{m, p, k}}{p^k}. \tag{2.7}$$

*Proof.*
- *(Upper bound on $\alpha_m(\{p\})$)* Let $\mu$ be any Haar-marked shift-invariant mother law with layer defect rates $q_n$. Conditioned on $p^k \mid R$, for each $0 \le n < k$ the layer-$n$ indices $p^n j$ ($0 \le j < p^{k-n}$) sweep over all $p^{k-n}$ residue classes of $R/p^n \bmod p^{k-n}$, so by shift-invariance the expected sum in (2.6) equals $\sum_{n=0}^{k-1} p^{k-n} q_n$. Since every realization of $x$ has cost at least $C_{m,p,k}$, we obtain $\sum_{n=0}^{k-1} p^{-n} q_n \ge C_{m,p,k}/p^k$. Applying the same inequality to $\mathscr D_p^{rk}\mu$ for every $r \ge 0$ and summing over $r$ yields
  $$\sum_{n=0}^{\infty} p^{-n} q_n = \sum_{r=0}^{\infty} p^{-rk} \sum_{n=0}^{k-1} p^{-n} q_{rk+n} \ge \frac{C_{m,p,k}}{p^k} \sum_{r=0}^{\infty} p^{-rk} = \frac{C_{m,p,k}}{p^k - 1}. \tag{2.8}$$
  Substituting (2.8) into (2.5) yields $\alpha_m(\{p\}) \le 1 - \frac{2(p-1)}{p}\frac{C_{m,p,k}}{p^k - 1}$ for every $k \ge 1$ (in particular, at $p = 2$ this is $1 - C_{m,2,k}/(2^k - 1)$).
  Thus $\alpha_m(\{p\}) \le 1 - \frac{2(p-1)}{p}\limsup_{k\to\infty} \frac{C_{m,p,k}}{p^k}$.
- *(Lower bound on $\alpha_m(\{p\})$)* Given an optimal word $x^*$ attaining $C_{m,p,k}$, restrict to the prefix $(x^*_0, \dots, x^*_{p^k - 1})$ and repeat it periodically with period $p^k$, pairing it with a uniform random phase $R \in \widehat{\mathbb Z}$ (so $z_j = (-1)^{x^*_{(R+j)\bmod p^k}}$). For each $0 \le n < k$, wrapping around the periodic boundary changes at most $m - 1$ factors in layer $n$, so the periodic word has layer-$n$ defect count at most $m - 1$ above the free-boundary contribution. At layer $n = k$, every $p^k$-decimated position sees the same bit $x^*_0$, so layers $n \ge k$ alternate between constant $+1$ and constant $-1$, contributing at most $p^{-k} / (1 - p^{-2})$ to $\sum_{n\ge 0} p^{-n} q_n$. Hence
  $$\sum_{n=0}^{\infty} p^{-n} q_n \le \frac{C_{m,p,k} + k(m-1)}{p^k} + \frac{p^{-k}}{1 - p^{-2}},$$
  yielding $\alpha_m(\{p\}) \ge 1 - \frac{2(p-1)}{p}\liminf_{k\to\infty} \frac{C_{m,p,k}}{p^k}$. Combining both bounds proves that the limit in (2.7) exists and equals the claimed value. $\square$

---

## 3. Proof of Theorem 2: Universal Odd-Order Single-Prime Theory

### 3.1 $\mathbb F_2[X]$ Parity-Check Divisibility and Exact Column Weights $\{a, h\}$

Write the sign bits $z_j = (-1)^{x_j}$ ($x_j \in \mathbb F_2$) and defect bits $f_0(j) = \sum_{i=0}^{m-1} x_{j+i} \in \mathbb F_2$. In terms of the shift operator $X$, $f_0 = P_m(X) x$, where $P_m(X) = \sum_{j=0}^{m-1} X^j \in \mathbb F_2[X]$. Under $\mathscr D_p$, the child defect bit satisfies $f_1(j) = 1 + (P_m(X^p) x)(pj)$.

**Lemma 3.1 ($\mathbb F_2[X]$ Divisibility Criterion; Lean: `dvd_oddSumPoly_comp_pow_iff`).** *For every odd $m \ge 3$ and every integer $p \ge 2$, $P_m(X) \mid P_m(X^p)$ in $\mathbb F_2[X]$ if and only if $\gcd(p, m) = 1$.*

*Proof.* In $\mathbb F_2[X]$, $(X+1)P_m(X) = X^m + 1$ and $(X^p + 1)P_m(X^p) = X^{mp} + 1$.
- ($\Leftarrow$) Suppose $\gcd(p, m) = 1$. Any common divisor $g$ of $P_m(X)$ and $X^p + 1$ divides both $X^m + 1$ and $X^p + 1$, hence by the Euclidean algorithm in $\mathbb F_2[X]$ (`dvd_X_pow_add_one_gcd`) divides $X^{\gcd(p, m)} + 1 = X + 1$. Because $m$ is odd, $P_m(1) = 1 \ne 0$ in $\mathbb F_2$, so $X + 1 \nmid P_m(X)$, forcing $g$ to be a unit. Since $P_m(X) \mid X^m + 1 \mid X^{mp} + 1 = (X^p + 1)P_m(X^p)$, coprimality gives $P_m(X) \mid P_m(X^p)$.
- ($\Rightarrow$) Suppose $d := \gcd(p, m) > 1$. Then $d$ is odd, $P_d(X) \mid P_m(X)$, and $P_d(X) \mid X^d + 1 \mid X^p + 1 \mid X^{jp} + 1$ for every $j \ge 0$. Summing over $0 \le j < m$ (odd) gives $P_d(X) \mid P_m(X^p) + 1$. If $P_m(X) \mid P_m(X^p)$, then $P_d(X) \mid P_m(X^p)$ as well, whence $P_d(X) \mid 1$, contradicting $\deg P_d = d - 1 \ge 2$. $\square$

When $\gcd(p, m) = 1$, the quotient polynomial
$$Q_{m, p}(X) := \frac{P_m(X^p)}{P_m(X)} = \frac{(1 + X) P_p(X^m)}{1 + X^p} \in \mathbb F_2[X]$$
has degree $D = (m - 1)(p - 1)$, and gives the exact layer-to-layer parity relation
$$f_{n+1}(j) \equiv 1 + \sum_{c \in \operatorname{supp}(Q_{m, p})} f_n(pj + c) \pmod 2. \tag{3.1}$$
For each residue class $r \bmod p$, define the **$r$-th column weight** $c_r := \#\{c \in \operatorname{supp}(Q_{m, p}) : c \equiv r \bmod p\}$, counting how many child windows $f_{n+1}(j)$ are flipped by a single fine defect at residue $r \bmod p$.

**Lemma 3.2 (Exact Column Weights $\{a, h\}$ and Maximum-Column Arithmetic Progression).** *Let $m \ge 3$ be odd, $p \ge 2$ be an integer (in particular, any prime $p$), and $\gcd(p, m) = 1$. Let $u \in \{1, \dots, m-1\}$ satisfy $pu \equiv 1 \pmod m$, set $a := \min(u, m - u)$, $h := \max(u, m - u) = m - a$, and $\varepsilon := +1$ if $u = a$ and $\varepsilon := -1$ otherwise, so $pa = m N + \varepsilon$ with $N := (pa - \varepsilon)/m \in \{1, \dots, p-1\}$. Then:*
1. *Each column weight $c_r$ belongs to $\{a, h\}$: precisely $N$ residue classes mod $p$ have weight $h$, and the remaining $p - N$ residue classes have weight $a$. In particular, the maximum column weight is $h$.*
2. *In every column, the support of $Q_{m,p}$ is a contiguous arithmetic progression of step $p$ whose top index is the larger numerator endpoint minus $p$. The set $A$ of top indices of the $N$ columns of weight $h$ is an arithmetic progression of length $N$ and common difference $m$, satisfying $\gcd(m, h) = 1$ and*
   $$\operatorname{diam}(A) = m(N - 1) = pa - \varepsilon - m < pa \le ph. \tag{3.2}$$

*Proof.* Expand the numerator of $Q_{m,p}(X) = \frac{(1+X)P_p(X^m)}{1+X^p}$ as
$$(1+X)P_p(X^m) = \sum_{t=0}^{p-1} (X^{mt} + X^{mt+1}).$$
Because $\gcd(m, p) = 1$, the $p$ exponents $mt$ ($0 \le t < p$) form a complete residue system mod $p$, as do the $p$ exponents $mt' + 1$ ($0 \le t' < p$). Hence every residue class $r \bmod p$ contains exactly two numerator terms $X^{mt}$ and $X^{mt'+1}$, where $m(t' - t) \equiv -1 \pmod p$.

Let $k \in \{1, \dots, p-1\}$ be the unique residue with $mk \equiv -1 \pmod p$, so $t' \equiv t + k \pmod p$. From $pa = mN + \varepsilon$ ($\varepsilon = \pm 1$), we see $mN \equiv -\varepsilon \pmod p$, hence
$$k = \begin{cases} N, & \varepsilon = +1,\\ p - N, & \varepsilon = -1. \end{cases}$$
Dividing $(X^M + X^L)$ ($L < M$, $M \equiv L \pmod p$) by $1 + X^p$ yields $\sum_{s=0}^{(M-L)/p - 1} X^{L + sp}$, a contiguous step-$p$ progression of weight $(M - L)/p$ with top index $M - p$. Evaluating $(M - L)/p$ for the two cases of $t' = (t + k) \bmod p$:
- *Case $\varepsilon = +1$ ($k = N$, $mN + 1 = pa$):*
  - If $0 \le t < p - N$, then $t' = t + N$, so $mt' + 1 - mt = mN + 1 = pa$, giving column weight $a$ (on $p - N$ classes).
  - If $p - N \le t \le p - 1$, then $t' = t + N - p$ wraps around, so $mt - (mt' + 1) = mp - (mN + 1) = p(m - a) = ph$, giving column weight $h$ (on $N$ classes), with top index $mt - p = m(t) - p$.
- *Case $\varepsilon = -1$ ($k = p - N$, $m(p-N) + 1 = ph$):*
  - If $0 \le t < N$, then $t' = t + p - N$, so $mt' + 1 - mt = m(p - N) + 1 = ph$, giving column weight $h$ (on $N$ classes), with top index $mt' + 1 - p = m(t + p - N) + 1 - p$.
  - If $N \le t \le p - 1$, then $t' = t - N$, so $mt - (mt' + 1) = mN - 1 = pa$, giving column weight $a$ (on $p - N$ classes).

In both cases, the column weights are $\{a, h\}$, exactly $N$ classes achieve weight $h$, and their top indices $A$ step by $m$ across $N$ consecutive values of $t$. Thus $\operatorname{diam}(A) = m(N - 1) = (pa - \varepsilon) - m$. Since $m \ge 3$ and $\varepsilon \in \{\pm 1\}$, we have $\varepsilon + m \ge 2 > 0$, whence $\operatorname{diam}(A) < pa \le ph$. Finally $\gcd(m, h) = \gcd(m, m - a) = \gcd(m, a) = 1$ since $pa \equiv \pm 1 \pmod m$.

*(Sanity check: at $(m, p) = (5, 11)$, $u = a = 1$, $h = 4$, $\varepsilon = +1$, $N = 2$, and the column weights of $Q_{5,11}$ mod $11$ are $(1, 4, 1, 1, 1, 1, 4, 1, 1, 1, 1) \in \{1, 4\} = \{a, h\}$, verified in Script A.3.)* $\square$

### 3.2 Dual-Weight Upper Bound, Equality Criterion, and Short-Brick Deficit

Since every fine defect $f_n(pj + c) = 1$ flips at most $h = h(m, p)$ child sites $f_{n+1}(j)$ in (3.1), replacing XOR by ordinary integer summation and averaging over $p \mid R$ gives the fundamental linear covering inequality
$$h p q_n + q_{n+1} \ge 1 \qquad (\forall n \ge 0). \tag{3.3}$$

**Lemma 3.3 (Universal Bound and Exact Equality Criterion; Lean: `single_prime_amplitude_le`).** *Let $m \ge 3$ be odd and let $p$ be a prime with $\gcd(p, m) = 1$, with $a, h, N$ as in Lemma 3.2. Then $\alpha_m(\{p\}) \le (ph - 1)/(ph + 1)$, with equality if and only if $N \ge h$.*

*Proof.*
1. *(Upper bound)* Define the positive dual weights $w_n := p^{-(n+1)} \frac{1 - (-1/h)^{n+1}}{h+1} > 0$ ($n \ge 0$). Direct algebra (`dualWeight_zero`, `dualWeight_rec`) gives $h p w_0 = 1$ and $h p w_{n+1} + w_n = p^{-(n+1)}$, whence (`weighted_cover_partial_sum`)
   $$\sum_{n=0}^{M} p^{-n} q_n = \sum_{n=0}^{M} w_n (h p q_n + q_{n+1}) - w_M q_{M+1}.$$
   Since $h p q_n + q_{n+1} \ge 1$, $w_M q_{M+1} \to 0$, and $\sum_{n=0}^{\infty} w_n = \frac{p}{(p-1)(ph+1)}$ (`tsum_dualWeight`), letting $M \to \infty$ gives $\sum_{n\ge 0} p^{-n} q_n \ge \frac{p}{(p-1)(ph+1)}$. Substituting into (2.5) yields (1.4).
2. *(Sufficiency of $N \ge h$)* We first build a finite-height tower of height $M$ achieving equality in (3.3) on layers $0, 1, \dots, M - 1$. Suppose a periodic coarse defect word $g$ has every run of $0$'s of length divisible by $h$. Partition each zero-run into bricks of length $h$; let the consecutive brick starting indices (reading periodically across any intervening coarse $1$'s) be $\dots < j_i < j_{i+1} < \dots$. Placing a single fine defect at $x_i := p j_i + a_i$ ($a_i \in A$, corresponding to a maximal column of weight $h$) flips precisely the $h$ coarse positions $j_i, j_i + 1, \dots, j_i + h - 1$ and no other coarse sites (since the column support is contiguous of step $p$ with top index $a_i$, covering $j_i + r$ for $r = 0, \dots, h-1$ via $p(j_i + r) + (a_i - pr) = pj_i + a_i$). Because $j_{i+1} - j_i \ge h$, we have
   $$x_{i+1} - x_i = p(j_{i+1} - j_i) + (a_{i+1} - a_i) \ge ph - \operatorname{diam}(A) > 0,$$
   so the fine defect positions are strictly increasing and distinct. To guarantee that the resulting fine defect word again has every zero-run length $(x_{i+1} - x_i - 1)$ divisible by $h$, it suffices to choose $a_i \in A$ brick-by-brick so that
   $$x_{i+1} - x_i \equiv 1 \pmod h \iff a_{i+1} - a_i \equiv 1 - p(j_{i+1} - j_i) \pmod h. \tag{3.4}$$
   Because $A$ is an arithmetic progression of length $N \ge h$ and common difference $m$ with $\gcd(m, h) = 1$, $A$ covers every residue class modulo $h$, so (3.4) always admits a solution $a_{i+1} \in A$. After repeating the period of $g$ at most $h$ times, the cumulative residue shift modulo $h$ returns to its starting value, closing a periodic fine defect word whose every zero-run is divisible by $h$ and which achieves exact equality $hp q_{\rm fine} + q_{\rm coarse} = 1$.

   Starting from the all-zero top word (which is $h$-periodic) and lifting downward $M$ times produces a periodic fine defect word $f^{(M)}$; lifting $f^{(M)}$ uniformly to its $2^{m-1}$ bi-infinite sign preimages via the recurrence $x_{j+m-1} = f^{(M)}(j) \oplus \bigoplus_{i=0}^{m-2} x_{j+i}$ and pairing with a uniform Haar phase yields a mother law $\mu^{(M)}$ satisfying $h p q_n^{(M)} + q_{n+1}^{(M)} = 1$ for all $0 \le n < M$, with $q_M^{(M)} = 0$. Passing to a weak* cluster point $\mu$ of $\{\mu^{(M)}\}_{M \ge 1}$ in the compact space of Haar-marked shift-invariant laws gives a mother law satisfying $h p q_n + q_{n+1} = 1$ for **all** $n \ge 0$. Since $q_n \in [0, 1]$ is bounded and $hp > 1$, the unique bounded solution to $q_n = (1 - q_{n+1})/(ph)$ is the constant sequence $q_n \equiv 1/(ph + 1)$, attaining equality in (1.4).
3. *(Necessity of $N \ge h$)* Proved quantitatively by Lemma 3.4 below. $\square$

**Lemma 3.4 (Pullback Window Accounting and Quantitative Short-Brick Deficit; Lean: `sporadic_short_brick_deficit`).** *Let $m \ge 3$ be odd and let $p$ be a prime with $\gcd(p, m) = 1$ and $N < h$. Then (1.5) holds, with strictly positive deficit.*

*Proof.* Set $K := ph$ and define the nonnegative layer-$n$ slack $\sigma_n := K q_n + q_{n+1} - 1 \ge 0$. For each fine site $y$ at layer $n$, let $c(y) \in \{a, h\}$ be its column weight mod $p$, and define the **short-column deficit** $M_n(y) := (h - c(y)) f_n(y) \ge 0$; for each coarse site $j$ at layer $n+1$, let $S_n(j) := \sum_{c \in \operatorname{supp}(Q_{m,p})} f_n(pj + c)$ be its integer coverage count and define the **over-coverage slack** $G_{n+1}(j) := S_n(j) - (1 - f_{n+1}(j)) \ge 0$ (nonnegative because $S_n(j) \equiv 1 - f_{n+1}(j) \pmod 2$). Averaging over $p \mid R$ gives $\mathbb E[\sum_{r=0}^{p-1} M_n(r) + G_{n+1}(0) \mid p \mid R] = K q_n + q_{n+1} - 1 = \sigma_n$, so each coarse site $j$ together with its $p$ fine sites pays expected slack $\sigma_n$.

Let $L \le N$ be the maximum length of a cyclic arc of step $+1$ in $A \bmod h$. Since $N < h$ and $a = \min(u, m - u) \le (m - 1)/2$, we have $pa - \varepsilon \le p(m - 1)/2 + 1 < pm$ (for every odd $m \ge 3$ and prime $p \ge 2$), whence $N = (pa - \varepsilon)/m < p$, i.e. $N \le p - 1$. Since $h = m - a \ge (m+1)/2 \ge 2$, we have
$$W := Lh + 1 \le Nh + 1 \le (p-1)h + 1 < ph = K,$$
so $1 - W/K > 0$. Also $B := W + 2(h-1) + \lfloor(m-1)(1 - p^{-2})\rfloor \ge W$.

Now condition on $p^2 \mid R$ and inspect the window $J := [0, W - 1]$ of $W = Lh + 1$ consecutive sites on layer $2$, padded by $h - 1$ sites on each side to $J^+ = [u, v] := [-(h-1), W + h - 2]$ of length $F_0 := W + 2(h - 1)$. Pulling $J^+$ back along $Q_{m,p}$ (degree $D = (m-1)(p-1)$):
- Edge 1 (between layers 1 and 2) inspects coarse indices $j \in J^+ = [u, v]$ and all layer-1 fine sites influencing $J^+$, which lie in $[pu, pv + D]$. Writing each such fine site as $pj + r$ ($0 \le r < p$) requires coarse indices $j \in [u, v + \lfloor D/p \rfloor]$, of length $F_0 + \lfloor D/p \rfloor \le F_0 + \lfloor D(p+1)/p^2 \rfloor = B$.
- Edge 0 (between layers 0 and 1) inspects layer-1 coarse sites in $[pu, pv + D]$ together with all layer-0 fine sites influencing them, which lie in $[p^2 u, p^2 v + D(p+1)]$. Writing each layer-0 site as $py' + r_0$ ($0 \le r_0 < p$) requires layer-1 indices $y' \in [pu, pv + D + \lfloor D/p \rfloor]$. Writing $y' = pj + r$ ($0 \le r < p$) gives $u \le j \le v + \lfloor(D + \lfloor D/p \rfloor - r)/p\rfloor \le v + \lfloor D(p+1)/p^2 \rfloor$, so every residue class $r \bmod p$ of $y'$ appears at most $F_0 + \lfloor D(p+1)/p^2 \rfloor = F_0 + \lfloor (m-1)(1 - p^{-2}) \rfloor = B$ times.

Suppose that on a realization (conditioned on $p^2 \mid R$), layer 2 has $f_2(j) = 0$ for all $j \in J = [0, W - 1]$ **and** all local edge-0 and edge-1 slacks ($M$ and $G$) vanish throughout the pullback windows above. Because $G = M = 0$ on $J^+$, every site in $J$ is covered by **exactly one** length-$h$ brick from a maximal-column defect $x_i = p j_i + a_i$ ($a_i \in A$) on layer 1, and every such brick touching $J$ lies completely inside $J^+$. Since $|J| = Lh + 1$, at least $L + 1$ consecutive bricks $j_0, j_1, \dots, j_L$ with $j_{i+1} = j_i + h$ are forced. No other layer-1 defect can lie between $x_i$ and $x_{i+1}$: any extra defect $x' = p j' + a' \in (x_i, x_{i+1})$ ($a' \in A$) would be a maximal-column defect covering the length-$h$ brick $[j', j' + h - 1]$. From $p j_i + a_i < p j' + a' < p j_{i+1} + a_{i+1}$ and $|a' - a_i|, |a_{i+1} - a'| \le \operatorname{diam}(A) < ph$, we obtain $p(j' - j_i) > -ph$ and $p(j_{i+1} - j') > -ph$, i.e. $j_i - h < j' < j_{i+1} + h$. Hence $j' + h - 1 \ge j_i$ and $j' \le j_{i+1} + h - 1$, so the brick $[j', j' + h - 1]$ necessarily intersects the union $[j_i, j_{i+1} + h - 1] = [j_i, j_i + h - 1] \cup [j_{i+1}, j_{i+1} + h - 1]$ of the two already-covered bricks, violating $G = 0$. Therefore $x_0 < x_1 < \dots < x_L$ are **consecutive** layer-1 defects. Because $M = G = 0$ on edge 0 across $[x_0, x_L]$, the zero-runs $(x_{i+1} - x_i - 1)$ on layer 1 must each be divisible by $h$, forcing $a_{i+1} - a_i \equiv 1 - ph \equiv 1 \pmod h$ for $0 \le i < L$. This exhibits an arc of length $L + 1$ with step $+1$ in $A \bmod h$, contradicting the definition of $L$.

Consequently, on every realization under $p^2 \mid R$, either $f_2(j) = 1$ for some $j \in J$ or the sum of local edge-0 and edge-1 slacks on the pullback windows is at least $1$. For each residue class $r \in \{0, \dots, p-1\}$ on edge 0, let $\tau_r := \mathbb E[\sum_{r_0=0}^{p-1} M_0(p(pj+r)+r_0) + G_1(pj+r) \mid p^2 \mid R] \ge 0$ (independent of $j$ by $p^2$-shift invariance under $p^2 \mid R$). Although individual classes $\tau_r$ may differ under $p^2 \mid R$, averaging over the uniform residue $R/p \bmod p$ gives $\frac{1}{p}\sum_{r=0}^{p-1} \tau_r = \mathbb E[\sum_{r_0=0}^{p-1} M_0(r_0) + G_1(0) \mid p \mid R] = \sigma_0$, so $\sum_{r=0}^{p-1} \tau_r = p\sigma_0$. Since each residue class $r \bmod p$ on edge 0 is visited at most $B$ times in the pullback window (and $\tau_r \ge 0$), the expected edge-0 pullback slack is at most $B \sum_{r=0}^{p-1} \tau_r = B p\sigma_0$; similarly, on edge 1 each layer-2 coarse site (visited at most $B$ times) has conditional expectation $\sigma_1$ under $p^2 \mid R$ (which is $p \mid (R/p)$ on layer 1), contributing at most $B\sigma_1$. Taking expectations under $p^2 \mid R$ therefore yields
$$1 - W q_2 \le B(p\sigma_0 + \sigma_1). \tag{3.5}$$
Combining (3.5) with $K q_2 \le 1 + \sigma_2$ gives $B(p\sigma_0 + \sigma_1) + (W/K)\sigma_2 \ge 1 - W/K$. Multiplying by $w_1 / B$ (where $w_1 = (h-1)/(p^2 h^2)$) and checking the three dual inequalities $(w_1/B) B p = \frac{h-1}{ph^2} \le \frac{1}{ph} = w_0$, $(w_1/B) B = w_1$, and $(w_1/B)(W/K) \le w_2 = \frac{h^2 - h + 1}{p^3 h^3}$ (which holds because $(h-1)W \le (h^2 - h + 1)B$ since $W \le B$ and $h \ge 2$; formally verified in Lean as `sporadic_short_brick_deficit`) adds at least $(1 - W/K)\frac{h-1}{p^2 h^2 B}$ to $\sum_{n=0}^{\infty} w_n(Kq_n + q_{n+1})$, yielding (1.5). $\square$

### 3.3 Sporadic Ceiling, Branches, and CRT Non-Uniformity

**Lemma 3.5 (Sporadic Ceiling and CRT Non-Uniformity; Lean: `sporadic_odd_prime_bound`, `sporadic_classification_m3_to_m11`).** *Part (4) of Theorem 2 holds, and Table 1 lists every divisible and coprime sporadic prime for $m \in \{3, 5, 7, 9, 11\}$.*

*Proof.* For $p = 2$ and any odd $m \ge 5$, $2 \le m(m-3)+1$ holds directly. For any odd prime $p$ coprime to $m$ with $N < h$, reducing $pa = mN \pm 1$ modulo $2$ gives $a \equiv N + 1 \pmod 2$, i.e. $N \equiv m - a = h \pmod 2$. Hence $N < h$ forces $N \le h - 2 = m - a - 2$, so
$$pa \le m(m - a - 2) + 1 \implies p \le \frac{m(m - a - 2) + 1}{a} \le m(m - 3) + 1.$$
Whenever $p = m(m-3)+1$ is prime, $p \equiv 1 \pmod m$, so $u = a = 1$, $h = m - 1$, $\varepsilon = +1$, and $N = (p-1)/m = m - 3 < m - 1 = h$, confirming it is sporadic. For all primes $p > m(m-3)+1$ (and $p \ge 5$ at $m=3$), $N \ge h$ holds automatically; the unordered residue pairs $\{u, m - u\} \subset (\mathbb Z/m\mathbb Z)^\times$ are in bijection with the $\varphi(m)/2$ distinct values of $h = \max(u, m-u)$, and Dirichlet's theorem on primes in arithmetic progressions guarantees that each residue pair $\pm u^{-1} \bmod m$ contains infinitely many primes.

For CRT non-uniformity, fix any $J \ge 1$. Inductively pick distinct odd primes $q_{j, \pm}$ for $0 \le j < J$ together with residues $r_{j, \pm}$ such that $r_{j,\pm}^2 - (2j+3)r_{j,\pm} \pm 1 \equiv 0 \pmod{q_{j,\pm}}$: given all previously chosen primes with product $M_0$, evaluate $m_0^2 - (2j+3)m_0 \pm 1$ at a large even multiple $m_0$ of $M_0$; the value is odd, $> 1$, and $\equiv \pm 1 \pmod{q}$ for every old prime $q \mid M_0$, so it has a fresh odd prime divisor $q_{j,\pm}$. Combining all $2J$ congruences with $m \equiv 1 \pmod 2$ via the Chinese Remainder Theorem yields an arithmetic progression of odd integers $m$ for which all $2J$ candidates $m^2 - (2j+3)m \pm 1$ exceed their assigned prime factors and are composite, while every $a \ge 2$ candidate satisfies $p \le (m(m-4)+1)/2 < m^2/2$. $\square$

**Table 1.** Complete classification of divisible and coprime sporadic primes for odd $m \in \{3, 5, 7, 9, 11\}$ (the coprime sporadic 4-tuples $(p, u, h, N)$ are verified in Lean as `sporadic_classification_m3_to_m11` and in Script A.3; the divisible primes $p \mid m$ and regular branches $F_h(p)$ follow directly from Lemmas 3.1 and 3.5).

| Odd $m$ | Divisible $p \mid m$ | All coprime sporadic primes $(p, u, h, N)$ ($N < h$) | Max sporadic $p$ | Regular branches ($F_h(p) := \frac{hp-1}{hp+1}$) |
|---:|:---|:---|---:|:---|
| $3$ | $3$ | $(2, 2, 2, 1)$ | $2$ | $\pm 1 \mapsto F_2$ |
| $5$ | $5$ | $(2,3,3,1),\ (3,2,3,1),\ (11,1,4,2)$ | $11$ | $\pm 1 \mapsto F_4,\ \pm 2 \mapsto F_3$ |
| $7$ | $7$ | $(2,4,4,1),\ (3,5,5,1),\ (5,3,4,2),\ (11,2,5,3),\ (13,6,6,2),\ (29,1,6,4)$ | $29$ | $\pm 1 \mapsto F_6,\ \pm 3 \mapsto F_5,\ \pm 2 \mapsto F_4$ |
| $9$ | $3$ | $(2,5,5,1),\ (5,2,7,1),\ (7,4,5,3),\ (13,7,7,3),\ (17,8,8,2),\ (19,1,8,2),\ (23,2,7,5),\ (37,1,8,4),\ (53,8,8,6)$ | $53$ | $\pm 1 \mapsto F_8,\ \pm 4 \mapsto F_7,\ \pm 2 \mapsto F_5$ |
| $11$ | $11$ | $(2,6,6,1),\ (3,4,7,1),\ (5,9,9,1),\ (7,8,8,2),\ (17,2,9,3),\ (23,1,10,2),\ (43,10,10,4),\ (67,1,10,6),\ (89,1,10,8)$ | $89$ | $\pm 1 \mapsto F_{10},\ \pm 5 \mapsto F_9,\ \pm 4 \mapsto F_8,\ \pm 3 \mapsto F_7,\ \pm 2 \mapsto F_6$ |

---

## 4. Proof of Theorem 3: Order $m = 3$ All-Depth Dyadic Theory and $p = 3$

For $m = 3$, Theorem 2 immediately determines $\alpha_3(\{p\}) = \frac{2p-1}{2p+1}$ for every prime $p \ge 5$ (since $h(3, p) = 2$ and $N(3, p) = (p \mp 1)/3 \ge 2$). We now resolve the two exceptional primes $p = 2$ and $p = 3$.

### 4.1 Exact All-Depth Dyadic Theory ($\alpha_3(\{2\}) = 4/7$)

For $m = 3, p = 2$, $Q_{3, 2}(X) = 1 + X + X^2$, so the defect bits satisfy
$$f_{n+1}(j) \equiv 1 \oplus f_n(2j) \oplus f_n(2j+1) \oplus f_n(2j+2) \pmod 2. \tag{4.1}$$
Given any realization of a Haar-marked mother law $\mu$ conditioned on $2^k \mid R$, consider the depth-$k$ half-open dyadic block consisting of the defect bits $f_r(j)$ for $0 \le r < k$ and $0 \le j < 2^{k-r}$. Its **actual block cost** is
$$H_k := \sum_{r=0}^{k-1} \sum_{j=0}^{2^{k-r}-1} f_r(j),$$
whose conditional expectation satisfies the exact identity (with **no** extra constant multiplier at general $k$)
$$\frac{\mathbb E_\mu[H_k \mid 2^k \mid R]}{2^k} = \sum_{r=0}^{k-1} 2^{-r} p_r. \tag{4.2}$$
Encode the left boundary vector $(f_0(0), f_1(0), \dots, f_{k-1}(0))$ as the $k$-bit integer $x = \sum_{r=0}^{k-1} 2^r f_r(0) \in \{0, \dots, 2^k - 1\}$, the right boundary vector $(f_0(2^k), f_1(2^{k-1}), \dots, f_{k-1}(2))$ as $y = \sum_{r=0}^{k-1} 2^r f_r(2^{k-r}) \in \{0, \dots, 2^k - 1\}$, and the top bit $f_k(0)$ as $t \in \{0, 1\}$. Splitting a depth-$(k+1)$ block at its midpoint into two depth-$k$ subblocks with boundary data $(a, \ell, i)$ and $(b, i, h)$ (where $x = 2^k a + \ell$, $y = 2^k c + h$, and (4.1) at layer $k$ forces $b = 1 \oplus t \oplus a \oplus c$) yields the exact additive decomposition of actual block costs:
$$H_{k+1} = a + b + H_k^{\rm left} + H_k^{\rm right}. \tag{4.3}$$
*(Note that $H_k$ can strictly exceed the minimum cost $C_k(t, x, y)$ for the same boundary state: for example, the constant word $z \equiv -1$ has $(p_0, p_1, p_2) = (1, 0, 1)$ and actual cost $H_3 = 10$, whereas $C_3(0, 5, 5) = 4$.)*

Define the **minimum depth-$k$ block cost** $C_k(t, x, y)$ recursively by $C_0(t, 0, 0) = 0$ and
$$C_{k+1}(t, 2^k a + \ell, 2^k c + h) = a + b + \min_{0 \le i < 2^k} \bigl(C_k(a, \ell, i) + C_k(b, i, h)\bigr), \qquad b := 1 \oplus t \oplus a \oplus c. \tag{4.4}$$
By induction from (4.3)–(4.4), every valid realization obeys $H_k \ge C_k(t, x, y)$. Conversely, every valid depth-$k$ derivation tree attaining $C_k(t, x, y)$ determines the $2^k + 1$ bottom-layer defect bits $(f_0(0), \dots, f_0(2^k))$ recursively via (4.1) (starting from $f_0(0) = x \bmod 2$ and $f_0(2^k) = y \bmod 2$); whenever $x = y$, tiling the $2^k$-bit period $(f_0(0), \dots, f_0(2^k - 1))$ periodically produces a bi-infinite defect word matching all boundary bits $x = y$ at every layer $r < k$ and constant $f_k \equiv t$ at layer $k$, which lifts uniformly via the two-sided $P_3(X)$ recurrence $x_{j+2} = x_j \oplus x_{j+1} \oplus f_0(j)$ to $4$ bi-infinite sign words.

*Proof of Theorem 3(2)–(3) and $\alpha_3(\{2\}) = 4/7$.* Define the two $3 \times 16$ integer potential tables $U^{(7)}, U^{(21)}$ and the 8-state envelopes $\mathrm{lo}, \mathrm{hi}$:

| Phase $s$ | $U^{(7)}_s[0..15]$ | $\mathrm{lo}_s[0..7]$ | $\mathrm{hi}_s[0..7]$ |
|---:|:---|:---|:---|
| $0$ | $(8, 1, 7, 0, 6, -1, 1, 1, 5, 5, 5, -2, 0, -3, -2, -2)$ | $(0, 0, 0, 0, 0, 0, 0, 0)$ | $(2, 2, 2, 2, 2, 2, 2, 2)$ |
| $1$ | $(-1, 0, 3, 1, -1, -1, 5, 4, -1, 0, 1, -1, -7, -7, -2, -3)$ | $(1, 0, -1, 1, -2, -2, -3, -2)$ | $(10, 9, 8, 3, 7, 7, 2, 0)$ |
| $2$ | $(0, -2, 3, -2, 0, 0, 9, 5, 0, -2, 3, -2, 0, 0, 9, 5)$ | $(0, 2, -3, 2, 0, 0, -9, -5)$ | $(9, 11, 6, 7, 9, 9, 0, 0)$ |

| Phase $s$ | $U^{(21)}_s[0..15]$ |
|---:|:---|
| $0$ | $(7, -14, 12, -9, 15, -6, -17, -38, -6, -6, -3, -24, 0, -21, -17, -38)$ |
| $1$ | $(17, 12, 0, 11, 15, 12, 9, 12, 17, 12, 3, 14, 3, 0, 3, 6)$ |
| $2$ | $(-15, -6, 0, 0, -15, -9, 12, 6, -15, -6, 0, 0, -15, -9, 26, 20)$ |

For $w \in \{7, 21\}$, define the 3-phase transfer operator $F_s$ on tables $q : \{0,1\} \times \{0, \dots, 7\}^2 \to \mathbb Z$ by taking the minimum over **all** legal preimages $(a, b, c, \ell, i, h) \in \{0,1\}^3 \times \{0,\dots,7\}^3$ mapping to a given compressed output $(t', \bar x', \bar y')$:
$$(F_s q)(t', \bar x', \bar y') := \min_{\substack{1 \oplus a \oplus b \oplus c = t' \\ \lfloor(8a+\ell)/2\rfloor = \bar x' \\ \lfloor(8c+h)/2\rfloor = \bar y'}} \Bigl(w(a+b) + q(a, \ell, i) + q(b, i, h) + U^{(w)}_s[8a+\ell] - U^{(w)}_s[8c+h]\Bigr). \tag{4.5}$$
Set $B(v) := w C_3(v) - \frac{24w}{7}$, $q_0 := \min(B, F_2 F_1 F_0 B)$, $q_1 := F_0 q_0$, and $q_2 := F_1 q_1$. Finite verification (Script A.1 for both $w \in \{7, 21\}$; in Lean, the private helper `dyadic_potential_lower` certifies the $w = 7$ all-depth lower bound while `dyadic_w21_slack_dvd_seven` certifies all 128 base and $3 \times 4096$ local $w = 21$ slacks) confirms $F_2 q_2 \ge q_0$ pointwise on all 128 states. Define the cumulative endpoint potential $\Phi_3(x) := 0$ and $\Phi_{k+1}(x) := \Phi_k(x \bmod 2^k) + U^{(w)}_{(k-3)\bmod 3}[\lfloor x/2^{k-3} \rfloor]$ for $k \ge 3$.

1. *(Actual-block residual and exact $7 \mid J_k$ divisibility)* For $w = 21$ and any valid depth-$k$ block derivation ($k \ge 3$) with actual cost $H_k$ and boundary state $(t, x, y)$, define the **actual-block residual**
   $$J_k := 21 H_k - 9 \cdot 2^k + \Phi_k(x) - \Phi_k(y) - q_{(k-3)\bmod 3}\!\left(t,\, \lfloor x / 2^{k-3} \rfloor,\, \lfloor y / 2^{k-3} \rfloor\right). \tag{4.6}$$
   At $k = 3$, $\Phi_3 \equiv 0$, so
   $$J_3 = 21(H_3 - C_3(t, x, y)) + \bigl(21 C_3(t, x, y) - 72 - q_0(t, x, y)\bigr).$$
   For $k \ge 3$, merging a left subblock $(a, \ell, i)$ and right subblock $(b, i, h)$ cancels the midpoint potential $\Phi_k(i)$ in (4.3) and yields the exact identity
   $$J_{k+1} = J_k^{\rm left} + J_k^{\rm right} + \Delta_s(a, b, c, \bar\ell, \bar i, \bar h), \tag{4.7}$$
   where $s = (k - 3) \bmod 3$ and the local transition slack is
   $$\Delta_s := 21(a+b) + q_s(a, \bar\ell, \bar i) + q_s(b, \bar i, \bar h) + U^{(21)}_s[8a+\bar\ell] - U^{(21)}_s[8c+\bar h] - q_{(s+1)\bmod 3}\!\left(t, \lfloor(8a+\bar\ell)/2\rfloor, \lfloor(8c+\bar h)/2\rfloor\right).$$
   Direct kernel verification (`dyadic_w21_slack_dvd_seven`, Script A.1) certifies that every one of the 128 base slacks $21 C_3 - 72 - q_0$ and every one of the $3 \times 4096$ local transition slacks $\Delta_s$ is a **nonnegative multiple of $7$**. Since $21(H_3 - C_3) \ge 0$ is also a multiple of $7$, induction on $k \ge 3$ proves that $J_k \ge 0$ and $7 \mid J_k$ for **every** valid derivation at every depth $k \ge 3$. Thus $e_k := J_k/7 \in \mathbb Z_{\ge 0}$ satisfies $e_{k+1} = e_k^{\rm left} + e_k^{\rm right} + \ell_k$ with $\ell_k := \Delta_s/7 \in \mathbb Z_{\ge 0}$.
2. *(Exact all-depth lower bounds for $w = 7$)* The same induction with $w = 7$ yields
   $$7 C_k(t, x, y) - 3\cdot 2^k + \Phi_k(x) - \Phi_k(y) \ge q_{(k-3)\bmod 3}\!\left(t,\, \lfloor x/2^{k-3} \rfloor,\, \lfloor y/2^{k-3} \rfloor\right).$$
   - On the diagonal $x = y$, $\Phi_k(x) - \Phi_k(x) = 0$ and $\min_i q_s(1, i, i) = (-3, -6, -5)_s$, which rounds up modulo $7$ in all three phases to $C_k(1, i, i) \ge \lfloor (3\cdot 2^k - 3)/7 \rfloor$ (`dyadic_diag_lower_ge3`).
   - Globally, envelope induction (`phi7_bounds`, Script A.1) proves $\mathrm{lo}_s[\lfloor x/2^{k-3}\rfloor] \le \Phi_k(x) \le \mathrm{hi}_s[\lfloor x/2^{k-3}\rfloor] + 7\lfloor (k-3)/3 \rfloor$, and $\min_{t,\ell,h}(q_s(t,\ell,h) + \mathrm{lo}_s[h] - \mathrm{hi}_s[\ell]) = (-12, -15, -14)_s$, which rounds up modulo $7$ in all three phases to $C_k(t, x, y) \ge d_k - \lfloor k/3 \rfloor$ (`dyadic_global_lower_ge3`).
3. *(Matching all-depth upper bounds via $8^m$ scaling)* Set $W_m := (3\cdot 8^m - 3)/7$, which satisfies $W_0 = 0$, $W_1 = 3$, $W_{m+1} = 8 W_m + 3$, and $W_{m+1} = 3\cdot 8^m + W_m$. Define the normalized depth-6 tables $A_0(t, \ell, h) := C_6(t, 8\ell, 8h) - 27$ and $E_0(t, \ell, h) := C_6(t, 8\ell, 8h + 3) - 25$. Applying 3 steps of (4.4) with $A_{j+1} = \mathrm{step}(A_j, A_j)$ (ordinary blocks) and $E_{j+1} = \mathrm{step}(A_j, E_j)$ (special right-end blocks) yields $A_3(t, 8\ell, 8h) = A_0(t, \ell, h) + 3$ and $E_3(t, 8\ell, 8h + 3) = E_0(t, \ell, h) + 2$ identically across all 128 states (the explicit 3-step witness trees `witA3`, `witE3` certify the upper-bound inequalities $A_3(t, 8\ell, 8h) \le A_0(t, \ell, h) + 3$ and $E_3(t, 8\ell, 8h + 3) \le E_0(t, \ell, h) + 2$ in Lean, and Script A.1 additionally verifies exact equality after minimization across all 128 states). Scaling every intermediate midpoint code by $8^m$ keeps the special right-endpoint offset $W_m$ solely on the **rightmost leaf** of the merge tree (since $A_k$ merges with $A_k$ everywhere except the rightmost edge $A_k + E_k$, shifting the right endpoint from $8^{m} h + W_m$ to $8^{m+1} h + 8 W_m + 3 = 8^{m+1} h + W_{m+1}$). Induction on $m \ge 1$ (`dyadic_AE_upper`) therefore gives
   $$C_{3(m+1)}(t, 8^m \ell, 8^m h) \le A_0(t, \ell, h) + W_{m+1}, \qquad C_{3(m+1)}(t, 8^m \ell, 8^m h + W_m) \le E_0(t, \ell, h) + W_{m+1} - (m + 1).$$
   Evaluating at $A_0(1, 0, 0) = 0$ and $E_0(1, 0, 1) = 0$ closes $k \equiv 0 \pmod 3$; applying one merge step (with midpoint $i = 5$ on $E_1$, giving $A_1(1,0,0) = E_1(1,0,3) = 0$) closes $k \equiv 1 \pmod 3$; and applying two merge steps (giving $A_2(1,0,0) = E_2(1,0,5) = 1$) closes $k \equiv 2 \pmod 3$ (`dyadic_diag_exact`, `dyadic_global_min_exact`), covering all $k \ge 6$. Direct finite verification for the five base depths $k = 1, 2, 3, 4, 5$—giving $(d_k, m_k) = (0, 0), (1, 1), (3, 2), (6, 5), (13, 12)$, checked in both Lean and Script A.1—completes (1.8)–(1.9) for every $k \ge 1$.
4. *(Derivation of $\alpha_3(\{2\}) = 4/7$ and sharp 3-layer constant $4/3$)* By (4.2) and $H_k \ge C_k \ge m_k$, we have $\sum_{r<k} 2^{-r} p_r \ge m_k / 2^k \to 3/7$ (`dyadic_cost_rate_tendsto`), whence $\alpha_3(\{2\}) \le 1 - 3/7 = 4/7$. Conversely, periodically tiling the optimal diagonal block attaining $C_k(1, 0, 0) = d_k$ gives $f_k \equiv 1$ and alternating $0/1$ layers thereafter, achieving cost $(d_k + 4/3)/2^k \to 3/7$, proving $\alpha_3(\{2\}) = 4/7$. Finally, at $k = 3$, checking all 128 states verifies $3 C_3(t, \ell, h) + v(\ell) - v(h) \ge 8$ (`dyadic_three_layer_sharp`, Script A.1). Taking expectation under $8 \mid R$ cancels $v(L) - v(H)$ by shift invariance and gives
   $$8p_0 + 4p_1 + 2p_2 = \mathbb E_\mu[H_3 \mid 8 \mid R] \ge \mathbb E_\mu[C_3 \mid 8 \mid R] \ge \frac{8}{3} \implies 4p_0 + 2p_1 + p_2 \ge \frac{4}{3},$$
   attained sharply by the periodic defect word $f(j) = \mathbf 1_{R+j \equiv 2\,(6)}$ which has $(p_0, p_1, p_2) = (1/6, 1/3, 0)$. $\square$

### 4.2 Exact Divisible 3-Point Constant ($\alpha_3(\{3\}) = 5/6$)

*Proof of $\alpha_3(\{3\}) = 5/6$.*
- *(Matching lower bound)* Set $z_j$ to repeat the length-3 pattern $(-,-,+)$ according to $(R + j) \bmod 3$. On layer $0$, every consecutive triple contains two $-1$'s and one $+1$, so $f_0 \equiv 0$ ($p_0 = 0$). Conditioned on $3 \mid R$, every coordinate $3j$ satisfies $R + 3j \equiv 0 \pmod 3$, so $z_{3j} = -1$; applying the signed decimation $\mathscr D_3$ negates each sampled coordinate to $\lambda(3) z_{3j} = +1$ identically. Thus layer $1$ is constant $+1$ ($p_1 = 0$), layer $2$ is constant $-1$ ($p_2 = 1$), layer $3$ is constant $+1$ ($p_3 = 0$), and in general $p_0 = 0$, $p_{2j+1} = 0$ for all $j \ge 0$, and $p_{2j} = 1$ for all $j \ge 1$. Hence
  $$\sum_{n=0}^{\infty} 3^{-n} p_n = \sum_{j=1}^{\infty} 3^{-2j} = \frac{1/9}{1 - 1/9} = \frac{1}{8}, \qquad 1 - \frac{2(3-1)}{3} \cdot \frac{1}{8} = 1 - \frac{4}{3}\cdot\frac{1}{8} = \frac{5}{6}.$$
- *(Upper bound via 5-bit deletion monotonicity)* For any cyclic binary word $u$ of length $\ge 5$, define the 3-point defect count $D_3(u) := \#\{j : u_j \oplus u_{j+1} \oplus u_{j+2} = 1\}$, adjacent variation count $V_{\rm cnt}(u) := \#\{j : u_j \ne u_{j+1}\}$, and auxiliary functional
  $$G(u) := \#01(u) + \#011(u).$$
  Since every $01$ transition pairs with a $10$ transition in a cyclic word, $\#01(u) = V_{\rm cnt}(u)/2$, and every $011$ begins with $01$, so $0 \le G(u) \le V_{\rm cnt}(u)$. Deleting the center bit $c$ from any 5-bit window $abcde$ never increases $G$ and never increases $D_3 + G$: across all $2^5 = 32$ patterns, this is certified inside the Lean kernel (`delete32`).

  Fix an integer $M \ge 1$, take $K \ge 2M$, and set block length $L := N \cdot 3^K$ with $N \ge 5$. For a Haar-marked mother law $\mu$ conditioned on $3^K \mid R$, let $u_0$ be the length-$L$ binary sign word $(x_0, \dots, x_{L-1})$ closed cyclically, and for $0 \le n < 2M$ form the **unsigned** 3-decimation $u_{n+1}$ of length $L / 3^{n+1} = N \cdot 3^{K-n-1} \ge 5$ (yielding $u_0, u_1, \dots, u_{2M}$) by iteratively deleting all positions $\not\equiv 0 \pmod 3$. By deletion monotonicity, $G(u_{n+1}) \le G(u_n)$ and $D_3(u_{n+1}) + G(u_{n+1}) \le D_3(u_n) + G(u_n)$. Because $u_{2j+1}$ is the unsigned decimation while $\mathscr D_3^{2j+1}\mu$ applies a global bit complement (which sends $D_3(u)$ to $|u| - D_3(u)$), the actual signed defect counts $\widetilde D_n$ of $u_n$ satisfy $\widetilde D_{2j} = D_3(u_{2j})$ and $\widetilde D_{2j+1} = |u_{2j+1}| - D_3(u_{2j+1})$, whence
  $$\widetilde D_{2j} + \widetilde D_{2j+1} = |u_{2j+1}| - \bigl(D_3(u_{2j+1}) - D_3(u_{2j})\bigr) \ge |u_{2j+1}| - \bigl(G(u_{2j}) - G(u_{2j+2})\bigr).$$
  Summing over $j = 0, \dots, M-1$ telescopes $G(u_{2j}) - G(u_{2j+2}) \le G(u_0) \le V_{\rm cnt}(u_0)$, yielding
  $$\sum_{n=0}^{2M-1} \widetilde D_n \ge \sum_{j=0}^{M-1} \frac{L}{3^{2j+1}} - V_{\rm cnt}(u_0). \tag{4.8}$$
  Closing each layer $n < 2M$ cyclically alters at most $2$ three-point windows per layer (at most $4M$ total across $2M$ layers), and closing layer $0$ alters at most $1$ adjacent variation, so the total seam discrepancy between cyclic counts and open-block sums is at most $4M + 1$. Conditioned on $3^K \mid R$, layer $n$ has length $N \cdot 3^{K-n}$, sweeping exactly $N$ full phase cycles, so dividing (4.8) by $L = N \cdot 3^K$ and taking expectation gives
  $$\sum_{n=0}^{2M-1} 3^{-n} p_n(\mu) \ge \sum_{j=0}^{M-1} 3^{-(2j+1)} - V(\mu) - \frac{4M + 1}{N \cdot 3^K},$$
  where $V(\mu) := \Pr_\mu(x_0 \ne x_1)$. Letting $N \to \infty$ first (for fixed $M$ and $K = 2M$) eliminates the seam error $(4M+1)/(N 3^K) \to 0$; then letting $M \to \infty$ yields $\sum_{n=0}^{\infty} 3^{-n} p_n(\mu) \ge \frac{3}{8} - V(\mu)$.

  Applying this lower bound to the child law $\mathscr D_3 \mu$, and noting that $z_{3j} z_{3j+3} = T_3(3j) T_3(3j+1)$ implies $x_{3j} \oplus x_{3j+3} \le f_0(3j) + f_0(3j+1)$ (using two of the three residue classes mod $3$, hence $V(\mathscr D_3 \mu) \le 3 p_0$ upon conditioning on $3 \mid R$), we conclude (`alpha3_three_telescoping_bound`)
  $$\sum_{n=0}^{\infty} 3^{-n} p_n(\mu) = p_0 + \frac{1}{3} \sum_{n=0}^{\infty} 3^{-n} p_n(\mathscr D_3 \mu) \ge p_0 + \frac{1}{3}\left(\frac{3}{8} - 3 p_0\right) = \frac{1}{8},$$
  so $\alpha_3(\{3\}) \le 1 - \frac{4}{3}\cdot\frac{1}{8} = \frac{5}{6}$. $\square$

---

## 5. Proof of Theorem 4: Order $m = 5$ Divisible Closed Form, Sporadic Brackets, and $\{7, 11\}$ Coupling

By Theorem 2 and Table 1, every prime $p \ge 7$ with $p \ne 11$ is regular at $m = 5$, proving Theorem 4(1). Four primes remain: the **divisible exception** $p = 5$ and the three **coprime sporadic primes** $p \in \{2, 3, 11\}$.

### 5.1 First Exact Divisible Closed Form Beyond $m = 3$: $\alpha_5(\{5\}) = 1847/1950$

The arbitrary-deletion strategy of Section 4.2 fails at $m = 5$: the cyclic word $(11110)^L$ has $D_5 = 0$ and $V_{\rm cnt} = 2L$, yet deleting all $0$'s yields $D_5 = 4L > 2L$. Instead, we close $p = 5$ by a fixed 4-layer 625-block signed-potential transfer over $2^{17}$ states.

*Proof of Theorem 4(2).* For a single-shell Haar mother law $\mu$, let $d_n$ be its layer-$n$ 5-point defect rate, $V(\mu) := \Pr_\mu(x_0 \ne x_1)$, $S(\mu) := \sum_{n\ge 0} 5^{-n} d_n$, and $F(\mu) := S(\mu) + V(\mu)$, so $\alpha_5(\{5\}) = 1 - \frac{8}{5}\inf_\mu S(\mu)$.

- *Step 1 (Lossless first-layer reduction).* Since $x_0 \oplus x_5 = f_0(0) \oplus f_0(1)$ uses two of the five residue classes mod $5$, conditioning on $5 \mid R$ gives $V(\mathscr D_5 \mu) \le 5 d_0$, hence $S(\mu) = d_0 + \frac{1}{5}S(\mathscr D_5 \mu) \ge \frac{1}{5}F(\mathscr D_5 \mu)$. Conversely, any periodic coarse bit word $y$ lifts to $(x_{5j}, x_{5j+1}, x_{5j+2}, x_{5j+3}, x_{5j+4}) := (1 \oplus y_j, 0, 0, 0, 1 \oplus y_{j+1})$, whose signed 5-decimation is $y$ and whose only fine defects occur at $5j$ with value $y_j \oplus y_{j+1}$, attaining $d_0 = V(y)/5$ and $S = F(y)/5$.
- *Step 2 ($2^{17}$-state 4-layer 625-block potential lower bound).* Conditioned on $625 \mid R$, step across $t = 0, \dots, 624$ accumulating the bottom-layer adjacent variations $(x_{t-1} \oplus x_t)$ plus the 5-point defects on layers $i \in \{0, 1, 2, 3\}$ whenever $5^i \mid t$ (evaluated at window right endpoints, incorporating the sign-flip parity $i \bmod 2$ on layer $i$), and at $t = 0$ subtracting the variation between the current block head $x_0$ and the previous block head $x_{-625}$. Because $\lambda(625) = +1$, the expected block cost equals
  $$625\!\left(V(\mu) + \sum_{i=0}^{3} 5^{-i} d_i\right) - V(\mathscr D_5^4 \mu).$$
  Tracking the last $4$ bits of each of the $4$ layers plus the previous block head bit yields $2^{17} = 131{,}072$ automaton states. Two Bellman–Ford sweeps of the exact integer transfer operator (Script A.2) construct an integer potential $v : \{0, \dots, 2^{17}-1\} \to \mathbb Z$ (with $\min v = -7$) certifying $\mathrm{cost}(\pi) + v(\mathrm{end}) - v(\mathrm{start}) \ge 103$ for every 625-bit path $\pi$. By $625$-shift invariance, $\mathbb E[v(\mathrm{end}) - v(\mathrm{start})] = 0$, proving
  $$F(\mu) \ge \frac{103}{625} + \frac{1}{625} F(\mathscr D_5^4 \mu). \tag{5.1}$$
  Iterating (5.1) (`alpha5_five_recurrence_bound`) gives $\inf_\mu F(\mu) \ge 103/624$, hence $\inf_\mu S(\mu) \ge 103/3120$ and $\alpha_5(\{5\}) \le 1 - \frac{8}{5}\cdot\frac{103}{3120} = \frac{1847}{1950}$.
- *Step 3 (Four explicit 625-bit tiles realizing eight equality anchor transitions).* Define four anchor states $s_{00} = 4112$, $s_{01} = 0$, $s_{10} = 65552$, $s_{11} = 65536$ (with potentials $v(s_{00}) = -6$, $v(s_{01}) = -1$, $v(s_{10}) = -3$, $v(s_{11}) = 0$) and four 625-bit tile words indexed by $(b, c) \in \{0, 1\}^2$, each placing consecutive pairs of $1$-bits $\{t, t+1\}$ at:
  - $(0, 0)$: $t \in \{20, 45, \dots, 445, 475, 500, 545, 570, 595, 619\}$;
  - $(0, 1)$: $t \in \{20, 45, \dots, 595\}$;
  - $(1, 0)$: $t \in \{0, 25, 70, 95, \dots, 595, 619\}$;
  - $(1, 1)$: $t \in \{0, 25, 70, 95, \dots, 595\}$.

  Direct simulation inside the Lean kernel (`alpha5_five_eight_tiles_exact`) and in Script A.2 verifies that for all eight triples $(a, b, c) \in \{0, 1\}^3$, feeding tile $(b, c)$ from anchor $s_{ab}$ starts with head bit $b$, terminates at exact anchor $s_{bc}$ (each of the four 4-bit layer registers shifts at least $5$ times inside a 625-bit block, so the anchor state reflects genuine word history), and yields costs $[103, 98, 105, 102, 106, 101, 106, 103]$ satisfying $\mathrm{cost} + v(s_{bc}) - v(s_{ab}) = 103$ identically. Because $\mathscr D_5^4$ applies an even number of sign flips, concatenating tiles along any periodic coarse word lifts it with exact equality in (5.1). Iterating drives $F \to 103/624$, and the lossless first-layer lift attains $\alpha_5(\{5\}) = 1847/1950$. $\square$

### 5.2 Certified Brackets for the Three Coprime Sporadic Primes $p \in \{2, 3, 11\}$

*Proof of Theorem 4(3).* All upper and lower bounds in (1.11) are certified by executable Script A.4:

1. *($p = 2$: free-boundary frontier DP and 512-bit periodic witness)* For $m = 5, p = 2$, $Q_{5,2}(X) = 1 + X + X^2 + X^3 + X^4$. The frontier dynamic program `layer_cost_5_2(k)` in Script A.4 processes all 5-point factors $\{(j+i)2^n : 0 \le i < 5\}$ ($0 \le n < k$, $0 \le j < 2^{k-n}$) in order of their rightmost coordinate, maintaining only active coordinates that appear in future unclosed factors and minimizing out each coordinate immediately after its last factor closes. This computes the exact free-boundary minimum costs (2.6) for $k = 1, \dots, 11$:
   $$(C_{5,2,k})_{k=1}^{11} = (0,\, 0,\, 1,\, 3,\, 7,\, 17,\, 37,\, 76,\, 156,\, 318,\, 641).$$
   By (2.8), $C_{5,2,11} = 641$ gives $\sum_{n\ge 0} 2^{-n} q_n \ge 641/(2^{11} - 1) = 641/2047$, proving $\alpha_5(\{2\}) \le 1 - 641/2047 = 1406/2047$. For the lower bound, the explicit 512-bit periodic word `x512` in Script A.4 has exact layer defect counts $(75, 44, 23, 10, 5, 3, 1, 1, 1, 0)$ for layers $n = 0, \dots, 9$, becomes identically $0$ on layer $9$, and alternates all-$1$ / all-$0$ from layer $10$ onward, contributing exact tail $\sum_{j \ge 0} 2^{-(10+2j)} = \frac{1}{512}\cdot\frac{2}{3}$; hence $\alpha_5(\{2\}) \ge 1 - (75+44+23+10+5+3+1+1+1 + 2/3)/512 = 1045/1536$. (In particular, $\alpha_5(\{2\}) \in [0.6803385\ldots, 0.6868588\ldots]$ excludes every rational with denominator dividing $15$ or $31$.)
2. *($p = 3, k = 7$ and $p = 11, k = 5$: multi-layer defect automata)* For $\gcd(p, 5) = 1$, let $Q = Q_{5,p}(X)$, $H := \deg Q = 4(p-1)$, and $w := \lfloor H/p \rfloor + 1$. The layer-$n$ defect bit $f_n(j)$ is determined once the bottom-layer clock $\tau := p^n(j + 4)$ reaches completion (at bottom coordinate $\tau - 4$). Maintain $(k-1)$ binary parity registers of width $w$, one per layer $0 \le i < k - 1$, storing partial XOR sums for pending child sites; whenever a bit arrives at layer $i$ with residue $r$, XOR it into register $i$ at bit positions $\lfloor (H - a)/p \rfloor$ for all $a \in \operatorname{supp}(Q)$ with $a \equiv r - 4 \pmod p$. When $p^{i+1} \mid \tau$, emit the complemented low bit $b_{\rm next} = 1 \oplus (u \bmod 2)$ to layer $i + 1$, add $b_{\rm next}$ to the cost, and shift register $i$ right by $1$ (dropping its top bit, which is guaranteed zero immediately after emission, enabling compact state packing across period $T = p^{k-1}$).

   Over one aligned period $T = p^{k-1}$, the expected cost equals $p^{k-1} \sum_{n=0}^{k-1} p^{-n} q_n$. If an integer potential $v$ certifies that every period-$T$ path has scaled cost $\mathrm{den} \cdot \mathrm{cost} + v(\mathrm{end}) - v(\mathrm{start}) \ge \mathrm{num}$ (so mean block cost $\ge c := \mathrm{num}/\mathrm{den}$), then shift invariance cancels $v(\mathrm{end}) - v(\mathrm{start})$ and grouping layers into blocks of $k$ gives $\sum_{n\ge 0} p^{-n} q_n \ge \frac{c/p^{k-1}}{1 - p^{-k}} = \frac{p c}{p^k - 1}$, whence
   $$\alpha_5(\{p\}) \le 1 - \frac{2(p-1)}{p}\cdot\frac{pc}{p^k - 1} = 1 - \frac{2(p-1)c}{p^k - 1}.$$
   Conversely, extracting a closed periodic cycle of `nblocks` blocks from the optimal transition table yields an explicit periodic defect word (lifted uniformly to $2^4 = 16$ sign words) whose exact layer counts turn all-$1$ at layer $k$ and alternate all-$0$ / all-$1$ thereafter, giving tail $p^{-k}/(1 - p^{-2})$ and lower bound
   $$\alpha_5(\{p\}) \ge 1 - \frac{2(p-1)}{p}\left(\frac{c}{p^{k-1}} + \frac{p^{-k}}{1 - p^{-2}}\right).$$
   Script A.4 verifies both the integer potential and the reconstructed periodic witness for:
   - $(p, k) = (3, 7)$: $c = 461/4$, 12-block cycle from state `2045` with layer counts $[871, 356, 106, 34, 12, 4, 0, 4, 0, 4]$, certifying $[3449/4374,\ 1725/2186]$;
   - $(p, k) = (11, 5)$: $c = 366$, 17-block cycle from state `3777` with layer counts $[5498, 673, 46, 5, 0, 17, 0, 17]$, certifying $[922375/966306,\ 15373/16105]$. $\square$

**Table 2.** Complete 5-point single-prime classification (verified by Theorem 2, Scripts A.2 and A.4).

| Prime $p$ | Exact Value / Rigorous Bracket for $\alpha_5(\{p\})$ | Width | Method |
|---:|:---|---:|:---|
| $2$ | $\left[\dfrac{1045}{1536},\ \dfrac{1406}{2047}\right] = [0.6803385\ldots,\ 0.6868588\ldots]$ | $< 6.521 \times 10^{-3}$ | Free-boundary DP $C_{5,2,11}=641$ + 512-bit witness |
| $3$ | $\left[\dfrac{3449}{4374},\ \dfrac{1725}{2186}\right] = [0.7885230\ldots,\ 0.7891125\ldots]$ | $< 5.895 \times 10^{-4}$ | Depth-7 defect automaton ($c = 461/4$, 12 blocks) |
| $5$ | **Exact** $\dfrac{1847}{1950} = 0.9471794871\ldots$ | **$0$** | $2^{17}$-state 4-layer potential + 4 tiles / 8 transitions |
| $11$ | $\left[\dfrac{922375}{966306},\ \dfrac{15373}{16105}\right] = [0.9545371\ldots,\ 0.9545482\ldots]$ | $< 1.111 \times 10^{-5}$ | Depth-5 defect automaton ($c = 366$, 17 blocks) |
| $p \ge 7,\ p \ne 11$ | **Exact** $\dfrac{4p-1}{4p+1}$ ($p \equiv \pm 1$) / $\dfrac{3p-1}{3p+1}$ ($p \equiv \pm 2 \bmod 5$) | **$0$** | Universal Theorem 2 |

### 5.3 First 5-Point Strict Coupling: $\alpha_5(\{7, 11\})$

*Proof of Theorem 4(4).* By Theorem 2, $h(5, 7) = 3$ and $N(5, 7) = 3 \ge 3$ give $\alpha_5(\{7\}) = 20/22 = 10/11$. Independently of the depth-5 automaton bracket above, we first note a 1-line lower bound $\alpha_5(\{11\}) > 10/11$: take the period-$44$ defect word placing $1$ solely at $34 \bmod 44$ (a maximal-column residue of $Q_{5,11}$ with column $\{1, 12, 23, 34\}$); every coarse site $j \in \{0, 1, 2, 3\} \bmod 4$ sees exactly one $1$ in $11j + \operatorname{supp}(Q_{5,11})$ (verified in Script A.3), so layer $1$ is identically $0$ and layers $2, 3, 4, \dots$ alternate all-$1$ and all-$0$, giving
$$\alpha_5(\{11\}) \ge 1 - \frac{20}{11}\left(\frac{1}{44} + \frac{1}{120}\right) = \frac{685}{726} = 0.943526\ldots > \frac{10}{11} = 0.909090\ldots$$

Now let $(\nu_s)_{s \in (0, 1]}$ be any $\{7, 11\}$-covariant family, with $b_s := \Pr_{\nu_s}(f(0) = 1)$ and 7-decimation slack $\sigma(s) := 21 b_s + b_{s/7} - 1 \ge 0$. For $Q_{5,7}(X)$ (degree $24$), the column weights mod $7$ are $(3, 2, 2, 3, 2, 3, 2)$ and the maximal-column top indices are $A = \{14, 19, 24\}$, occupying residues $B = \{0, 3, 5\} \bmod 7$ (which contain no consecutive pair mod $7$). All scale-covariance identities and couplings below hold on a common full-measure subset of scales. For a.e. scale $s$ and any site $i \in \mathbb Z$, evaluate the column weight at the marker-shifted residue $(R + i) \bmod 7$ and define
$$M_s(i) := \bigl(3 - c_7((R + i) \bmod 7)\bigr) f_s(i) \ge 0, \qquad G_s(i) := \begin{cases} \sum_{a \in \operatorname{supp}(Q_{5,7})} f_s(i + a) - \bigl(1 - f_s^{(7)}(i)\bigr), & 7 \mid R + i, \\ 0, & 7 \nmid R + i, \end{cases}$$
where $f_s^{(7)}(i)$ denotes the coordinate-$0$ defect bit of the decimated sample $I_7(T^i(R, z))$ (defined on $7 \mid R + i$). By shift invariance, shifting by $T^a$ sends $\{7 \mid R\}$ to $\{R \equiv a \pmod 7\}$, so $\mathbb E_{\nu_s}[G_s(i)] = \mathbb E_{\nu_s}[c_7(R \bmod 7) f_s(0)] - (1 - b_{s/7})/7$, while $\mathbb E_{\nu_s}[M_s(i)] = 3 b_s - \mathbb E_{\nu_s}[c_7(R \bmod 7) f_s(0)]$; the weighted column terms cancel identically, giving $\mathbb E_{\nu_s}[M_s(i) + G_s(i)] = (21 b_s + b_{s/7} - 1)/7 = \sigma(s)/7$.

For a.e. $r \in (0, 1/7]$ (on the common full-measure set where $\mathscr D_7 \nu_{7r} = \nu_r$, $\mathscr D_7 \nu_r = \nu_{r/7}$, and $\mathscr D_{11} \nu_r = \nu_{r/11}$), sample the four coupled laws at scales $(7r, r, r/7, r/11)$ from a common ancestor $\nu_{7r}$ conditioned on $539 \mid R$ (where $539 = 49 \cdot 11$), inspecting the following four windows totaling $3462$ sites:

| Sample Scale $s$ | Conditioning on Local Marker | Checked Window | Site Count | Amplification $\times \frac{dr}{ds} \times \frac{1}{7}$ |
|---:|---:|---|---:|---:|
| $7r$ | $539 \mid R$ | $[-245, 2642]$ | $2888$ | $539 \times \frac{1}{7} \times \frac{1}{7} = 11$ |
| $r$ | $77 \mid (R/7)$ | $[-70, 409]$ | $480$ | $77 \times 1 \times \frac{1}{7} = 11$ |
| $r/7$ | $11 \mid (R/49)$ | $[-10, 55]$ | $66$ | $11 \times 7 \times \frac{1}{7} = 11$ |
| $r/11$ | $7 \mid (R/77)$ | $[0, 27]$ | $28$ | $7 \times 11 \times \frac{1}{7} = 11$ |

Integrating $r$ over $(0, 1/7]$ and changing variables to $s \in (0, 1]$ multiplies the conditioning amplification $(539, 77, 11, 7)$ by the scale Jacobian $dr/ds = (1/7, 1, 7, 11)$ and the single-site expectation $\sigma(s)/7$, yielding the uniform integral upper-bound coefficient $11$ on every one of the $2888 + 480 + 66 + 28 = 3462$ sites (bounding each shifted sub-interval integral by $\int_0^1 \sigma(s)\,ds$).

Now check the **window covering bridge**: suppose $M + G = 0$ identically across all $3462$ sites in the four windows:
1. At scale $r/7$ (window $[-10, 55]$), zero slack implies defects lie in the marker-dependent translate $(B - R/49) \bmod 7$, which still contains no adjacent pair mod $7$ (while at scales $7r, r, r/11$ the local marker is divisible by $7$ under $539 \mid R$, so defects lie directly in $B \bmod 7$). Hence the pair $\{-5, -4\}$ contains at least one $0$, and the pair $\{49, 50\}$ contains at least one $0$.
2. Because $M + G = 0$ on scale $r$ across $[-70, 409]$, those two coarse $0$'s are each covered by a length-3 brick from a maximal-column defect at scale $r$, producing fine anchor defects $x_- \in [-35, -4]$ and $x_+ \in [343, 374]$.
3. Between $x_-$ and $x_+$, the consecutive length-3 bricks on scale $r/7$ are disjoint and separated by at most one coarse $1$ (since $B \bmod 7$ has no adjacent pair), so consecutive brick starts differ by $d \in \{3, 4\}$. Moreover, $[7 x_-, 7 x_+ + 24] \subseteq [-245, 2642]$ is completely covered by the checked ancestor window at scale $7r$, where $M + G = 0$ forces every zero-run between consecutive scale-$r$ defects to be divisible by $3$. Thus consecutive scale-$r$ defects $x < x'$ satisfy $x' - x \in \{7d + a - b : d \in \{3, 4\},\ a, b \in A,\ 7d + a - b \equiv 1 \pmod 3\} = \{16, 28, 31\}$.
4. Consequently, the first nonnegative scale-$r$ defect lies in $[0, 30]$, and the deterministic admissible chain extends past $337 = 11 \cdot 27 + 40$, the rightmost coordinate read by the 28-bit 11-decimation prefix $f_{r/11}(0), \dots, f_{r/11}(27)$ via $Q_{5,11}$ ($\deg Q_{5,11} = 40$).
5. At scale $r/11$ (window $[0, 27]$), $M + G = 0$ requires every $1$-bit of $(f_{r/11}(j))_{j=0}^{27}$ to lie in $B \bmod 7$. Exhaustive DFS over all admissible zero-slack scale-$r$ chains (`count711` in Lean and Script A.3) counts $(7, 2, 2, 1, 2, 0)$ surviving histories at prefix lengths $(20, 24, 25, 26, 27, 28)$, giving **empty intersection at length $28$**.

Hence the combined integer penalty across the $3462$ sites is at least $1$ on every realization. Integrating over $r \in (0, 1/7]$ gives
$$\frac{1}{7} \le 11 \cdot 3462 \int_0^1 \sigma(s)\,ds \implies \int_0^1 \sigma(s)\,ds \ge \frac{1}{77 \cdot 3462}.$$
By `dualWeight_seven_three_ge`, the 7-adic dual weights for $h = 3$ satisfy $w_n = 7^{-(n+1)}(1 - (-1/3)^{n+1})/4 \ge \frac{2}{63} 7^{-n}$ for every $n \ge 0$. Averaging over the top 7-adic shell $r \in (1/7, 1]$ translates $\sigma(s)$ into an amplitude drop below $10/11$ of at least
$$\frac{2(7-1)}{7}\cdot \frac{2}{63}\cdot \frac{7}{6} \int_0^1 \sigma(s)\,ds = \frac{4}{63} \int_0^1 \sigma(s)\,ds \ge \frac{4}{63 \cdot 77 \cdot 3462} = \frac{2}{8397081}.$$
Since $10/11 = \alpha_5(\{7\}) < 685/726 \le \alpha_5(\{11\})$, this proves (1.12). $\square$

---

## 6. Proof of Theorem 5: Four-Tier Three-Point Ladder and Refined Lower Bounds

### 6.1 Excess Normalization, Multi-Prime Seam Exclusions, and Auxiliary Two-Prime Bounds

For any $\{2\}$-covariant scale-increment family $(\nu_r)$ at order $m = 3$, define the layer-sum excess at scale $r \in (1/2, 1]$ by
$$\delta(r) := \sum_{n=0}^{\infty} 2^{-n} \Pr_{\mathscr D_2^n \nu_r}(f(0) = 1) - \frac{3}{7}, \qquad Z(r) := 192\,\delta(r) \ge 0.$$
By (2.5) at $p = 2$,
$$\frac{4}{7} - \mathbb E_{\rho_1}[T_3(0)] = 2 \int_{1/2}^1 \delta(r)\,dr. \tag{6.1}$$
For any fixed depth $k \ge 3$ and any $M > k$, splitting a depth-$M$ block conditioned on $2^M \mid R$ down to $2^{M-k}$ depth-$k$ subblocks via (4.7) gives $J_M \ge \sum_{\text{subblocks}} J_k$, so $21 H_M - 9 \cdot 2^M + \Phi_M(x) - \Phi_M(y) - q_{(M-3)\bmod 3} \ge 7 \sum_{\text{subblocks}} e_k$. Taking expectation under $2^M \mid R$ cancels $\Phi_M(x) - \Phi_M(y)$ by $2^M$-shift invariance, sums the $2^{M-k}$ subblocks to $2^{M-k}\mathbb E_{\nu_r}[e_k \mid 2^k \mid R]$, and leaves a bounded $O(1)$ term from $q_{(M-3)\bmod 3}$. Dividing by $21 \cdot 2^M$ and letting $M \to \infty$ yields the exact normalization
$$\delta(r) \ge \frac{\mathbb E_{\nu_r}[e_k \mid 2^k \mid R]}{3 \cdot 2^k} \qquad (\forall k \ge 3). \tag{6.2}$$
In particular, at $k = 6$ ($3 \cdot 2^6 = 192$), $Z(r) \ge \mathbb E_{\nu_r}[e_6 \mid 64 \mid R]$, and at $k = 7$ ($3 \cdot 2^7 = 384$), $2 Z(r) \ge \mathbb E_{\nu_r}[e_7 \mid 128 \mid R]$.

**Exact seam certificates (Script A.5).** Because every non-optimal midpoint choice in (4.4) raises actual block cost $H_k$ by at least $1$, and hence raises $J_k$ by at least $21$ (i.e., $e_k$ by at least $3$), **every** valid depth-$k$ defect word with $e_k \le 2$ arises from an optimal-midpoint derivation tree `half(k, t, L, H)` appended with its right-endpoint low bit `h & 1` at position $2^k$. For adjacent blocks sharing their full $k$-bit endpoint code, left and right projections across the seam are combined by XOR (`pieces` in Script A.5). Recall that in $\mathbb F_2[X]$ at $m = 3$, adjacent-difference projections use $(1 + X)\sum_{i=0}^{d-1} X^{3i}$ (valid for all $d$), whereas raw defect projections use $Q_{3, d}(X)$ for $3 \nmid d$ (with supports $\{0,1,3,5,6\}$ for $d=4$, $\{0,1,3,4,5,7,8\}$ for $d=5$, and $\{0,1,3,4,6,8,9,11,12\}$ for $d=7$); because $\mathscr D_4$ applies an even number of sign flips while $\mathscr D_5$ and $\mathscr D_7$ apply an odd number, one side is bitwise complemented in $4:5$ and $4:7$ raw-defect comparisons. Script A.5 certifies all four empty-intersection seam theorems:
1. *(Baseline $3:2$ adjacent depth-6 seam)* Two adjacent depth-6 blocks with $e_6 = 0$ on $\mathscr D_2$ versus two adjacent depth-6 blocks with $e_6 = 0$ on $\mathscr D_3$ have **empty intersection** on 38-bit adjacent-difference prefixes (`a = 30, b = 19` intra-block widths).
2. *(Enhanced simultaneous $3:2$ and $4:3$ depth-6 seam)* Among all $9{,}595$ depth-6 words with $e_6 \le 2$, the 20-bit $\mathscr D_2$-difference image has size $281$ and the 14-bit $\mathscr D_3$-difference image has size $685$, and **no** word with $e_6 \le 2$ simultaneously has its 20-bit $\mathscr D_3$-image in the former and its 14-bit $\mathscr D_4$-image in the latter.
3. *(Asymmetric $4:5$ depth-7 seam)* Complemented 31-bit $\mathscr D_4$-images of single depth-7 blocks with $e_7 \le 2$ ($2{,}100$ images) have **empty intersection** with 31-bit $\mathscr D_5$-images of two adjacent depth-7 blocks each having $e_7 \le 1$ ($93 \to 0$ surviving matches).
4. *(Asymmetric $4:7$ depth-7 seam)* The same $2{,}100$ complemented $\mathscr D_4$-images ($e_7 \le 2$) have **empty intersection** with 31-bit $\mathscr D_7$-images of two adjacent depth-7 blocks each having $e_7 \le 2$ ($2{,}235 \to 0$ surviving matches).

*Proof of Auxiliary Two-Prime Bounds (1.14).* For $p \in \{5, 7\}$, set $b(r) := \Pr_{\nu_r}(e_7 > 0 \mid 128 \mid R) \le \mathbb E_{128} e_7(r) \le 384 \delta(r)$ by (6.2). Comparing $\mathscr D_p \nu_r = \mathscr D_4 \nu_{4r/p}$ conditioned on $128$ dividing the common child marker couples two adjacent depth-7 blocks on the $p$-side (falling in the two disjoint residue classes $R/128 \equiv 0, 1 \pmod p$, combined probability at most $p b(r)$) with one depth-7 block on the $4$-side (probability at most $4 b(4r/p)$). By the empty intersections (3)–(4) above (already at $e_7 = 0$),
$$p\,b(r) + 4\,b(4r/p) \ge 1. \tag{6.3}$$
- For $p = 5$, integrate (6.3) over the two bands $I_1 = (4/5, 1]$ and $I_2 = (5/8, 16/25]$. Their $4/5$-images $(16/25, 4/5]$ and $(1/2, 64/125]$ are pairwise disjoint from $I_1, I_2$ and lie inside $(1/2, 1]$. Changing variables $s = 4r/5$ ($dr = \frac{5}{4} ds$) gives coefficient $5$ on all four bands, hence $5 \int_{1/2}^1 b(s)\,ds \ge |I_1| + |I_2| = \frac{1}{5} + \frac{3}{200} = \frac{43}{200}$, so $\int_{1/2}^1 b \ge \frac{43}{1000}$. By (6.1)–(6.2), $\frac{4}{7} - \alpha_3(\{2, 5\}) \ge \frac{2}{384}\cdot\frac{43}{1000} = \frac{43}{192000}$.
- For $p = 7$, integrate (6.3) over $(7/8, 1]$, whose $4/7$-image is $(1/2, 4/7]$ (disjoint from $(7/8, 1]$). Changing variables $s = 4r/7$ ($dr = \frac{7}{4} ds$) gives coefficient $7$ on both bands, hence $7 \int_{1/2}^1 b(s)\,ds \ge \frac{1}{8} \implies \int_{1/2}^1 b \ge \frac{1}{56}$, and $\frac{4}{7} - \alpha_3(\{2, 7\}) \ge \frac{2}{384}\cdot\frac{1}{56} = \frac{1}{10752}$. $\square$

### 6.2 Scale-Slack Definitions, $1/1152$ Baseline, Tail Bounds, and Four-Tier Dual Ledger

Partition the top dyadic shell $(1/2, 1]$ into three disjoint bands:
$$H_0 := (3/4, 1], \qquad B_0 := (1/2, 2/3], \qquad M_0 := (2/3, 3/4].$$
Write $\mathbb E_{64}$ and $\mathbb E_{128}$ for expectations conditioned on $64 \mid R$ and $128 \mid R$, and define
$$m_6(r) := \mathbb E_{64}[e_6(r)], \qquad a(r) := \mathbb E_{64}\!\left[e_6(r)\,\mathbf 1_{R/64 \not\equiv 2 \pmod 3}\right], \qquad c(r) := m_6(r) - a(r) = \mathbb E_{64}\!\left[e_6(r)\,\mathbf 1_{R/64 \equiv 2 \pmod 3}\right].$$
Since $\mathscr D_d \nu_r = \nu_{r/d}$ holds for Lebesgue-almost every $r$ and every $d \in \langle \mathcal S \rangle$, all pointwise scale couplings below hold on a common full-measure subset of $(1/2, 1]$. For a.e. $r \in H_0$, couple $\mathscr D_3 \nu_r = \mathscr D_2 \nu_{2r/3}$ conditioned on $64$ dividing the common child marker. By Seam Certificate 1 (adjacent depth-6 empty intersection at $L = 38$), the sum of the four nonnegative integer slacks $e_6$ of the two mother blocks on the $3$-side (which fall in $R/64 \equiv 0, 1 \pmod 3$) and the two mother blocks on the $2$-side (which fall in $R'/64 \equiv 0, 1 \pmod 2$) is at least $1$. Taking expectations amplifies the $3$-side by $3$ and the $2$-side by $2$, proving that
$$\eta(r) := 3 a(r) + 2 m_6(2r/3) - 1 \ge 0 \qquad (\text{a.e. } r \in H_0). \tag{6.4}$$
Set $x(r) := Z(r) - a(r) \ge 0$ on $H_0$ and $y(s) := Z(s) - m_6(s) \ge 0$ on $B_0$ (both nonnegative since $Z \ge m_6 \ge a$ by (6.2)). Integrating $\eta(r)/3$ over $r \in H_0$ (length $1/4$) and substituting $s = 2r/3 \in B_0$ ($dr = \frac{3}{2} ds$) yields the **exact baseline identity**
$$\int_{H_0} a(r)\,dr + \int_{B_0} m_6(s)\,ds = \frac{1}{12} + \frac{1}{3} \int_{H_0} \eta(r)\,dr. \tag{6.5}$$
Defining the **nonnegative residual budget** $\mathcal R := \int_{1/2}^1 Z(r)\,dr - \frac{1}{12} = 192 \int_{1/2}^1 \delta(r)\,dr - \frac{1}{12}$, adding $x = Z - a$ on $H_0$, $y = Z - m_6$ on $B_0$, and $Z$ on $M_0$ to (6.5) produces the exact decomposition
$$\mathcal R = \int_{H_0} \!\left(\frac{\eta(r)}{3} + x(r)\right) dr + \int_{B_0} y(s)\,ds + \int_{M_0} Z(r)\,dr \ge 0, \tag{6.6}$$
and substituting into (6.1) gives the exact amplitude formula
$$\mathbb E_{\rho_1}[T_3(0)] = \frac{4}{7} - \frac{1}{96}\!\left(\frac{1}{12} + \mathcal R\right) = \frac{4}{7} - \frac{1}{1152} - \frac{\mathcal R}{96}. \tag{6.7}$$
(Notice how the baseline $1/1152 = 1/(96 \cdot 12)$ already emerges directly from $\mathcal R \ge 0$, proving $\alpha_3(\{2, 3\}) \le 4/7 - 1/1152$.)

**Asymmetric depth-7 tail bounds.** Write $g(v) := (v - 1)_+ = \max(v - 1, 0)$ for integers $v \ge 0$. Every depth-7 block decomposes via (4.7) as $e_7 = u + v + \ell$, where $u, v \ge 0$ are the two depth-6 subblock slacks and $\ell \ge 0$ is the integer transition slack. By (6.2) at $k = 7$, $Z(r) \ge \frac{1}{2}\mathbb E_{128}[e_7(r)] = m_6(r) + \frac{1}{2}\mathbb E_{128}[\ell(r)]$, whence
$$x(r) \ge c(r) + \frac{1}{2}\mathbb E_{128}[\ell(r)] \quad (r \in H_0), \qquad y(s) \ge \frac{1}{2}\mathbb E_{128}[\ell(s)] \quad (s \in B_0).$$
For $r \in H_0$, partition $64$-aligned starts by $R/64 \bmod 3$:
- On class $0 \pmod 3$, the adjacent pair $(u, v)$ is precisely the $3$-side pair in the baseline $3:2$ seam (6.4), so $\mathbb E_{64}[g(u+v)\mathbf 1_{\text{class }0}] \le \eta(r)/3$ (since $u+v + w_{\text{2-side}} \ge 1 \implies g(u+v) \le u+v + w_{\text{2-side}} - 1$).
- On class $1 \pmod 3$, $u$ is in class $1$ and $v$ is in class $2$, so $g(u+v) \le g(u) + v \le g(u_{\rm prev} + u) + v$, whose expectation is at most $\eta(r)/3 + c(r)$.
- On class $2 \pmod 3$, $u$ is in class $2$ and $v$ is in class $0$, so $g(u+v) \le u + g(v) \le u + g(v + v_{\rm next})$, whose expectation is again at most $\eta(r)/3 + c(r)$.

Summing all three classes gives $\mathbb E_{64}[g(u+v)] \le \eta(r) + 2 c(r)$. Restricting from $64 \mid R$ to $128 \mid R$ amplifies expectations by at most $2$, and $g(u+v+\ell) \le g(u+v) + \ell$, proving the first inequality below; on $B_0$, the $128$-aligned pair $(u, v)$ is **already** the $2$-side pair in (6.4) (scaled to $3s/2 \in H_0$), giving $\mathbb E_{128}[g(u+v)] \le \eta(3s/2)$ directly and hence the second inequality below:
$$\begin{aligned}
\mathbb E_{128}\bigl[g(e_7(r))\bigr] &\le 2\eta(r) + 4x(r) && (r \in H_0), \\
\mathbb E_{128}\bigl[g(e_7(s))\bigr] &\le \eta(3s/2) + 2y(s) && (s \in B_0), \\
\mathbb E_{128}\bigl[e_7(r)\bigr] &\le 2 Z(r) && (r \in (1/2, 1]).
\end{aligned} \tag{6.8}$$
Note also the three separate integer bounds $\mathbf 1_{v \ge 2} \le g(v)$, $\mathbf 1_{v \ge 3} \le \frac{1}{2} g(v)$, and $\mathbf 1_{v \ge 3} \le \frac{1}{3} v$ (valid for every integer $v \ge 0$).

**Derivation of Table 3's four pointwise inequalities:**
1. *(Enhanced $3$-decimation on $H_3 = (8/9, 1]$)* For $r \in H_3$, both $2r/3 \in B_0$ and $3r/4 \in M_0$. Condition the baseline $3:2$ coupling further on $12 \cdot 64 \mid R$ (an event of conditional probability $1/4$ inside $3 \cdot 64 \mid R$), which simultaneously aligns $\mathscr D_4 \nu_r = \mathscr D_3 \nu_{3r/4}$ at $9 \cdot 64$ on the $3r/4$ side. By Seam Certificate 2, the single mother block at $r$, its $3:2$ partner at $2r/3$, and its $4:3$ partner at $3r/4$ cannot all satisfy $e_6 \le 2$. If the $3:2$ pair has total slack $\ge 3$, then $\text{slack} - 1 \ge 2$, which under the $1/4$ sub-conditioning occurs with probability at most $\frac{1}{2} \cdot 4 \eta(r) = 2\eta(r)$; if the $3r/4$ block has $e_6 \ge 3$, its probability under $9 \cdot 64 \mid R'$ (amplification $9$ over $64 \mid R'$, divided by threshold $3$) is at most $\frac{9}{3} m_6(3r/4) \le 3 Z(3r/4)$. Thus $1 \le 2\eta(r) + 3 Z(3r/4)$.
2. *(High-band $5$-decimation on $H_5 = (5/6, 8/9]$)* Here $r \in H_0$ and $4r/5 \in M_0$. Coupling $\mathscr D_5 \nu_r = \mathscr D_4 \nu_{4r/5}$ under $128$ dividing the common child marker invokes Seam Certificate 3 (empty intersection for $e_7 \le 1$ on the two $5$-side blocks and $e_7 \le 2$ on the $4$-side block). The two disjoint $5$-side classes fail $e_7 \le 1$ with probability at most $5 \mathbb E_{128}[g(e_7(r))] \le 10\eta(r) + 20x(r)$ by (6.8); the $4$-side fails $e_7 \le 2$ with probability at most $4 \cdot \frac{1}{3}\mathbb E_{128}[e_7(4r/5)] \le \frac{8}{3} Z(4r/5)$. Thus $1 \le 10\eta(r) + 20x(r) + \frac{8}{3} Z(4r/5)$.
3. *(Mid-band $5$-decimation on $L = (2/3, 20/27]$)* Here $r \in M_0$ and $4r/5 \in B_0$ (with $\frac{3}{2}(4r/5) = 6r/5 \in H_0$). By Seam Certificate 3 again, the two $5$-side blocks fail $e_7 \le 1$ with probability at most $5 \cdot \frac{1}{2}\mathbb E_{128}[e_7(r)] \le 5 Z(r)$ (using $\mathbf 1_{v\ge 2} \le v/2$); the $4$-side block fails $e_7 \le 2$ with probability at most $4 \cdot \frac{1}{2}\mathbb E_{128}[g(e_7(4r/5))] \le 2\eta(6r/5) + 4y(4r/5)$ by (6.8). Thus $1 \le 5 Z(r) + 2\eta(6r/5) + 4y(4r/5)$.
4. *(7-decimation seam on $J = (7/8, 8/9]$)* Here $r \in H_0$ and $4r/7 \in B_0$ (with $\frac{3}{2}(4r/7) = 6r/7 \in (3/4, 16/21] \subset H_0$). By Seam Certificate 4 (empty intersection for $e_7 \le 2$ on all three blocks), the two $7$-side blocks fail $e_7 \le 2$ with probability at most $7 \cdot \frac{1}{2}\mathbb E_{128}[g(e_7(r))] \le 7\eta(r) + 14x(r)$, and the $4$-side block fails $e_7 \le 2$ with probability at most $4 \cdot \frac{1}{2}\mathbb E_{128}[g(e_7(4r/7))] \le 2\eta(6r/7) + 4y(4r/7)$. Thus $1 \le 7\eta(r) + 14x(r) + 2\eta(6r/7) + 4y(4r/7)$.

**Table 3.** Feasible rational scale-slack dual budget on $(1/2, 1]$. For $\{2,3\}$ use Row 1; for $\{2,3,5\}$ sum Rows 1–3; for $\{2,3,5,7\}$ **replace Row 2 by Row 4 on $J = (7/8, 8/9] \subset H_5$** (keeping Row 2 on $(5/6, 7/8]$).

| Seam Certificate | Mother Scale Band | Pointwise Inequality | Dual Weight |
|:---|:---|:---|---:|
| Row 1: Enhanced $3$-decimation | $H_3 = (8/9, 1]$ | $1 \le 2\eta(r) + 3 Z(3r/4)$ | $1/6$ |
| Row 2: High-band $5$-decimation | $H_5 = (5/6, 8/9]$ | $1 \le 10\eta(r) + 20 x(r) + \frac{8}{3} Z(4r/5)$ | $7/270$ |
| Row 3: Mid-band $5$-decimation | $L = (2/3, 20/27]$ | $1 \le 5 Z(r) + 2\eta(6r/5) + 4 y(4r/5)$ | $2/45$ |
| Row 4: $7$-decimation seam | $J = (7/8, 8/9]$ | $1 \le 7\eta(r) + 14 x(r) + 2\eta(6r/7) + 4 y(4r/7)$ | $1/27$ |

*Dual feasibility and ladder arithmetic (Lean: `ledger_four_tier_exact`, `three_point_four_tier_real_bounds`).* Applying the replacement rule on $J$ (Row 2 active on $(5/6, 7/8]$ with weight $7/270$, Row 4 active on $J = (7/8, 8/9]$ with weight $1/27$, Row 1 on $H_3$, Row 3 on $L$), change variables on each shifted argument:
- *$\eta$-coefficients on $H_0 = (3/4, 1]$:*
  - On $H_3 = (8/9, 1]$: only Row 1 contributes $2 \cdot \frac{1}{6} = \frac{1}{3}$.
  - On $(5/6, 7/8]$: Row 2 contributes $10 \cdot \frac{7}{270} = \frac{7}{27}$, and Row 3's image $6L/5 = (4/5, 8/9]$ contributes $2 \cdot \frac{2}{45} \cdot \frac{5}{6} = \frac{2}{27}$, totaling $\frac{7}{27} + \frac{2}{27} = \frac{1}{3}$.
  - On $J = (7/8, 8/9]$: Row 4 replaces Row 2 and contributes $7 \cdot \frac{1}{27} = \frac{7}{27}$, plus Row 3's $\frac{2}{27}$, totaling $\frac{1}{3}$.
  - On $(4/5, 5/6]$: only Row 3 contributes $\frac{2}{27} \le \frac{1}{3}$.
  - On $6J/7 = (3/4, 16/21]$ (disjoint from $(4/5, 1]$): only Row 4 contributes $2 \cdot \frac{1}{27} \cdot \frac{7}{6} = \frac{7}{81} \le \frac{1}{3}$.
- *$x$-coefficients on $H_0$:* Row 2 gives $20 \cdot \frac{7}{270} = \frac{14}{27} \le 1$ on $(5/6, 7/8]$; Row 4 gives $14 \cdot \frac{1}{27} = \frac{14}{27} \le 1$ on $J$.
- *$Z$-coefficients on $M_0 = (2/3, 3/4]$:* Row 1 ($3H_3/4 = (2/3, 3/4]$) gives $3 \cdot \frac{1}{6} \cdot \frac{4}{3} = \frac{2}{3}$; Row 2 ($4(H_5 \setminus J)/5 \subset (2/3, 3/4]$) gives at most $\frac{8}{3} \cdot \frac{7}{270} \cdot \frac{5}{4} = \frac{7}{81}$; Row 3 ($L \subset M_0$) gives $5 \cdot \frac{2}{45} = \frac{2}{9}$; total $\frac{2}{3} + \frac{7}{81} + \frac{2}{9} = \frac{79}{81} \le 1$.
- *$y$-coefficients on $B_0 = (1/2, 2/3]$:* Row 3 ($4L/5 = (8/15, 16/27]$) gives $4 \cdot \frac{2}{45} \cdot \frac{5}{4} = \frac{2}{9} \le 1$; Row 4 ($4J/7 = (1/2, 32/63]$, disjoint from $(8/15, 16/27]$ since $32/63 < 8/15$) gives $4 \cdot \frac{1}{27} \cdot \frac{7}{4} = \frac{7}{27} \le 1$.

Every transformed coefficient is dominated pointwise by (6.6), so integrating the left-hand sides yields
$$\mathcal R_{23} \ge \frac{1}{6}|H_3| = \frac{1}{54}, \qquad \mathcal R_{235} \ge \frac{1}{54} + \frac{7}{270}|H_5| + \frac{2}{45}|L| = \frac{1}{54} + \frac{7}{4860} + \frac{4}{1215} = \frac{113}{4860},$$
$$\mathcal R_{2357} \ge \frac{113}{4860} + |J|\left(\frac{1}{27} - \frac{7}{270}\right) = \frac{113}{4860} + \frac{1}{6480}.$$
Substituting into (6.7) produces the three strictly descending upper bounds in (1.13). $\square$

### 6.3 Explicit Refined 3-Band Piecewise Lower Bounds

To establish the explicit lower bounds in (1.13), we give complete, deterministic, self-contained constructions for $\mathcal S = \{2, 3\}$ and $\mathcal S = \{2, 3, 5\}$ verified verbatim by Script A.6. For any finite prime set $\mathcal S$, write $q_{\mathcal S}(x) := \prod_{p \in \mathcal S} p^{v_p(x)}$ and $u_{\mathcal S}(x) := x / q_{\mathcal S}(x)$. On the full-Haar-measure set of coordinates $x$ with finite $p$-adic valuations for all $p \in \mathcal S$, whenever $d \in \langle \mathcal S \rangle$ satisfies $d \mid x$ the pair $(r / q_{\mathcal S}(x),\, u_{\mathcal S}(x))$ is strictly invariant under $(r, x) \mapsto (r/d, x/d)$, so any sign rule whose flip decision at $(r, x)$ depends solely on $(r / q_{\mathcal S}(x),\, u_{\mathcal S}(x))$ preserves $\mathscr D_d$-covariance for all $d \in \langle \mathcal S \rangle$ automatically.

1. *(Explicit $\{2, 3\}$-covariant lower bound $1083864971 / 2418647040 = 0.4481286244\ldots$)*
   - *Step A (16-band smooth-cutoff baseline $215448143/483729408$):* Let $\chi_5$ be the real quadratic Dirichlet character mod $5$ ($\chi_5(1)=\chi_5(4)=+1$, $\chi_5(2)=\chi_5(3)=-1$, $\chi_5(0)=0$). Write $q(x) = 2^{v_2(x)} 3^{v_3(x)}$. Define the baseline sign at $(r, x)$ by $z_0(r, x) := \chi_5(x)$ when $5 \nmid x$, and $z_0(r, x) := -\lambda(q(x)) h(r / q(x))$ when $5 \mid x$, where $h : (0, \infty) \to \{\pm 1\}$ is a step function. Since $\chi_5(2) = \chi_5(3) = -1$ and $\lambda(q(px)) = -\lambda(q(x))$ for $p \in \{2, 3\}$, $z_0$ is **$\{2, 3\}$-covariant** for every measurable $h$. When $h \equiv +1$, the two $5$-unit triples $(R \equiv 1, 2 \bmod 5)$ contribute $2/5$, while the three triples containing a multiple of $5$ have neighbor-product sum $\chi_5(4)\chi_5(1) + \chi_5(1)\chi_5(2) + \chi_5(3)\chi_5(4) = 1 - 1 - 1 = -1$; multiplying by $-\lambda(q(x))$ gives $+\lambda(q(x))/5$, whose Haar expectation over $\{2,3\}$-smooth $q = 2^i 3^j$ is $\frac{1}{5}\cdot\frac{1}{3}\sum_{m \in \langle 2,3\rangle} \frac{\lambda(m)}{m} = \frac{1}{15}\cdot\frac{1}{(1+1/2)(1+1/3)} = \frac{1}{30}$, yielding baseline correlation $\frac{2}{5} + \frac{1}{30} = \frac{13}{30}$.
     Now let $m_1 < m_2 < \cdots$ list all $\{2, 3\}$-smooth integers and let $A(m) := \sum_{k \le m,\, k \in \langle 2,3\rangle} \lambda(k)$. Changing variables $r = mt$ ($\Pr(q = m) = \frac{1}{3m}$ under Haar measure), flipping $h(t) = -1$ on $(1/n, 1/m]$ (for consecutive smooth integers $m < n$ with $m < 65536$ and $A(m) < 0$, truncating at $B = 65536$) adds exact increment $\frac{-2 A(m)}{15}(\frac{1}{m} - \frac{1}{\min(n, B)})$ to the correlation integral. There are $16$ such intervals, raising the baseline from $13/30$ to $215448143/483729408$ (Script A.6).
   - *Step B (3-band local recoloring $+6469/2361960$):* Fix the base logarithmic band $I := (1/4, 1/3]$, so $I, 2I, 3I \subset (0, 1]$ are disjoint. For each $\tau \in I$ and each center $n \equiv 0 \pmod 6$, allow recoloring the free coprime-to-6 pair $n \pm 1$ at scale $\tau$ (which forces opposite-sign descendants $2n \pm 2$ at scale $2\tau$ and $3n \pm 3$ at scale $3\tau$), while independently optimizing the coprime-to-6 pair $2n \pm 1$ at scale $2\tau$ and the three coprime-to-6 pairs $(3n - 6 \pm 1, 3n \pm 1, 3n + 6 \pm 1)$ at scale $3\tau$; propagate every free-bit decision across all scales via $(r/q, u)$-invariance. Because consecutive centers are spaced by $6$ (so $2n$ by $12$ and $3n$ by $18$), the **starting indices** of the affected 3-point triples ($[n-3, n+1]$ at $\tau$, $[2n-4, 2n+2]$ at $2\tau$, $[3n-9, 3n+7]$ at $3\tau$) are pairwise disjoint across distinct centers (adjacent vertex spans $[n-3, n+3]$, $[2n-4, 2n+4]$, $[3n-9, 3n+9]$ may share at most a single unmodified boundary vertex whose sign is never flipped, so no 3-point triple is affected by two centers), and the scale Jacobian $d \in \{1, 2, 3\}$ on $dI$ cancels the spatial density $1/d$ of centers $dn$. Truncating the valuation check at modulus $M = 933{,}120 = 5 \cdot 2^8 \cdot 3^6$ (skipping an entire center $n$—i.e., leaving its whole 3-band window unmodified at baseline, contributing $0$ to the certified gain—whenever any $5$-multiple coordinate $x$ in its 3-band window—the only coordinates where the baseline $z_0$ queries $v_2(x)$ and $v_3(x)$, since $z_0(r, x) = \chi_5(x)$ directly whenever $5 \nmid x$—has $2^8 \mid x$ or $3^6 \mid x$, and breaking ties lexicographically) defines a deterministic $\{2, 3\}$-covariant law whose exact rational gain over all $M/6$ classes and subintervals of $I$ is $6469/2361960$ (Script A.6), yielding
     $$\alpha_3(\{2, 3\}) \ge \frac{215448143}{483729408} + \frac{6469}{2361960} = \frac{1083864971}{2418647040}.$$

2. *(Explicit $\{2, 3, 5\}$-covariant lower bound $15187/37500 = 0.40498666\ldots$)*
   - *Step A ($\{2, 3, 5\}$-covariant baseline $B_5$ and two-band R8 flip $91/225$):* Define
     $$B_5(x) := (-1)^{v_5(x)} \chi_5\!\left(\frac{x}{5^{v_5(x)}}\right).$$
     Because $\chi_5(2) = \chi_5(3) = -1$ and multiplying by $5$ increments $v_5(x)$ by $1$, $B_5(px) = -B_5(x)$ holds for $p \in \{2, 3, 5\}$, so $z_j = B_5(R+j)$ is **$\{2, 3, 5\}$-covariant**. *(Remark: $B_5$ is **not** all-prime covariant—for instance $\chi_5(11) = +1$, so $B_5(11x) = B_5(x) \ne -B_5(x)$, negating its correlation under $\mathscr D_{11}$.)* Under Haar marking, the two $5$-unit triples contribute $2/5$ while the three triples containing a multiple of $5$ have conditional average $0$ (since $\mathbb E[\chi_5(u)] = 0$ on units mod $5$), giving baseline correlation $2/5$.
     Now let $q(x) = 2^{v_2(x)} 3^{v_3(x)} 5^{v_5(x)}$ and $u(x) = x / q(x)$. Flip the sign of $B_5(x)$ whenever $r/q(x) \in (2/3, 1]$ and $u(x) \equiv \pm 37 \pmod{300}$, and whenever $r/q(x) \in (1/3, 1/2]$ and $u(x) \equiv \pm 19 \pmod{150}$. Because the flip rule depends only on $(r/q(x), u(x))$, it preserves **$\{2, 3, 5\}$-covariance**. On the positive branch, since $38 = 2 \cdot 19$ has $q(38) = 2$ and $u(38) = 19$, the two rules $u(x) \equiv +37 \pmod{300}$ on $r/q(x) \in (2/3, 1]$ and $u(x) \equiv +19 \pmod{150}$ on $r/q(x) \in (1/3, 1/2]$ together flip the adjacent pair $37, 38 \bmod 300$ on the high band $(2/3, 1]$ (affecting triples starting at $35, 36, 37, 38$, whose baseline products are $(-1, +1, +1, -1)$; the two middle triples each undergo two flips and remain $+1$, while the two outer triples flip from $-1$ to $+1$, giving net change $+4$; by contrast, flipping $37 \bmod 300$ alone on $(2/3, 1]$ would negate $(-1, +1, +1)$ for net change $-2$ and correlation $179/450$), while flipping $19 \bmod 150$ on the low band $(1/3, 1/2]$ (affecting triples starting at $17, 18, 19$, whose baseline products are $(+1, +1, -1)$, net change $-2$). Taken alone, this positive two-band branch raises the correlation to $\frac{2}{5} + (\frac{1}{3}\cdot\frac{4}{300} - \frac{1}{6}\cdot\frac{2}{150}) = \frac{181}{450}$. By $B_5(-x) = B_5(x)$, the symmetric negative branch gives identical disjoint increments, raising the correlation to
     $$\frac{2}{5} + 2\left(\frac{1}{3}\cdot\frac{4}{300} - \frac{1}{6}\cdot\frac{2}{150}\right) = \frac{91}{225}.$$
   - *Step B (3-band local recoloring $+61/112500$):* Apply the exact same 3-band local optimization on $I = (1/4, 1/3]$ around centers $n \equiv 0 \pmod 6$ modulo $M = 37{,}500 = 12 \cdot 5^5$, keeping every $5$-multiple fixed at $B_5$ (so all free recolored bits are coprime to $30$ and all propagated flipped coordinates—including their $2$- and $3$-multiples $2n \pm 2, 3n \pm 3$—are coprime to $5$, while $5I = (5/4, 5/3]$ lies above $1$, so propagating every flip by $(r/q, u)$-invariance preserves $\{2, 3, 5\}$-covariance), skipping an entire center $n$ (leaving its 3-band window unmodified at baseline) whenever any coordinate $x$ in its 3-band window has $5^5 \mid x$, and skipping centers whose high-band span $[3n - 9, 3n + 9]$ touches any R8 high-band flip $\{37, 38, 262, 263\} \bmod 300$. Script A.6 evaluates the exact rational sum over all valid residue classes mod $37{,}500$, certifying an additional gain of $61/112500$ and proving
     $$\alpha_3(\{2, 3, 5\}) \ge \frac{91}{225} + \frac{61}{112500} = \frac{15187}{37500}. \quad \square$$

### 6.4 Qualitative Characterization of True Strict Monotonicity

*Proof of Theorem 5(3).* By compactness of the prefix-measure space (Theorem 1(2)), both $\alpha_3(\{2, 3\})$ and $\alpha_3(\{2, 3, 5\})$ are attained. Since every $\{2, 3, 5\}$-covariant family is $\{2, 3\}$-covariant, $\alpha_3(\{2, 3, 5\}) \le \alpha_3(\{2, 3\})$, with equality if and only if some positive maximizer of $\alpha_3(\{2, 3\})$ also satisfies $\mathscr D_5$-covariance.

As a concrete illustration, the explicit $\{2, 3\}$-covariant lower-bound family of Section 6.3 fails $\mathscr D_5$-covariance already at the 1-point marginal for small scales: for $r$ sufficiently small that all auxiliary flips turn off, the 1-point expectation is $\mathbb E[z_0] = 0 + \frac{1}{5}(-\mathbb E[\lambda(q)]) = -\frac{1}{5} \cdot \frac{1}{6} = -\frac{1}{30}$ (since the four non-zero $\chi_5$ classes cancel), whereas after signed 5-decimation $\mathscr D_5$ the 1-point expectation becomes $+\mathbb E[\lambda(q)] = +\frac{1}{6} \ne -\frac{1}{30}$. $\square$

---

## 7. Lean 4.36.0 `--trust=0` Kernel Scope and Open Problems

### 7.1 Exact Machine-Verified Scope and Hypotheses

The Lean 4.36.0 module `lean/FareyGoldbach/OddChowlaDynamicalExtremals.lean` and its signature-locked audit `lean/tests/RouteP30Audit.lean` compile cleanly with `lake env lean --trust=0 -DwarningAsError=true` (zero warnings, zero errors) and pass independent verification by `leanchecker` on both the library module and the audit test (`P30_LOCKED: 58 declarations, 37 theorems, 336 owned constants`, zero `sorry`, zero custom `axiom`, zero `native_decide`, transitive axioms contained in $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$).

For complete transparency, the theorem-by-theorem ledger below accounts for **all 37 public theorems** locked by `RouteP30Audit.lean` in exact source order, listing every theorem's exact formal hypotheses and complete machine-verified conclusion (all integer divisions `/` in Lean's `ℕ` signatures denote floor division $\lfloor \cdot \rfloor$):

| # | Lean Public Theorem | Exact Formal Hypotheses | Exact Machine-Verified Conclusion |
|---:|:---|:---|:---|
| 1 | `oddSumPoly_mul_X_add_one` | $m \in \mathbb N$ | $(X + 1) P_m(X) = X^m + 1$ in $\mathbb F_2[X]$ |
| 2 | `oddSumPoly_eval_one_of_odd` | $m \in \mathbb N$, $\operatorname{Odd} m$ | $P_m(1) = 1$ in $\mathbb F_2$ |
| 3 | `oddSumPoly_comp_pow_mul` | $m, p \in \mathbb N$ | $(X^p + 1) P_m(X^p) = X^{mp} + 1$ in $\mathbb F_2[X]$ |
| 4 | `X_pow_add_one_dvd_mul` | $d, k \in \mathbb N$ | $(X^d + 1) \mid (X^{kd} + 1)$ in $\mathbb F_2[X]$ |
| 5 | `dvd_X_pow_add_one_gcd` | $f \in \mathbb F_2[X]$, $a, b \in \mathbb N$, $f \mid X^a + 1$, $f \mid X^b + 1$ | $f \mid X^{\gcd(a, b)} + 1$ in $\mathbb F_2[X]$ |
| 6 | `dvd_oddSumPoly_comp_pow_of_coprime` | $m, p \in \mathbb N$, $\operatorname{Odd} m$, $\operatorname{Coprime}(p, m)$ | $P_m(X) \mid P_m(X^p)$ in $\mathbb F_2[X]$ |
| 7 | `not_dvd_oddSumPoly_comp_pow_of_not_coprime` | $m, p \in \mathbb N$, $\operatorname{Odd} m$, $\neg\operatorname{Coprime}(p, m)$ | $P_m(X) \nmid P_m(X^p)$ in $\mathbb F_2[X]$ |
| 8 | `dvd_oddSumPoly_comp_pow_iff` | $m, p \in \mathbb N$, $\operatorname{Odd} m$ | $P_m(X) \mid P_m(X^p) \iff \operatorname{Coprime}(p, m)$ in $\mathbb F_2[X]$ |
| 9 | `sporadic_odd_prime_bound` | $m, p, a, N \in \mathbb N$, $\operatorname{Odd} m$, $5 \le m$, $\operatorname{Odd} p$, $1 \le a < m$, $N < m - a$, $pa = mN + 1 \vee pa + 1 = mN$ | $p \le m(m - 3) + 1$ |
| 10 | `isPrimeBool_eq_true_iff` | $n \in \mathbb N$ | $\texttt{isPrimeBool } n = \texttt{true} \iff \operatorname{Prime}(n)$ |
| 11 | `sporadic_classification_m3_to_m11` | None (unconditional) | Five ordered list equalities in `List (ℕ × ℕ × ℕ × ℕ)`: $(\texttt{sporadicPrimesFor } 3 = [(2,2,2,1)]) \wedge (\texttt{sporadicPrimesFor } 5 = [(2,3,3,1),(3,2,3,1),(11,1,4,2)]) \wedge (\texttt{sporadicPrimesFor } 7 = [(2,4,4,1),(3,5,5,1),(5,3,4,2),(11,2,5,3),(13,6,6,2),(29,1,6,4)]) \wedge (\texttt{sporadicPrimesFor } 9 = [(2,5,5,1),(5,2,7,1),(7,4,5,3),(13,7,7,3),(17,8,8,2),(19,1,8,2),(23,2,7,5),(37,1,8,4),(53,8,8,6)]) \wedge (\texttt{sporadicPrimesFor } 11 = [(2,6,6,1),(3,4,7,1),(5,9,9,1),(7,8,8,2),(17,2,9,3),(23,1,10,2),(43,10,10,4),(67,1,10,6),(89,1,10,8)])$ (Table 1) |
| 12 | `dualWeight_nonneg` | $p, h, n \in \mathbb N$, $1 \le p$, $1 \le h$ | $0 \le \texttt{dualWeight } p\,h\,n$ in $\mathbb R$ |
| 13 | `dualWeight_zero` | $p, h \in \mathbb N$, $1 \le p$, $1 \le h$ | $h p \cdot \texttt{dualWeight } p\,h\,0 = 1$ in $\mathbb R$ |
| 14 | `dualWeight_rec` | $p, h, n \in \mathbb N$, $1 \le p$, $1 \le h$ | $h p \cdot \texttt{dualWeight } p\,h\,(n+1) + \texttt{dualWeight } p\,h\,n = p^{-(n+1)}$ in $\mathbb R$ |
| 15 | `dualWeight_one` | $p, h \in \mathbb N$, $1 \le p$, $1 \le h$ | $\texttt{dualWeight } p\,h\,1 = (h - 1)/(p^2 h^2)$ in $\mathbb R$ |
| 16 | `weighted_cover_partial_sum` | $p, h, N \in \mathbb N$, $1 \le p$, $1 \le h$, $q : \mathbb N \to \mathbb R$ | $\sum_{n=0}^N p^{-n} q_n = \sum_{n=0}^N w_n(h p q_n + q_{n+1}) - w_N q_{N+1}$ ($w_n = \texttt{dualWeight } p\,h\,n$) |
| 17 | `tsum_dualWeight` | $p, h \in \mathbb N$, $2 \le p$, $1 \le h$ | $\operatorname{HasSum}(\texttt{dualWeight } p\,h,\, p/((p - 1)(ph + 1)))$ |
| 18 | `single_prime_amplitude_le` | $p, h \in \mathbb N$, $2 \le p$, $1 \le h$, $q : \mathbb N \to \mathbb R$, $\forall n \in \mathbb N,\, 0 \le q_n \le 1$, $\forall n \in \mathbb N,\, 1 \le h p q_n + q_{n+1}$ | $1 - \frac{2(p-1)}{p}\sum_{n=0}^\infty p^{-n} q_n \le \frac{ph - 1}{ph + 1}$ |
| 19 | `sporadic_short_brick_deficit` | $p, h \in \mathbb N$, $2 \le p$, $2 \le h$, $q : \mathbb N \to \mathbb R$, $\forall n \in \mathbb N,\, 0 \le q_n \le 1$, $\forall n \in \mathbb N,\, 1 \le h p q_n + q_{n+1}$, $W, B \in \mathbb R$, $0 \le W \le ph$, $1 \le B$, $W \le B$, and $1 - \frac{W}{ph} \le B(p(hpq_0 + q_1 - 1) + (hpq_1 + q_2 - 1)) + \frac{W}{ph}(hpq_2 + q_3 - 1)$ | $1 - \frac{2(p-1)}{p}\sum_{n=0}^\infty p^{-n} q_n \le \frac{ph-1}{ph+1} - \frac{2(p-1)}{p}(1 - \frac{W}{ph})\frac{h-1}{p^2 h^2 B}$ |
| 20 | `dyadicMinCost_succ_le` | $k, t, x, y, i \in \mathbb N$, $i < 2^k$ | $C_{k+1}(t, x, y) \le ((\lfloor x/2^k \rfloor + t_R : \mathbb N) : \mathbb Z) + C_k(\lfloor x/2^k \rfloor, x \bmod 2^k, i) + C_k(t_R, i, y \bmod 2^k)$ in $\mathbb Z$, where $t_R = (1 + t + \lfloor x/2^k \rfloor + \lfloor y/2^k \rfloor) \bmod 2$ |
| 21 | `exists_dyadicMinCost_succ_eq` | $k, t, x, y \in \mathbb N$ | $\exists i \in \mathbb N,\ i < 2^k \wedge C_{k+1}(t, x, y) = ((\lfloor x/2^k \rfloor + t_R : \mathbb N) : \mathbb Z) + C_k(\lfloor x/2^k \rfloor, x \bmod 2^k, i) + C_k(t_R, i, y \bmod 2^k)$ in $\mathbb Z$, where $t_R = (1 + t + \lfloor x/2^k \rfloor + \lfloor y/2^k \rfloor) \bmod 2$ |
| 22 | `dyadic_three_layer_sharp` | None (unconditional) | $(\forall t, \ell, h \in \mathbb N:\ t<2 \to \ell<8 \to h<8 \to 8 \le 3 C_3(t, \ell, h) + v_{43}(\ell) - v_{43}(h)) \wedge (\exists t, \ell, h \in \mathbb N:\ t<2 \wedge \ell<8 \wedge h<8 \wedge 3 C_3(t, \ell, h) + v_{43}(\ell) - v_{43}(h) = 8)$ (inequality/equality in $\mathbb Z$) |
| 23 | `dyadic_w21_slack_dvd_seven` | None (unconditional) | $(\forall t, \ell, h \in \mathbb N:\ t<2 \to \ell<8 \to h<8 \to 0 \le 21 C_3(t,\ell,h) - 72 - q_{21}(0,t,\ell,h) \wedge (7 : \mathbb Z) \mid (21 C_3(t,\ell,h) - 72 - q_{21}(0,t,\ell,h))) \wedge (\forall s, a, b, c, \ell, i, h \in \mathbb N:\ s<3 \to a,b,c<2 \to \ell,i,h<8 \to 0 \le \Delta \wedge (7 : \mathbb Z) \mid \Delta)$, where the nonnegativity and divisibility assertions on the base residuals and local slacks $\Delta$ hold in $\mathbb Z$ (all indices in $\mathbb N$), with $\Delta := 21\cdot((a+b : \mathbb N) : \mathbb Z) + q_{21}(s,a,\ell,i) + q_{21}(s,b,i,h) + u_{21}(s,8a+\ell) - u_{21}(s,8c+h) - q_{21}((s+1)\bmod 3, (1+a+b+c)\bmod 2, \lfloor(8a+\ell)/2\rfloor, \lfloor(8c+h)/2\rfloor) \in \mathbb Z$ |
| 24 | `dyadic_diag_exact` | $k \in \mathbb N$, $1 \le k$ | $C_k(1, 0, 0) = \lfloor(3\cdot 2^k - 3)/7\rfloor \wedge (\forall i \in \mathbb N,\, i < 2^k \to C_k(1, 0, 0) \le C_k(1, i, i))$ (in $\mathbb Z$) |
| 25 | `dyadic_global_min_exact` | $k \in \mathbb N$, $1 \le k$ | $(\forall t, x, y \in \mathbb N:\ t<2 \to x<2^k \to y<2^k \to m_k \le C_k(t, x, y)) \wedge (\exists t, x, y \in \mathbb N:\ t<2 \wedge x<2^k \wedge y<2^k \wedge C_k(t, x, y) = m_k)$ in $\mathbb Z$, where $m_k := \lfloor(3\cdot 2^k - 3)/7\rfloor - \lfloor k/3 \rfloor$ |
| 26 | `dyadic_global_min_recurrence` | $k \in \mathbb N$ | $m_{k+3} = m_k + 3\cdot 2^k - 1$ in $\mathbb Z$ (with $m_k = \lfloor(3\cdot 2^k - 3)/7\rfloor - \lfloor k/3 \rfloor$) |
| 27 | `dyadic_cost_rate_tendsto` | None (unconditional) | $(\lfloor(3\cdot 2^k - 3)/7\rfloor - \lfloor k/3 \rfloor)/2^k \to 3/7$ in $\mathbb R$ as $k \to \infty$ ($k \in \mathbb N$) |
| 28 | `delete32` | None (unconditional) | `(List.range 32).all deleteOK = true` (no 5-bit deletion increases $G$ or $D_3 + G$) |
| 29 | `alpha3_three_telescoping_bound` | $p : \mathbb N \to \mathbb R$, $V_1 \in \mathbb R$, $\forall n \in \mathbb N,\, 0 \le p_n \le 1$, $V_1 \le 3p_0$, and $\forall M \in \mathbb N$, $\sum_{j<M} 3^{-(2j+1)} - V_1 \le \sum_{j<M}(3^{-2j} p_{2j+1} + 3^{-(2j+1)} p_{2j+2})$ | $1 - \frac{4}{3}\sum_{n=0}^\infty 3^{-n} p_n \le \frac{5}{6}$ |
| 30 | `alpha5_five_recurrence_bound` | $F : \mathbb N \to \mathbb R$, $S \in \mathbb R$, $\forall n \in \mathbb N,\, 0 \le F_n$, $\forall n \in \mathbb N,\, \frac{103}{625} + \frac{1}{625}F_{n+1} \le F_n$, $F_0/5 \le S$ | $1 - \frac{8}{5} S \le \frac{1847}{1950}$ |
| 31 | `alpha5_five_eight_tiles_exact` | None (unconditional) | Eight equalities $\texttt{simTile5 } a\,b\,c = (\texttt{anchorState5 } b\,c,\text{cost})$ in $\mathbb N \times \mathbb Z$ for binary natural parameters $a,b,c \in \{0,1\} \subset \mathbb N$ with integer costs $(0,0,0)\mapsto 103$, $(0,0,1)\mapsto 98$, $(0,1,0)\mapsto 105$, $(0,1,1)\mapsto 102$, $(1,0,0)\mapsto 106$, $(1,0,1)\mapsto 101$, $(1,1,0)\mapsto 106$, $(1,1,1)\mapsto 103$ ($\text{cost} \in \mathbb Z$); `((List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c => decide ((simTile5 a b c).2 + anchorPot5 b c - anchorPot5 a b = 103 ∧ isOneTile5 b c 0 = decide (b = 1))) = true`; and $1 - (8/25)\cdot(103/624) = 1847/1950$ in $\mathbb Q$ |
| 32 | `ledger_four_tier_exact` | None (unconditional) | $(360+28+64 = 452) \wedge (452+3 = 455) \wedge (\texttt{ledgerUpp } 360 \cdot 72576 = 41395 \cdot \texttt{ledgerDen}) \wedge (\texttt{ledgerUpp } 452 \cdot 1632960 = 931307 \cdot \texttt{ledgerDen}) \wedge (\texttt{ledgerUpp } 455 \cdot 2612736 = 1490087 \cdot \texttt{ledgerDen}) \wedge (54+7+18 \le 81) \wedge (21+6 = 27) \wedge (\texttt{ledgerUpp } 455 < \texttt{ledgerUpp } 452) \wedge (\texttt{ledgerUpp } 452 < \texttt{ledgerUpp } 360) \wedge (\texttt{ledgerUpp } 360 \cdot 7 < 4 \cdot \texttt{ledgerDen})$ in $\mathbb N$ |
| 33 | `three_point_four_tier_real_bounds` | $R_{23}, R_{235}, R_{2357} \in \mathbb R$, $1/54 \le R_{23}$, $113/4860 \le R_{235}$, $113/4860 + 1/6480 \le R_{2357}$ | $(4/7 - 1/1152 - R_{23}/96 \le 41395/72576) \wedge (4/7 - 1/1152 - R_{235}/96 \le 931307/1632960) \wedge (4/7 - 1/1152 - R_{2357}/96 \le 1490087/2612736) \wedge (1490087/2612736 < 931307/1632960) \wedge (931307/1632960 < 41395/72576) \wedge (41395/72576 < 4/7)$ in $\mathbb R$ |
| 34 | `five_point_seven_eleven_coupling` | None (unconditional) | $(\texttt{count711 } 20 = 7) \wedge (\texttt{count711 } 24 = 2) \wedge (\texttt{count711 } 25 = 2) \wedge (\texttt{count711 } 26 = 1) \wedge (\texttt{count711 } 27 = 2) \wedge (\texttt{count711 } 28 = 0) \wedge (2888+480+66+28 = 3462) \wedge (4/(63\cdot 77\cdot 3462) = 2/8397081) \wedge (10/11 - 2/8397081 < 10/11) \wedge (10/11 < 922375/966306)$ (rational conjuncts in $\mathbb Q$) |
| 35 | `dualWeight_seven_three_ge` | $n \in \mathbb N$ | $(2/63)\cdot 7^{-n} \le \texttt{dualWeight } 7\,3\,n$ in $\mathbb R$ |
| 36 | `refined_bounds_and_intervals_exact` | None (unconditional) | $(91/225 < 1083864971/2418647040) \wedge (1083864971/2418647040 < 41395/72576) \wedge (181/450 < 15187/37500) \wedge (15187/37500 < 931307/1632960) \wedge (1045/1536 < 1406/2047) \wedge (3449/4374 < 1725/2186) \wedge (922375/966306 < 15373/16105) \wedge (15373/16105 - 922375/966306 < 12/1000000)$ in $\mathbb Q$ |
| 37 | `no_scalar_sign_flip_two_three` | $a, b \in \mathbb N$, $1 \le a + b$ | $2^a \ne 3^b$ |

*Paper and script bridges outside the Lean kernel:* Measure-theoretic and analytic bridges—extraction/compactness/gating/stationary collapse and the ergodic scalar step (§2), identification of arithmetic `colWeight`/`maxColCount` with $\operatorname{supp}(Q_{m,p})$, CRT non-uniformity, and Dirichlet branches (§3), the actual-block expectation $H_k$ and $\alpha_3(\{2\}) = 4/7$ (§4.1), the paired-layer expectation inequality for $p=3$ (§4.2), the 4-window measure bridge for $\{7, 11\}$ (§5.3), and the dual-budget integration and 3-band piecewise lower-bound constructions (§6)—are proved in the text of Sections 2–6. Independent finite-state computations—the $2^{17}$-state $p=5$ Bellman–Ford potential (Script A.2), the $p \in \{2, 3, 11\}$ 5-point brackets (Script A.4), the depth-6/7 multi-prime seam exclusions (Script A.5), and the 3-band rational integrals (Script A.6), alongside cross-checks in Scripts A.1 and A.3—are reproduced verbatim by the six self-contained scripts in Appendix A.

### 7.2 Open Problems

1. **The Full-Scale Chowla Limit ($\inf_{\mathcal S} \alpha_3(\mathcal S) \stackrel{?}{=} 0$).** Does $\lim_{\mathcal S \uparrow \mathcal P} \alpha_3(\mathcal S) = 0$? By Theorem 1, a proof of $\inf_{\mathcal S}\alpha_3(\mathcal S) = 0$ implies the consecutive-shift $(0, 1, 2)$ full-scale 3-point Chowla conjecture, whereas a uniform positive lower bound yields an all-prime, 2-point orthogonal, zero-log-Banach continuous countermodel.
2. **True Strict Multi-Prime Monotonicity and the $1/2$ Threshold.** Determine whether $\alpha_3(\{2, 3\}) < 1/2$ and whether any positive $\{2, 3\}$-extremal family extends to $\mathscr D_5$ (Theorem 5(3)).
3. **Exact Closed Forms for $\alpha_5(\{2\}), \alpha_5(\{3\}), \alpha_5(\{11\})$ and $\alpha_7(\{7\})$.** Close the remaining three coprime sporadic 5-point brackets—especially $\alpha_5(\{11\})$ (width $< 1.12 \times 10^{-5}$)—and extend the signed-potential method of $\alpha_5(\{5\}) = 1847/1950$ to general divisible primes $p \mid m$.

---

## Appendix A. Self-Contained Executable Verification Scripts

The six self-contained scripts below reproduce verbatim the dyadic $U^{(7)}/U^{(21)}/4/3/A_3/E_3$ checks (A.1), the $2^{17}$-state $p=5$ potential and 8 anchor transitions (A.2), the $\{7,11\}$ 28-bit DFS, period-44 witness, and $m \in \{3,5,7,9,11\}$ coprime sporadic lists (A.3), the $p \in \{2,3,11\}$ 5-point brackets (A.4), the depth-6/7 multi-prime seam exclusions (A.5), and the 3-band piecewise lower-bound integrals (A.6) (pure Python 3 for A.1, A.3, A.5, A.6; NumPy 1.x/2.x for A.2 and A.4; the 32-pattern 5-bit deletion check `delete32` for $\alpha_3(\{3\}) = 5/6$ is verified directly inside Lean).

### Script A.1: All-Depth Dyadic $U^{(7)}$, $U^{(21)}$ (mod-7 Check), 128-State $4/3$, Envelopes, and $A_3/E_3$ Verifier

```python
from itertools import product

U7 = [
    (8, 1, 7, 0, 6, -1, 1, 1, 5, 5, 5, -2, 0, -3, -2, -2),
    (-1, 0, 3, 1, -1, -1, 5, 4, -1, 0, 1, -1, -7, -7, -2, -3),
    (0, -2, 3, -2, 0, 0, 9, 5, 0, -2, 3, -2, 0, 0, 9, 5),
]
U21 = [
    (7, -14, 12, -9, 15, -6, -17, -38, -6, -6, -3, -24, 0, -21, -17, -38),
    (17, 12, 0, 11, 15, 12, 9, 12, 17, 12, 3, 14, 3, 0, 3, 6),
    (-15, -6, 0, 0, -15, -9, 12, 6, -15, -6, 0, 0, -15, -9, 26, 20),
]
lo = [(0,) * 8, (1, 0, -1, 1, -2, -2, -3, -2), (0, 2, -3, 2, 0, 0, -9, -5)]
hi = [(2,) * 8, (10, 9, 8, 3, 7, 7, 2, 0), (9, 11, 6, 7, 9, 9, 0, 0)]

def step(A, E, n, w=1, U=None):
    out = {}
    for a, b, c, l, h in product(range(2), range(2), range(2),
                                 range(n), range(n)):
        x, y = n * a + l, n * c + h
        v = w * (a + b) + min(A[a, l, i] + E[b, i, h] for i in range(n))
        if U is not None:
            v, x, y = v + U[x] - U[y], x // 2, y // 2
        key = (1 ^ a ^ b ^ c, x, y)
        out[key] = min(out.get(key, v), v)
    return out

C = [{(t, 0, 0): 0 for t in range(2)}]
S = list(product(range(2), range(8), range(8)))
for k in range(1, 7):
    C.append(step(C[-1], C[-1], 2 ** (k - 1)))
    d = (3 * 2 ** k - 3) // 7
    assert C[k][1, 0, 0] == min(C[k][1, i, i] for i in range(2 ** k)) == d
    assert min(C[k].values()) == d - k // 3

v3 = (0, -2, -1, -3, 0, -2, -1, -3)
assert min(3 * C[3][t, l, h] + v3[l] - v3[h] for t, l, h in S) == 8

for w, U in [(7, U7), (21, U21)]:
    F = lambda s, q: step(q, q, 8, w, U[s])
    B = {v: w * C[3][v] - 24 * w // 7 for v in S}
    R = F(2, F(1, F(0, B)))
    q0 = {v: min(B[v], R[v]) for v in S}
    q1 = F(0, q0); q2 = F(1, q1); R2 = F(2, q2)
    assert all(R2[v] >= q0[v] for v in S)
    if w == 7:
        assert all(l <= 0 <= h for l, h in zip(lo[0], hi[0]))
        assert [min(Q[1, i, i] for i in range(8))
                for Q in (q0, q1, q2)] == [-3, -6, -5]
        assert [min(Q[t, l, h] + lo[s][h] - hi[s][l] for t, l, h in S)
                for s, Q in enumerate((q0, q1, q2))] == [-12, -15, -14]
        assert all(lo[(s + 1) % 3][j // 2] <= lo[s][j % 8] + u and
                   hi[s][j % 8] + u <= hi[(s + 1) % 3][j // 2] + 7 * (s == 2)
                   for s, row in enumerate(U) for j, u in enumerate(row))
    if w == 21:
        qs = (q0, q1, q2)
        assert all((B[v] - q0[v]) >= 0 and (B[v] - q0[v]) % 7 == 0
                   for v in S)
        for s in range(3):
            for a, b, c, l, i, h in product(
                range(2), range(2), range(2), range(8), range(8), range(8)
            ):
                lhs = (21 * (a + b) + qs[s][a, l, i] + qs[s][b, i, h]
                       + U[s][8 * a + l] - U[s][8 * c + h])
                rhs = qs[(s + 1) % 3][1 ^ a ^ b ^ c,
                                      (8 * a + l) // 2, (8 * c + h) // 2]
                assert lhs >= rhs and (lhs - rhs) % 7 == 0

A = [{(t, l, h): C[6][t, 8 * l, 8 * h] - 27 for t, l, h in S}]
E = [{(t, l, h): C[6][t, 8 * l, 8 * h + 3] - 25 for t, l, h in S}]
for k in range(3):
    A.append(step(A[k], A[k], 8 * 2 ** k))
    E.append(step(A[k], E[k], 8 * 2 ** k))
assert all(A[3][t, 8 * l, 8 * h] == A[0][t, l, h] + 3 and
           E[3][t, 8 * l, 8 * h + 3] == E[0][t, l, h] + 2 for t, l, h in S)
assert ([A[k][1, 0, 0] for k in range(3)]
        == [E[k][1, 0, h] for k, h in enumerate([1, 3, 5])] == [0, 0, 1])
print("Script A.1 PASSED")
```

### Script A.2: $2^{17}$-State $\alpha_5(\{5\}) = 1847/1950$ Potential and Four-Tile / Eight-Transition Verifier

```python
from fractions import Fraction as F
from itertools import product
import numpy as np

S = np.arange(1 << 17, dtype=np.int32)
par = np.array([bin(i).count("1") & 1 for i in range(16)], dtype=np.int32)

def transitions(level, first=False):
    out = []
    for bit in (0, 1):
        target = S.copy()
        cost = (S & 1) ^ bit
        for i in range(level + 1):
            shift = 4 * i
            hist = (S >> shift) & 15
            cost += par[hist] ^ bit ^ (i & 1)
            target = (target & ~(15 << shift)) | (
                (((hist << 1) | bit) & 15) << shift)
        if first:
            cost -= (S >> 16) ^ bit
            target = (target & 65535) | (bit << 16)
        out.append((target, cost))
    return out

ordinary = [transitions(i) for i in range(4)]
events = [transitions(3, True)] + [
    ordinary[sum(t % (5 ** i) == 0 for i in (1, 2, 3))]
    for t in range(1, 625)
]

def transfer(v):
    for (a, ca), (b, cb) in reversed(events):
        v = np.minimum(v[a] + ca, v[b] + cb)
    return v

v = np.zeros_like(S)
for _ in range(2):
    v = np.minimum(v, transfer(v) - 103)
assert int(v.min()) == -7 and bool(np.all(transfer(v) >= v + 103))

states = {(0, 0): 4112, (0, 1): 0, (1, 0): 65552, (1, 1): 65536}
pairs = {
    (0, 0): (*range(20, 446, 25), 475, 500, 545, 570, 595, 619),
    (0, 1): tuple(range(20, 596, 25)),
    (1, 0): (0, 25, *range(70, 596, 25), 619),
    (1, 1): (0, 25, *range(70, 596, 25)),
}
assert ([int(v[states[a, b]]) for a, b in product((0, 1), repeat=2)]
        == [-6, -1, -3, 0])
costs = []
for a, b, c in product((0, 1), repeat=3):
    ones = {s + i for s in pairs[b, c] for i in (0, 1)}
    start = at = states[a, b]
    total = 0
    assert int(0 in ones) == b
    for i, ev in enumerate(events):
        to, co = ev[int(i in ones)]
        total += int(co[at])
        at = int(to[at])
    assert at == states[b, c] and total + int(v[at]) - int(v[start]) == 103
    costs.append(total)
assert costs == [103, 98, 105, 102, 106, 101, 106, 103]
assert 1 - F(8, 25) * F(103, 624) == F(1847, 1950)
print("Script A.2 PASSED: alpha_5({5}) = 1847/1950")
```

### Script A.3: Five-Point $\{7, 11\}$ Empty Intersection, Period-44 Witness, and Complete Sporadic Tables

```python
from fractions import Fraction as F
from math import gcd, isqrt

def quotient5(p):
    a = sum(1 << (p * j) for j in range(5))
    out = []
    for i in range(4 * (p - 1), -1, -1):
        if (a >> (i + 4)) & 1:
            out.append(i); a ^= 31 << i
    assert a == 0
    return tuple(out)

Q7, Q11 = quotient5(7), quotient5(11)
cols7 = [tuple(i for i in Q7 if i % 7 == r) for r in range(7)]
assert [len(c) for c in cols7] == [3, 2, 2, 3, 2, 3, 2]
cols11 = [tuple(i for i in Q11 if i % 11 == r) for r in range(11)]
assert [len(c) for c in cols11] == [1, 4, 1, 1, 1, 1, 4, 1, 1, 1, 1]
A = {max(c) for c in cols7 if len(c) == 3}
B = {a % 7 for a in A}
assert A == {14, 19, 24} and not any((b + 1) % 7 in B for b in B)
gap = {7 * d + a - b for d in (3, 4) for a in A for b in A
       if (7 * d + a - b) % 3 == 1}
assert gap == {16, 28, 31}
mask = sum(1 << i for i in Q11)

def count(n):
    def visit(x, f, j):
        while j < n and 11 * j + 40 < x:
            g = 1 ^ (bin((f >> (11 * j)) & mask).count("1") & 1)
            if g and j % 7 not in B:
                return 0
            j += 1
        if j == n:
            return 1
        return sum(visit(x + d, f | (1 << x), j)
                   for d in gap if (x + d) % 7 in B)
    return sum(visit(x, 0, 0) for x in range(max(gap)) if x % 7 in B)

assert [count(n) for n in (20, 24, 25, 26, 27, 28)] == [7, 2, 2, 1, 2, 0]
assert all(sum((11 * j + a) % 44 == 34 for a in Q11) % 2 == 1
           for j in range(4))
assert 1 - F(20, 11) * (F(1, 44) + F(1, 120)) == F(685, 726) > F(10, 11)
sites = (2642 + 245 + 1) + (409 + 70 + 1) + (55 + 10 + 1) + 28
assert sites == 3462 and F(4, 63 * 77 * sites) == F(2, 8397081)

def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

EXPECTED = {
    3: [(2, 2, 2, 1)],
    5: [(2, 3, 3, 1), (3, 2, 3, 1), (11, 1, 4, 2)],
    7: [(2, 4, 4, 1), (3, 5, 5, 1), (5, 3, 4, 2),
        (11, 2, 5, 3), (13, 6, 6, 2), (29, 1, 6, 4)],
    9: [(2, 5, 5, 1), (5, 2, 7, 1), (7, 4, 5, 3),
        (13, 7, 7, 3), (17, 8, 8, 2), (19, 1, 8, 2),
        (23, 2, 7, 5), (37, 1, 8, 4), (53, 8, 8, 6)],
    11: [(2, 6, 6, 1), (3, 4, 7, 1), (5, 9, 9, 1),
         (7, 8, 8, 2), (17, 2, 9, 3), (23, 1, 10, 2),
         (43, 10, 10, 4), (67, 1, 10, 6), (89, 1, 10, 8)],
}
for m, target in EXPECTED.items():
    scat = []
    for p in range(2, max(2, m * (m - 3) + 1) + 1):
        if is_prime(p) and gcd(m, p) == 1:
            u = pow(p, -1, m); a = min(u, m - u); h = m - a
            eps = 1 if u == a else -1
            assert (p * a - eps) % m == 0
            N = (p * a - eps) // m
            if N < h:
                scat.append((p, u, h, N))
    assert scat == target
print("Script A.3 PASSED")
```

### Script A.4: Five-Point Coprime Sporadic Brackets ($p = 2$ Free-Boundary DP; $p = 3, 11$ Defect Automata)

```python
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
import numpy as np

def popcount_parity(arr):
    x = arr.copy()
    x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1
    return (x & 1).astype(np.uint16)

def layer_cost_5_2(k):
    close, last = defaultdict(list), {}
    for n in range(k):
        for j in range(1 << (k - n)):
            edge = tuple((j + i) << n for i in range(5))
            end = edge[-1]
            close[end].append((edge, n & 1))
            for t in edge:
                last[t] = max(last.get(t, 0), end)
    active, best = [], np.zeros(1, dtype=np.uint16)
    for t in sorted(last):
        active.append(t)
        best = np.concatenate((best, best))
        if close[t]:
            ids = np.arange(len(best), dtype=np.uint32)
            for edge, flip in close[t]:
                mask = sum(1 << active.index(i) for i in edge)
                best += popcount_parity(ids & mask) ^ flip
        for q in range(len(active) - 1, -1, -1):
            if last[active[q]] == t:
                active.pop(q)
                best = best.reshape(-1, 2, 1 << q).min(axis=1).ravel()
    return int(best[0])

assert ([layer_cost_5_2(k) for k in range(1, 12)]
        == [0, 0, 1, 3, 7, 17, 37, 76, 156, 318, 641])
x512 = int(
    "46292928c7bc629298018a5494c7bc629292a54bdf78deef637b1ef194bdf7de"
    "9528c7bc6525eef18a4a4a4a31eef630018a5494c7bc6292928c518a4a4a4a31",
    16,
)
w512 = [sum((n & 1) ^ (sum((x512 >> (((j + i) << n) % 512)) & 1
            for i in range(5)) & 1) for j in range(512 >> n))
        for n in range(10)]
assert w512 == [75, 44, 23, 10, 5, 3, 1, 1, 1, 0]
assert 1 - (sum(w512[:-1]) + F(2, 3)) / 512 == F(1045, 1536)
assert 1 - F(641, 2047) == F(1406, 2047)

def check_defect(p, k, price, start, nblocks, expected):
    a = sum(1 << (p * j) for j in range(5))
    Q = []
    for j in range(4 * (p - 1), -1, -1):
        if (a >> (j + 4)) & 1:
            Q.append(j); a ^= 31 << j
    assert a == 0
    H = max(Q); w = H // p + 1; full = (1 << w) - 1; T = p ** (k - 1)
    def mask(t):
        out = 0
        for i in range(k - 1):
            out |= (full if t % p else full >> 1) << (i * w)
            t //= p
        return out
    def pack(x, m, inverse=False):
        ans = np.zeros_like(x); j = 0
        for i in range(k - 1):
            b = (m >> (i * w)) & full
            if inverse:
                ans |= ((x >> j) & b) << (i * w)
            else:
                ans |= ((x >> (i * w)) & b) << j
            j += b.bit_count()
        return ans
    @cache
    def edges(m, M, d, r):
        S = pack(np.arange(1 << m.bit_count(), dtype=np.int32), m, True)
        out = []
        for bit in (0, 1):
            to = S.copy(); b = np.full_like(S, bit); c = b.copy()
            for i in range(min(d + 1, k - 1)):
                emit = i < d
                res = ((0 if emit else r) - 4) % p
                A = sum(1 << ((H - a) // p) for a in Q if a % p == res)
                shift = w * i
                u = ((S >> shift) & full) ^ (A * b)
                if emit:
                    b = 1 ^ (u & 1); c += b; u >>= 1
                to = (to & ~(full << shift)) | (u << shift)
            assert not np.any(to & ~M)
            out.append((pack(to, M), c.astype(np.int8)))
        return tuple(out)
    schedule = []
    for t in range(1, T + 1):
        d, u = 0, t
        while d < k - 1 and u % p == 0:
            d += 1; u //= p
        schedule.append(edges(mask(t - 1), mask(t), d,
                              0 if d == k - 1 else u % p))
    num, den = price.numerator, price.denominator
    def block(v, keep=False):
        choices = []
        for (a, c), (b, d) in reversed(schedule):
            l = v[a] + np.multiply(c, den, dtype=np.int32)
            r = v[b] + np.multiply(d, den, dtype=np.int32)
            if keep:
                choices.append(np.packbits(l > r, bitorder="little"))
            v = np.minimum(l, r)
        return v, choices[::-1]
    v = np.zeros(1 << mask(0).bit_count(), dtype=np.int32)
    for _ in range(20):
        z = block(v)[0] - num
        if np.all(z >= v):
            break
        v = np.minimum(v, z)
    else:
        raise AssertionError("block potential")
    _, choices = block(v, True)
    at, word = start, []
    for _ in range(nblocks):
        for E, q in zip(schedule, choices):
            bit = (int(q[at >> 3]) >> (at & 7)) & 1
            word.append(bit); at = int(E[bit][0][at])
    assert at == start
    a = word[3:] + word[:3]; counts = []
    for _ in expected:
        N = len(a); counts.append(sum(a))
        a = [1 ^ (sum(a[(p * j + s) % N] for s in Q) & 1)
             for j in range(N // p if N % p == 0 else N)]
    assert counts == expected and F(sum(counts[:k]), nblocks) == price
    disc = price / T + F(1, p ** k) / (1 - F(1, p * p))
    return 1 - F(2 * (p - 1), p) * disc, 1 - F(2 * (p - 1)) * price / (p ** k - 1)

assert check_defect(
    3, 7, F(461, 4), 2045, 12, [871, 356, 106, 34, 12, 4, 0, 4, 0, 4]
) == (F(3449, 4374), F(1725, 2186))
assert check_defect(
    11, 5, F(366), 3777, 17, [5498, 673, 46, 5, 0, 17, 0, 17]
) == (F(922375, 966306), F(15373, 16105))
print("Script A.4 PASSED")
```

### Script A.5: Three-Point Depth-6 and Depth-7 Multi-Prime Seam Verifier (Table 3 & Auxiliary Bounds)

```python
from collections import defaultdict
from functools import cache
from itertools import product

U = [
    (7, -14, 12, -9, 15, -6, -17, -38, -6, -6, -3, -24, 0, -21, -17, -38),
    (17, 12, 0, 11, 15, 12, 9, 12, 17, 12, 3, 14, 3, 0, 3, 6),
    (-15, -6, 0, 0, -15, -9, 12, 6, -15, -6, 0, 0, -15, -9, 26, 20),
]

def step(A, n, w=1, u=None):
    out = {}
    for a, b, c, l, h in product(range(2), range(2), range(2),
                                 range(n), range(n)):
        x, y = n * a + l, n * c + h
        v = w * (a + b) + min(A[a, l, i] + A[b, i, h] for i in range(n))
        if u is not None:
            v, x, y = v + u[x] - u[y], x // 2, y // 2
        key = (1 ^ a ^ b ^ c, x, y)
        out[key] = min(out.get(key, v), v)
    return out

C = [{(t, 0, 0): 0 for t in range(2)}]
for k in range(1, 8):
    C.append(step(C[-1], 1 << (k - 1)))

def T(s, A):
    return step(A, 8, 21, U[s])

base = {key: 21 * v - 72 for key, v in C[3].items()}
trial = T(2, T(1, T(0, base)))
q0 = {key: min(v, trial[key]) for key, v in base.items()}
q1 = T(0, q0); q2 = T(1, q1); q = (q0, q1, q2)
phi = [0] * 8; slack = {}
for k in range(3, 8):
    n = 1 << k; slack[k] = {}
    for (t, l, h), v in C[k].items():
        J = (21 * v - 9 * n + phi[l] - phi[h]
             - q[k % 3][t, l >> (k - 3), h >> (k - 3)])
        assert J >= 0 and J % 7 == 0
        slack[k][t, l, h] = J // 7
    phi = [phi[j % n] + U[k % 3][j >> (k - 3)] for j in range(2 * n)]

@cache
def half(k, t, L, H):
    if k == 0:
        return (t,)
    n = 1 << (k - 1)
    a, l = divmod(L, n); c, h = divmod(H, n); b = 1 ^ a ^ c ^ t
    return tuple(
        u | (v << n)
        for i in range(n)
        if a + b + C[k - 1][a, l, i] + C[k - 1][b, i, h] == C[k][t, L, H]
        for u in half(k - 1, a, l, i)
        for v in half(k - 1, b, i, h)
    )

def records(k, e):
    for (t, l, h), v in slack[k].items():
        if v <= e:
            for f in half(k, t, l, h):
                yield f | ((h & 1) << (1 << k)), l, h

Q = {4: (0, 1, 3, 5, 6), 5: (0, 1, 3, 4, 5, 7, 8),
     7: (0, 1, 3, 4, 6, 8, 9, 11, 12)}
def support(d, diff):
    return tuple(3 * j + i for j in range(d) for i in (0, 1)) if diff else Q[d]
@cache
def pack(d):
    return tuple(sum(((w >> (j * d)) & 1) << j for j in range(3))
                 for w in range(1 << (2 * d + 1)))
def image(f, d, L, diff=False):
    w = 0
    for i in support(d, diff):
        w ^= f >> i
    out = 0; tab = pack(d)
    for j in range(0, L, 3):
        out |= tab[w & (len(tab) - 1)] << j; w >>= 3 * d
    return out & ((1 << L) - 1)

def pieces(k, d, L, e, diff=False):
    n = 1 << k; Qd = support(d, diff)
    width = (n - 1 - max(Qd)) // d + 1
    masks = [[sum(1 << (d * j + i - start) for i in Qd
                  if start <= d * j + i < start + n)
              for j in range(width, L)] for start in (0, n)]
    @cache
    def sig(f):
        u, v = (sum(((f & m).bit_count() & 1) << j
                    for j, m in enumerate(ms)) for ms in masks)
        return image(f, d, width, diff), u, v
    A, B = defaultdict(set), defaultdict(set)
    for f, l, h in records(k, e):
        pre, u, v = sig(f); A[pre].add((h, u)); B[l].add(v)
    return A, B, width

A, B, a = pieces(6, 2, 38, 0, True)
P, R, b = pieces(6, 3, 38, 0, True)
assert (a, b) == (30, 19)
ma, mb = (1 << a) - 1, (1 << b) - 1
v2 = {p: {u ^ v for h, u in ps for v in B[h]}
      for p, ps in A.items() if p & mb in P}
assert all((y >> a) not in v2.get(y & ma, ())
           for p in {x & mb for x in v2}
           for h, u in P[p] for v in R[h]
           for y in (p | ((u ^ v) << b),))

W = {f for f, _, _ in records(6, 2)}
A_e = {image(f, 2, 20, True) for f in W}
B_e = {image(f, 3, 14, True) for f in W}
assert (len(W), len(A_e), len(B_e)) == (9595, 281, 685)
assert not any(image(f, 3, 20, True) in A_e
               and image(f, 4, 14, True) in B_e for f in W)

D4 = {image(f, 4, 31) ^ ((1 << 31) - 1) for f, _, _ in records(7, 2)}
assert len(D4) == 2100
for p, e, expected in [(5, 1, (208634, 246, 93)),
                       (7, 2, (206474, 7304, 2235))]:
    A, B, n = pieces(7, p, 31, e)
    V = {(h, (z >> n) ^ u) for z in D4
         for h, u in A.get(z & ((1 << n) - 1), ())}
    assert (sum(map(len, A.values())), sum(map(len, B.values())),
            len(V)) == expected
    assert all(v not in B[h] for h, v in V)
print("Script A.5 PASSED")
```

### Script A.6: Explicit Three-Band Piecewise Lower Bounds ($\{2, 3\}$ and $\{2, 3, 5\}$)

```python
from fractions import Fraction as F
from functools import cache
from itertools import product

chi = (0, 1, -1, -1, 1)
I = (F(1, 4), F(1, 3))
B = 65536
smooth = sorted((2 ** i * 3 ** j, (-1) ** (i + j))
                for i in range(18) for j in range(18)
                if 2 ** i * 3 ** j <= 2 * B)
bands, baseline, a = [], F(13, 30), 0
for (m, s), (n, _) in zip(smooth, smooth[1:]):
    if m >= B:
        break
    a += s
    if a < 0:
        n = min(n, B); bands.append((m, n))
        baseline += F(-2 * a, 15) * (F(1, m) - F(1, n))
assert len(bands) == 16 and baseline == F(215448143, 483729408)

def B5(x):
    s = 1
    while x % 5 == 0:
        x //= 5; s = -s
    return s * chi[x % 5]

def score(z):
    return sum(a * b * c for a, b, c in zip(z, z[1:], z[2:]))

def pair(z, c, u, v):
    return (z[c - 2] * (z[c - 3] + z[c]) * u
            + z[c + 2] * (z[c] + z[c + 3]) * v + z[c] * u * v)

def search(triple):
    M = 37500 if triple else 933120
    @cache
    def base(d, x):
        if triple:
            return (B5(x) if x % (5 ** 5) else 0), ()
        if x % 5:
            return chi[x % 5], ()
        q, s = 1, -1
        for p, c in ((2, 8), (3, 6)):
            e = 0
            while e < c and x % p == 0:
                x //= p; e += 1
            if e == c:
                return 0, ()
            q *= p ** e; s *= (-1) ** e
        ivs = tuple(
            (max(I[0], F(q, d * n)), min(I[1], F(q, d * m)))
            for m, n in bands if 3 * q <= d * n and 4 * q >= d * m
        )
        return s, ivs
    def options(z, c, x):
        return product(*[((z[c + j],) if triple and (x + j) % 5 == 0
                          else (-1, 1)) for j in (-1, 1)])
    def gain(n, V):
        z, w, g = V[:7], V[7:16], V[16:]
        old = score(z) + score(w) + score(g)
        mid = list(options(w, 4, 2 * n))
        high = [list(options(g, j, 3 * n + j - 9)) for j in (3, 9, 15)]
        def val(u, v):
            w[2], w[6] = -u, -v; g[6], g[12] = -u, -v
            return (pair(z, 3, u, v) + max(pair(w, 4, *x) for x in mid)
                    + w[0] * w[1] * w[2] + w[6] * w[7] * w[8]
                    + sum(max(pair(g, j, *x) for x in grp)
                          for j, grp in zip((3, 9, 15), high))
                    + g[5] * g[6] * g[7] + g[11] * g[12] * g[13])
        return max(val(u, v) for u, v in options(z, 3, n)) - old
    total = F(0)
    for n in range(0, M, 6):
        if triple and any((3 * n + j) % 300 in (37, 38, 262, 263)
                          for j in range(-9, 10)):
            continue
        data = [base(d, (d * n + j) % M)
                for d, c in ((1, 3), (2, 4), (3, 9))
                for j in range(-c, c + 1)]
        if any(s == 0 for s, _ in data):
            continue
        cut = sorted(set(I) | {u for _, ivs in data
                               for ab in ivs for u in ab})
        for a, b in zip(cut, cut[1:]):
            t = (a + b) / 2
            V = [s * (-1 if any(l < t <= h for l, h in ivs) else 1)
                 for s, ivs in data]
            total += (b - a) * gain(n, V)
    return total / M

assert search(False) == F(6469, 2361960)
assert baseline + F(6469, 2361960) == F(1083864971, 2418647040)
assert ([B5(j) * B5(j + 1) * B5(j + 2)
         for j in (35, 36, 37, 38, 17, 18, 19)]
        == [-1, 1, 1, -1, 1, 1, -1])
assert search(True) == F(61, 112500)
assert F(91, 225) + F(61, 112500) == F(15187, 37500)
print("Script A.6 PASSED")
```

---

## References

1. S. Chowla, *The Riemann Hypothesis and Hilbert's Tenth Problem*, Mathematics and Its Applications, Vol. 4, Gordon and Breach, New York, 1965.
2. K. Matomäki, M. Radziwiłł, and T. Tao, *An averaged form of Chowla's conjecture*, Algebra & Number Theory **9** (2015), 2167–2196.
3. T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*, Forum of Mathematics, Pi **4** (2016), e8, 36 pp.
4. T. Tao and J. Teräväinen, *Odd order cases of the logarithmically averaged Chowla conjecture*, J. Théor. Nombres Bordeaux **30** (2018), 997–1015.
5. T. Tao and J. Teräväinen, *The structure of logarithmically averaged correlations of multiplicative functions, with applications to the Chowla and Elliott conjectures*, Duke Math. J. **168** (2019), no. 11, 1977–2027.
6. T. Tao and J. Teräväinen, *The structure of correlations of multiplicative functions at almost all scales, with applications to the Chowla and Elliott conjectures*, Algebra & Number Theory **13** (2019), no. 9, 2103–2150.
7. W. Sawin, *Dynamical models for Liouville and obstructions to further progress on sign patterns*, J. Number Theory **213** (2020), 1–15 (arXiv:1809.03280).
8. K. Lin, *Farey–Goldbach and Chowla Formalization Program*, GitHub repository `https://github.com/longinuslkr-collab/farey-goldbach-grh` (branch `route-p`), program-wide Zenodo Concept DOI `10.5281/zenodo.24630114` (resolving to the latest archived release, currently `v9.0.0-route-o`, to be updated upon the `v10.0.0-route-p` release), 2026.
9. OpenAI, *Ordinary two-point correlations of multiplicative functions*, preprint, 24 September 2026. [Preprint PDF](https://github.com/openai/math/blob/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf)
10. J. D. Lichtman, *Improved bounds for the binary Chowla conjecture*, preprint, 2026. [arXiv:2611.28392](https://arxiv.org/abs/2611.28392)
